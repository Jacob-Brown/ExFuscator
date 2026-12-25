"""Recovery of opcode semantics from probe observations.

ExFuscator shuffles its opcode numbering on every build and splits handler
bodies across randomly named closures.  Recognising generated source text is
therefore hopeless; instead the deobfuscator *executes* every handler inside an
instrumented register file and derives what it does from the effects it
observably has:

    * which registers it reads,
    * which registers it writes, and what value lands there,
    * whether it mutates a table or a global table, and
    * whether it changes the program counter.

The capture harness runs each handler once with the instruction's real field
values and once with *synthetic* field values (``ins[i] = 300 + i``).  In the
synthetic runs every operand field points at a distinct register, so an
observed write to register ``300+k`` proves that field ``k`` is a destination,
and an observed read of register ``300+j`` proves that field ``j`` is a source.
Fitting arithmetic expressions over those register values then yields the
operation itself -- including fused "super-operators" that perform several base
operations in one instruction, because every destination is fitted separately.
"""

from __future__ import annotations

import math
import re
from dataclasses import dataclass, field
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from .model import Container, OpSpec, ProbeResult, Proto, _Function

SYNTH_BASE = 300          # synthetic field values are 300 + field index
META_FIELDS = {1, 7, 8, 13}   # never operands: id / opcode / handler / next-group


# ---------------------------------------------------------------------------
# helper value handling
# ---------------------------------------------------------------------------
def _num(v: Any) -> Optional[float]:
    if isinstance(v, bool) or v is None:
        return None
    if isinstance(v, (int, float)):
        return float(v)
    return None


def _match_num(res: Any, observed: Any) -> bool:
    """Compare a computed float with an observed probe value (NaN ⇒ nil)."""
    if res is None:
        return observed is None
    if isinstance(res, float):
        if math.isnan(res):
            return observed is None
        if math.isinf(res):
            return False
    nv = _num(observed)
    return nv is not None and _same(res, nv)


def _same(a: Any, b: Any) -> bool:
    """Lua-ish equality with tolerance for float noise."""
    if a is None or b is None:
        return a is b
    if isinstance(a, bool) != isinstance(b, bool):
        return False
    if isinstance(a, bool):
        return a is b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(float(a) - float(b)) <= 1e-9 * max(1.0, abs(float(a)), abs(float(b)))
    if isinstance(a, (dict, _Function)) or isinstance(b, (dict, _Function)):
        return a is b
    return type(a) is type(b) and a == b


BINOPS: List[Tuple[str, Any]] = [
    ("add", lambda x, y: x + y),
    ("sub", lambda x, y: x - y),
    ("mul", lambda x, y: x * y),
    ("div", lambda x, y: x / y),
    ("mod", lambda x, y: x % y),
    ("idiv", lambda x, y: float(int(x / y))),
    ("pow", lambda x, y: x ** y),
    ("band", lambda x, y: float(int(x) & int(y))),
    ("bor", lambda x, y: float(int(x) | int(y))),
    ("bxor", lambda x, y: float(int(x) ^ int(y))),
    ("shl", lambda x, y: float(int(x) << max(0, int(y) % 32))),
    ("shr", lambda x, y: float(int(x) >> max(0, int(y) % 32))),
    ("min2", lambda x, y: min(x, y)),
    ("max2", lambda x, y: max(x, y)),
]
BINOP_RANK = {name: i for i, (name, _) in enumerate(BINOPS)}


# ---------------------------------------------------------------------------
# recovered primitives
# ---------------------------------------------------------------------------
@dataclass
class Effect:
    """One primitive operation recovered from a handler."""

    kind: str
    dst: Optional[int] = None          # instruction field holding the target
    b: Optional[int] = None            # first source field
    c: Optional[int] = None            # second source field
    k: Optional[int] = None            # constant-pool index field
    imm: Optional[int] = None          # immediate operand field
    op: Optional[str] = None           # binary/unary operator
    extra: Dict[str, Any] = field(default_factory=dict)

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        bits = [self.kind]
        for name in ("dst", "b", "c", "k", "imm"):
            val = getattr(self, name)
            if val is not None:
                bits.append(f"{name}=F{val}")
        if self.op:
            bits.append(f"op={self.op}")
        for key, val in sorted(self.extra.items()):
            bits.append(f"{key}={val}")
        return "<" + " ".join(bits) + ">"


@dataclass
class Control:
    """Control-flow effect of a handler."""

    kind: str                            # JMP / CMPJMP / TESTJMP
    cmp: Optional[str] = None            # eq/ne/lt/le/gt/ge/truthy/falsy
    a: Optional[int] = None              # field of first compared register
    b: Optional[int] = None              # field of second compared register
    off: Optional[int] = None            # field holding the pc delta
    table_key: Optional[int] = None      # field holding a jump-table key
    absolute: bool = False


@dataclass
class Analysis:
    op_id: int
    effects: List[Effect] = field(default_factory=list)
    control: Optional[Control] = None
    halt: bool = False
    confidence: str = "exact"
    notes: List[str] = field(default_factory=list)

    def to_spec(self) -> OpSpec:
        roles: Dict[str, int] = {}
        for i, eff in enumerate(self.effects):
            suffix = "" if i == 0 else str(i + 1)
            for name in ("dst", "b", "c", "k", "imm"):
                val = getattr(eff, name)
                if val is not None:
                    roles[f"{name}{suffix}"] = val
        if self.control:
            if self.control.a is not None:
                roles["ca"] = self.control.a
            if self.control.b is not None:
                roles["cb"] = self.control.b
            if self.control.off is not None:
                roles["coff"] = self.control.off
            if self.control.table_key is not None:
                roles["ckey"] = self.control.table_key
        kind = "+".join(e.kind for e in self.effects) or "NOP"
        if self.control:
            kind += "|" + self.control.kind
            if self.control.cmp:
                kind += ":" + self.control.cmp
        return OpSpec(op_id=self.op_id, kind=kind, roles=roles,
                      detail={"effects": self.effects, "control": self.control,
                              "halt": self.halt, "notes": self.notes},
                      confidence=self.confidence)


# ---------------------------------------------------------------------------
# one probe observation
# ---------------------------------------------------------------------------
class Row:
    """A single handler probe observation with convenient accessors."""

    __slots__ = ("scen", "ok", "ret", "reads", "writes", "init", "tmut", "gm",
                 "pc", "err", "fields", "synth", "consts")

    def __init__(self, r: ProbeResult, fields: Dict[int, int], synth: bool,
                 consts: Dict[int, Any]) -> None:
        self.scen = r.scen
        self.ok = r.ok
        self.ret = r.ret
        self.reads = list(r.reads)
        self.writes = dict(r.writes)
        self.init = dict(r.init)
        self.pc = r.pc
        self.err = r.err or ""
        self.fields = fields
        self.synth = synth
        self.consts = consts
        self.tmut: List[Dict[str, Any]] = list(getattr(r, "tmut", []) or [])
        self.gm: List[Dict[str, Any]] = list(getattr(r, "gm", []) or [])

    # ------------------------------------------------------------------ values
    def val(self, reg: int) -> Any:
        if reg in self.writes:
            return self.writes[reg]
        return self.init.get(reg)

    def field_of(self, reg: int, exclude: Iterable[int] = ()) -> Optional[int]:
        """Instruction field whose value is the register number ``reg``."""
        hits = [i for i, v in sorted(self.fields.items())
                if v == reg and i not in META_FIELDS and i not in exclude]
        if hits:
            # the destination field tends to be the first operand field
            return hits[0]
        return None

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        return (f"<row {self.scen} ok={self.ok} ret={self.ret} "
                f"reads={self.reads} writes={self.writes}>")


# ---------------------------------------------------------------------------
# the recoverer
# ---------------------------------------------------------------------------
class SemanticsRecoverer:
    """Derives :class:`OpSpec` objects for every opcode of a container."""

    def __init__(self, container: Container) -> None:
        self.c = container
        self.specs: Dict[int, OpSpec] = {}
        self.unknown: List[int] = []
        self.report: List[str] = []

    # ------------------------------------------------------------------ public
    def run(self) -> Dict[int, OpSpec]:
        for key in sorted(self.c.probes, key=_opkey):
            results = self.c.probes[key]
            op_id = _opnum(key)
            if not results:
                continue
            proto = self._sample_proto(results, op_id)
            consts = dict(proto.consts.values) if proto else {}
            sample_fields = {i: v for i, v in (self.c.sample_fields.get(op_id) or {}).items()
                             if isinstance(i, int) and isinstance(v, int)}
            rows = self._rows(results, sample_fields, consts)
            try:
                analysis = self.analyse(op_id, sample_fields, rows)
            except Exception as exc:  # pragma: no cover - defensive
                analysis = Analysis(op_id=op_id, confidence="unknown",
                                    notes=[f"analysis error: {exc!r}"])
            spec = analysis.to_spec()
            if key.endswith("d"):
                spec.detail["dispatch_variant"] = True
            if analysis.confidence == "unknown":
                self.unknown.append(op_id)
            self.specs[op_id] = spec
            self.report.append(f"op {op_id:3d} {spec.confidence:9s} {spec.kind:28s} {spec.roles}")
        return self.specs

    # ------------------------------------------------------------------ setup
    def _sample_proto(self, results: Sequence[ProbeResult], op_id: int) -> Optional[Proto]:
        pid = self.c.sample_proto.get(op_id)
        if pid is not None and pid in self.c.protos:
            return self.c.protos[pid]
        return None

    @staticmethod
    def _rows(results: Sequence[ProbeResult], sample_fields: Dict[int, int],
              consts: Dict[int, Any]) -> List[Row]:
        synth_fields = {i: SYNTH_BASE + i for i in range(2, 41)}
        rows = []
        for r in results:
            synth = r.scen.startswith("synth_")
            fields = synth_fields if synth else sample_fields
            rows.append(Row(r, fields, synth, consts))
        return rows

    # --------------------------------------------------------------- analysis
    def analyse(self, op_id: int, sample: Dict[int, int], rows: List[Row]) -> Analysis:
        an = Analysis(op_id=op_id)
        ok_rows = [r for r in rows if r.ok]
        if not ok_rows:
            an.confidence = "unknown"
            an.notes.append("handler raised in every scenario")
            an.notes.append("errors: " + _common_error(rows))
            return an

        control, halt = self._control(sample, rows)
        an.control = control
        an.halt = halt

        special = self._special(an, sample, rows)
        if special:
            an.effects = special
            return an

        effects = self._value_effects(an, sample, rows)
        an.effects = effects
        if not effects and not control and not halt:
            reads = sum(len(r.reads) for r in rows)
            if reads == 0:
                an.effects = [Effect(kind="NOP")]
                an.notes.append("no observable effect")
            else:
                an.confidence = "unknown"
                an.notes.append(f"reads {sorted({x for r in rows for x in r.reads})} "
                                f"but no effect matched")
        return an

    # ---------------------------------------------------------------- control
    def _control(self, sample: Dict[int, int],
                 rows: List[Row]) -> Tuple[Optional[Control], bool]:
        ok = [r for r in rows if r.ok and isinstance(r.ret, (int, float))]
        if not ok:
            return None, False
        pc = ok[0].pc
        rets = [int(r.ret) for r in ok]
        if all(x == -1 for x in rets):
            return None, True
        moved = [r for r in ok if int(r.ret) != pc]
        if not moved:
            return None, False
        if len(moved) == len(ok):
            # unconditional transfer
            return self._unconditional_jump(sample, moved), False
        return self._conditional_jump(sample, ok, pc), False

    def _unconditional_jump(self, sample: Dict[int, int],
                            moved: List[Row]) -> Control:
        counts: Dict[int, int] = {}
        for r in moved:
            delta = int(r.ret) - r.pc
            for f_idx, val in sample.items():
                if f_idx in META_FIELDS:
                    continue
                if val == delta:
                    counts[f_idx] = counts.get(f_idx, 0) + 1
        if counts:
            best = max(counts, key=counts.get)
            return Control(kind="JMP", off=best)
        return Control(kind="JMP", absolute=True)

    def _conditional_jump(self, sample: Dict[int, int], ok: List[Row],
                          pc: int) -> Optional[Control]:
        obs = [(r, int(r.ret) != pc) for r in ok]
        read_regs = sorted({x for r in ok for x in r.reads})
        if not read_regs:
            return Control(kind="CMPJMP", cmp="?")

        cands: List[Tuple[int, Optional[int], str]] = []
        for a_reg in read_regs:
            for b_reg in [None] + read_regs:
                if b_reg == a_reg:
                    continue
                for cmp in ("eq", "ne", "lt", "le", "gt", "ge"):
                    if b_reg is not None and _pred(obs, a_reg, b_reg, cmp):
                        cands.append((a_reg, b_reg, cmp))
                for cmp in ("truthy", "falsy"):
                    if _pred(obs, a_reg, None, cmp):
                        cands.append((a_reg, None, cmp))
        if not cands:
            return Control(kind="CMPJMP", cmp="?")

        def rank(item):
            a_reg, b_reg, cmp = item
            score = 0
            if b_reg is not None:
                score += 4
            if cmp in ("lt", "gt", "eq", "ne"):
                score += 3
            if cmp in ("le", "ge"):
                score += 1
            return score

        a_reg, b_reg, cmp = max(cands, key=rank)
        off_field = self._offset_field(sample, obs, pc)
        ctl = Control(kind="CMPJMP" if b_reg is not None else "TESTJMP", cmp=cmp,
                      a=self._reg_field(sample, a_reg),
                      b=self._reg_field(sample, b_reg) if b_reg is not None else None,
                      off=off_field)
        if off_field is None:
            ctl.absolute = True
            ctl.table_key = 6
        return ctl

    @staticmethod
    def _offset_field(sample: Dict[int, int], obs, pc: int) -> Optional[int]:
        counts: Dict[int, int] = {}
        for r, taken in obs:
            if not taken:
                continue
            delta = int(r.ret) - pc
            for f_idx, val in sample.items():
                if f_idx in META_FIELDS:
                    continue
                if val == delta:
                    counts[f_idx] = counts.get(f_idx, 0) + 1
        return max(counts, key=counts.get) if counts else None

    @staticmethod
    def _reg_field(sample: Dict[int, int], reg: int) -> Optional[int]:
        hits = [i for i, v in sorted(sample.items())
                if v == reg and i not in META_FIELDS]
        return hits[0] if hits else None

    # ---------------------------------------------------------------- special
    def _special(self, an: Analysis, sample: Dict[int, int],
                 rows: List[Row]) -> Optional[List[Effect]]:
        """Detect operations that are not simple expressions."""
        ok = [r for r in rows if r.ok]
        allr = rows
        errs = " ".join(r.err for r in allr)

        # ---- calls -----------------------------------------------------
        if "attempt to call" in errs:
            eff = self._call_effect(sample, rows)
            if eff:
                return eff

        # ---- returns ---------------------------------------------------
        if any(not r.ok for r in rows) is False and all(int(r.ret) == -1 for r in ok):
            return [self._ret_effect(sample, rows)]

        # ---- global store ---------------------------------------------
        for r in rows:
            if r.gm:
                names = {str(g.get("k")) for g in r.gm}
                return [Effect(kind="SETGLOBAL", b=self._value_field(r, sample),
                               k=self._key_field(sample, r))]
        if any(str(r.val(w)).startswith("<st:") or str(r.val(w)).startswith("<G:")
               for r in ok for w in r.writes):
            return [Effect(kind="GETGLOBAL", dst=self._dst_field(r, w, synth=True),
                           k=self._key_field(sample, r))
                    for r in ok[:1] for w in r.writes]

        # ---- table stores ---------------------------------------------
        for r in rows:
            if r.tmut:
                entry = r.tmut[0]
                tbl_reg = entry.get("r") if isinstance(entry, dict) else entry[0]
                return [Effect(kind="SETT",
                               b=self._reg_field(sample, tbl_reg),
                               k=self._key_field(sample, r))]

        # ---- table reads / length / self ------------------------------
        tex = [r for r in rows if "attempt to index" in r.err]
        if tex and len(tex) >= 2:
            return self._table_effect(sample, rows)

        # ---- varargs ---------------------------------------------------
        if "function or expression" in errs and any("..." in r.err for r in allr):
            return [Effect(kind="VARARG")]
        return None

    def _call_effect(self, sample: Dict[int, int], rows: List[Row]) -> Optional[List[Effect]]:
        synth = [r for r in rows if r.synth and r.ok]
        fn_rows = [r for r in synth if any(isinstance(r.val(x), _Function) for x in r.reads)]
        base = fn_rows or synth
        if not base:
            base = [r for r in rows if r.ok]
        if not base:
            return None
        r = base[0]
        fn_regs = [x for x in r.reads if isinstance(r.val(x), _Function)]
        writes = sorted(r.writes)
        if not fn_regs and not writes:
            return None
        base_reg = fn_regs[0] if fn_regs else None
        # argument registers are consecutive reads above the function register
        args = 0
        if base_reg is not None:
            n = base_reg + 1
            while n in r.reads:
                args += 1
                n += 1
        # results occupy consecutive destinations
        results = len(writes)
        halt = all(int(x.ret) == -1 for x in rows if x.ok and isinstance(x.ret, (int, float)))
        if halt:
            return [Effect(kind="TAILCALL", b=self._reg_field(sample, base_reg),
                           imm=None, extra={"nargs": args})]
        eff = Effect(kind="CALL", b=self._reg_field(sample, base_reg) if base_reg is not None else None,
                     extra={"nargs": args, "nresults": results})
        dst_field = None
        if writes:
            dst_field = self._reg_field(sample, writes[0], exclude_meta=True)
        eff.dst = dst_field
        return [eff]

    def _ret_effect(self, sample: Dict[int, int], rows: List[Row]) -> Effect:
        synth = [r for r in rows if r.synth and r.ok]
        reads = sorted({x for r in synth for x in r.reads})
        if not reads:
            if any(isinstance(r.val(w), str) and r.consts for r in rows if r.ok for w in r.writes):
                return Effect(kind="RETK")
            return Effect(kind="RET0")
        first = reads[0]
        last = reads[-1]
        bf = self._reg_field(sample, first)
        ef = self._reg_field(sample, last)
        if len([x for x in reads if x >= first]) == 1:
            return Effect(kind="RET1", b=bf)
        return Effect(kind="RET", b=bf, extra={"last": ef, "count": len(reads)})

    def _table_effect(self, sample: Dict[int, int], rows: List[Row]) -> List[Effect]:
        ok = [r for r in rows if r.ok]
        # SETT already handled; distinguish GETT / LEN / SELF
        for r in ok:
            for w in r.writes:
                val = r.val(w)
                if isinstance(val, (int, float)) and not isinstance(val, bool):
                    tbl_regs = [x for x in r.reads if isinstance(r.val(x), dict)]
                    if tbl_regs:
                        tbl = r.val(tbl_regs[0])
                        if isinstance(tbl, dict) and isinstance(val, str) and val.startswith("S"):
                            continue
                        return [Effect(kind="LEN", dst=self._reg_field(sample, w, True),
                                       b=self._reg_field(sample, tbl_regs[0]))]
        for r in ok:
            if len(r.writes) >= 2:
                return [Effect(kind="SELF", dst=self._reg_field(sample, min(r.writes), True),
                               b=None,
                               extra={"nres": len(r.writes)})]
        return [Effect(kind="GETT", dst=None, extra={"nwrites": 1})]

    # ------------------------------------------------------- value fitting
    def _value_effects(self, an: Analysis, sample: Dict[int, int],
                       rows: List[Row]) -> List[Effect]:
        synth = [r for r in rows if r.synth and r.ok]
        real = [r for r in rows if not r.synth and r.ok]
        effects: List[Effect] = []

        dsts: Dict[int, int] = {}
        for r in synth:
            for w in r.writes:
                field_idx = w - SYNTH_BASE
                if field_idx > 0:
                    dsts[field_idx] = dsts.get(field_idx, 0) + 1
        if not dsts and real:
            # constant loads are invisible with synthetic fields
            for r in real:
                for w in r.writes:
                    fx = self._reg_field(sample, w)
                    if fx is not None:
                        dsts[fx] = dsts.get(fx, 0) + 1
        for field_idx in sorted(dsts):
            eff = self._fit_destination(field_idx, synth, real, sample)
            if eff is not None:
                effects.append(eff)
            else:
                an.confidence = "inferred"
                an.notes.append(f"unexplained write to field {field_idx}")
        return effects

    def _fit_destination(self, dst_field: int, synth: List[Row], real: List[Row],
                         sample: Dict[int, int]) -> Optional[Effect]:
        dst_reg = SYNTH_BASE + dst_field
        sel = [r for r in synth if dst_reg in r.writes]
        if sel:
            cand = self._fit(sel, dst_reg, synthetic=True)
            if cand is not None:
                eff = self._build(cand, dst_field, sel, real, sample)
                if eff is not None:
                    return eff
            if all(r.val(dst_reg) is None for r in sel):
                kf = self._const_field(sample, real, expect=dst_field)
                if kf is not None:
                    return Effect(kind="LOADK", dst=dst_field, k=kf)
                return Effect(kind="LOADNIL", dst=dst_field)
            return None
        return None

    # ------------------------------------------------------------- fitting
    def _fit(self, rows: List[Row], dst_reg: int,
             synthetic: bool) -> Optional[Tuple[Any, ...]]:
        """Pick the formula that explains the largest number of rows."""
        if not rows:
            return None
        counts: Dict[Tuple[Any, ...], int] = {}
        for r in rows:
            for cand in self._candidates(r, dst_reg):
                counts[cand] = counts.get(cand, 0) + 1
        if not counts:
            return None
        best = max(counts.items(), key=lambda kv: (kv[1], _cand_rank(kv[0])))
        return best[0]

    def _candidates(self, r: Row, dst_reg: int) -> Set[Tuple[Any, ...]]:
        out: Set[Tuple[Any, ...]] = set()
        v = r.val(dst_reg)
        others = [x for x in r.reads if x != dst_reg]
        # a register may be updated in place, so the destination is a source too
        regs = others + ([dst_reg] if dst_reg in r.reads else [])

        if v is None:
            out.add(("NIL",))
        if isinstance(v, bool):
            out.add(("BOOL", v))
        if isinstance(v, dict):
            out.add(("NEWTABLE",))
        if isinstance(v, _Function):
            out.add(("FUNC",))

        # constant pool
        for k, cv in (r.consts or {}).items():
            if _same(cv, v) and not (isinstance(cv, _Function) or isinstance(cv, dict)):
                out.add(("CONSTK", k))

        # immediates from the instruction fields
        for fi, fv in r.fields.items():
            if fi in META_FIELDS:
                continue
            if _same(fv, v) and not isinstance(v, bool) and _num(fv) is not None:
                out.add(("IMMI", fi))

        # moves and unary operations
        for x in others:
            xv = r.val(x)
            if _same(xv, v):
                out.add(("MOVE", x))
            nx = _num(xv)
            if nx is not None:
                if _match_num(-nx, v):
                    out.add(("NEG", x))
                if nx != 0 and _match_num(1.0 / nx, v):
                    out.add(("INV", x))
            if isinstance(v, bool) and not isinstance(xv, bool):
                if bool(xv) != v:
                    out.add(("NOT", x))
            if isinstance(xv, (str, dict)) and _num(v) is not None:
                if _match_num(float(len(xv)), v):
                    out.add(("LEN", x))

        # binary register-register
        for a in regs:
            x = _num(r.val(a))
            if x is None:
                continue
            for b in regs:
                if a == b:
                    continue
                y = _num(r.val(b))
                if y is None:
                    continue
                for name, fn in BINOPS:
                    try:
                        res = fn(x, y)
                    except Exception:
                        continue
                    if _match_num(res, v):
                        out.add(("BIN", name, a, b))
            # binary register-immediate
            for fi, fv in r.fields.items():
                if fi in META_FIELDS:
                    continue
                y = _num(fv)
                if y is None:
                    continue
                for name, fn in BINOPS:
                    try:
                        res = fn(x, y)
                    except Exception:
                        continue
                    if _match_num(res, v):
                        out.add(("BINI", name, a, fi))
        # concatenation
        for a in regs:
            av = r.val(a)
            if not isinstance(av, str):
                continue
            for b in regs:
                if a == b:
                    continue
                bv = r.val(b)
                if isinstance(bv, str) and av + bv == v:
                    out.add(("CONCAT2", a, b))
        return out

    # ------------------------------------------------------------- building
    def _build(self, cand: Tuple[Any, ...], dst_field: int, synth_rows: List[Row],
               real: List[Row], sample: Dict[int, int]) -> Optional[Effect]:
        kind = cand[0]
        if kind == "MOVE":
            src_reg = cand[1]
            return Effect(kind="MOVE", dst=dst_field, b=self._src_field(sample, src_reg,
                                                                        dst_field))
        if kind == "BIN":
            _, op, a, b = cand
            if op in ("min2", "max2"):
                return Effect(kind="UNOP", dst=dst_field,
                              b=self._src_field(sample, a, dst_field), op="abs/floor")
            return Effect(kind="ARITH", dst=dst_field, op=op,
                          b=self._src_field(sample, a, dst_field),
                          c=self._src_field(sample, b, dst_field, used={a}))
        if kind == "BINI":
            _, op, a, fi = cand
            base = Effect(kind="ARITHI", dst=dst_field, op=op,
                          b=self._src_field(sample, a, dst_field), imm=fi)
            return base
        if kind == "IMMI":
            return Effect(kind="LOADI", dst=dst_field, imm=cand[1])
        if kind == "CONSTK":
            kf = self._const_index_for(cand[1], real, sample, dst_field)
            return Effect(kind="LOADK", dst=dst_field, k=kf)
        if kind == "NIL":
            return Effect(kind="LOADNIL", dst=dst_field)
        if kind == "BOOL":
            return Effect(kind="LOADBOOL", dst=dst_field, extra={"value": cand[1]})
        if kind == "NEWTABLE":
            return Effect(kind="NEWTABLE", dst=dst_field)
        if kind == "FUNC":
            return Effect(kind="CLOSURE", dst=dst_field)
        if kind == "NEG":
            return Effect(kind="UNOP", dst=dst_field, op="neg",
                          b=self._src_field(sample, cand[1], dst_field))
        if kind == "NOT":
            return Effect(kind="UNOP", dst=dst_field, op="not",
                          b=self._src_field(sample, cand[1], dst_field))
        if kind == "LEN":
            return Effect(kind="LEN", dst=dst_field,
                          b=self._src_field(sample, cand[1], dst_field))
        if kind == "CONCAT2":
            return Effect(kind="CONCAT", dst=dst_field,
                          b=self._src_field(sample, cand[1], dst_field),
                          c=self._src_field(sample, cand[2], dst_field, used={cand[1]}))
        if kind == "CONCAT_REST":
            return Effect(kind="CONCAT", dst=dst_field,
                          b=self._src_field(sample, cand[1], dst_field))
        if kind == "INV":
            return Effect(kind="UNOP", dst=dst_field, op="inv",
                          b=self._src_field(sample, cand[1], dst_field))
        return None

    # -------------------------------------------------------------- fields
    @staticmethod
    def _src_field(sample: Dict[int, int], reg: int, dst_field: int,
                   used: Iterable[int] = ()) -> Optional[int]:
        """Instruction field that reads register ``reg``."""
        used = set(used) | {dst_field}
        best = None
        for f_idx in sorted(sample):
            if f_idx in META_FIELDS or f_idx in used:
                continue
            if sample[f_idx] == reg:
                # prefer fields that hold register-sized numbers
                best = f_idx if best is None else best
        if best is None:
            for f_idx in sorted(sample):
                if f_idx in META_FIELDS or f_idx == dst_field:
                    continue
                if sample[f_idx] == reg:
                    return f_idx
        return best

    @staticmethod
    def _const_index_for(const_val: Any, real: List[Row], sample: Dict[int, int],
                         dst_field: int) -> Optional[int]:
        for r in real:
            for f_idx, fv in sorted(r.fields.items()):
                if f_idx in META_FIELDS or f_idx == dst_field:
                    continue
                if r.consts.get(fv) is not None and _same(r.consts[fv], const_val):
                    return f_idx
        return None

    def _dst_field(self, r: Row, w: int, synth: bool) -> Optional[int]:
        if synth:
            return w - SYNTH_BASE
        return self._reg_field(r.fields, w)

    def _value_field(self, r: Row, sample: Dict[int, int]) -> Optional[int]:
        regs = [x for x in r.reads if not isinstance(r.val(x), dict)]
        if not regs:
            return None
        return self._reg_field(sample, regs[0])

    def _key_field(self, sample: Dict[int, int], r: Row) -> Optional[int]:
        """Field that holds an index into the constant pool or a jump table."""
        regs = set(r.reads)
        for f_idx in sorted(sample):
            if f_idx in META_FIELDS or f_idx == 2:
                continue
            if sample[f_idx] not in regs:
                return f_idx
        return None

    @staticmethod
    def _const_field(sample: Dict[int, int], real: List[Row],
                     expect: Optional[int] = None) -> Optional[int]:
        for r in real:
            for f_idx in sorted(sample):
                if f_idx in META_FIELDS:
                    continue
                if expect is not None and f_idx == expect:
                    continue
                idx = sample[f_idx]
                if idx in r.consts:
                    return f_idx
        return None

    def _reg_field(self, sample: Dict[int, int], reg: Optional[int],
                   exclude_meta: bool = True) -> Optional[int]:
        if reg is None:
            return None
        hits = [i for i, v in sorted(sample.items())
                if v == reg and (i not in META_FIELDS or not exclude_meta)]
        return hits[0] if hits else None

    def _value_for_field(self, r: Row, field_idx: int, sample: Dict[int, int]) -> Any:
        reg = sample.get(field_idx)
        if reg is None:
            return None
        for w in r.writes:
            if self._reg_field(sample, w) == field_idx:
                return r.val(w)
        return r.val(reg) if reg is not None else None


# ---------------------------------------------------------------------------
# small helpers
# ---------------------------------------------------------------------------
def _pred(obs, a_reg: int, b_reg: Optional[int], cmp: str) -> bool:
    for r, taken in obs:
        va = r.val(a_reg)
        vb = r.val(b_reg) if b_reg is not None else None
        if cmp == "truthy":
            pred = bool(va)
        elif cmp == "falsy":
            pred = not bool(va)
        elif b_reg is None:
            return False
        else:
            if isinstance(va, dict) and isinstance(vb, dict):
                pred = va is vb
            elif isinstance(va, str) and isinstance(vb, str):
                pred = {"eq": va == vb, "ne": va != vb, "lt": va < vb,
                        "le": va <= vb, "gt": va > vb, "ge": va >= vb}[cmp]
            else:
                na, nb = _num(va), _num(vb)
                if na is None or nb is None:
                    if cmp in ("eq", "ne"):
                        pred = (va == vb) if cmp == "eq" else (va != vb)
                    else:
                        return False
                else:
                    pred = {"eq": na == nb, "ne": na != nb, "lt": na < nb,
                            "le": na <= nb, "gt": na > nb, "ge": na >= nb}[cmp]
        if pred != taken:
            return False
    return True


def _cand_rank(cand: Tuple[Any, ...]) -> Tuple[int, int]:
    """Prefer richer formulas over trivial ones."""
    kind = cand[0]
    prio = {
        "BIN": 100, "BINI": 95, "CONCAT2": 90, "NOT": 85, "NEG": 80,
        "LEN": 75, "FUNC": 70, "NEWTABLE": 68, "BOOL": 66, "CONSTK": 64,
        "MOVE": 40, "CONCAT_REST": 30, "IMMI": 20, "NIL": 10, "INV": 5,
    }.get(kind, 1)
    extra = 0
    if kind == "BIN":
        extra = 10 - BINOP_RANK.get(cand[1], 0)
    return (prio, extra)


def _looks_like_call(ok: List[Row]) -> bool:
    """A call is proven by the interpreter complaining about calling."""
    return False


def _common_error(rows: List[Row]) -> str:
    msgs = []
    for r in rows:
        if r.err:
            msgs.append(re.sub(r"^\[string \"[^\"]*\"\]:\d+:\s*", "", r.err))
    if not msgs:
        return ""
    seen: Dict[str, int] = {}
    for m in msgs:
        seen[m] = seen.get(m, 0) + 1
    return max(seen, key=seen.get)


def _opnum(key: Any) -> int:
    if isinstance(key, int):
        return key
    digits = re.match(r"(\d+)", str(key))
    return int(digits.group(1)) if digits else -1


def _opkey(key: Any) -> Tuple[int, str]:
    return (_opnum(key), str(key))
