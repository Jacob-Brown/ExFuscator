"""Lifting recovered virtual machine prototypes back to Lua source.

The input is a :class:`exd.model.Program` plus the recovered handler table from
:mod:`exd.handlers`.  For every prototype the lifter emits

* a materialised constant pool,
* a register file,
* one ``if pc == n then ...`` branch per instruction, carrying the recovered
  semantic statement, and
* a human readable listing with the original build opcode next to each
  statement so the result can be audited.

Control flow comes from two independent sources that are cross-checked:

1. the recovered handler kind (which tells us whether the instruction is an
   unconditional jump, a conditional jump or a return), and
2. the *harvested edge set* -- the harness executes every instruction's own
   handler in a scratch state and records the program counters it can reach.
"""

from __future__ import annotations

import os
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .handlers import Handler, _BIN, _REGOPS
from .model import Container, Instr, Program, Proto, _Function

INC = "pc = pc + 1"


# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------
def lua_value(value: Any) -> str:
    """Render a decoded constant pool entry as a Lua literal."""
    if value is None:
        return "nil"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        if isinstance(value, float) and value.is_integer():
            return str(int(value))
        return repr(value)
    if isinstance(value, str):
        out = ["\""]
        for ch in value:
            code = ord(ch)
            if ch == '"':
                out.append('\\"')
            elif ch == "\\":
                out.append("\\\\")
            elif ch == "\n":
                out.append("\\n")
            elif ch == "\r":
                out.append("\\r")
            elif ch == "\t":
                out.append("\\t")
            elif 32 <= code < 127:
                out.append(ch)
            else:
                out.append("\\%d" % code)
        out.append('"')
        return "".join(out)
    if isinstance(value, dict):
        parts = []
        for k, v in sorted(value.items(), key=lambda kv: str(kv[0])):
            key = "[%s]" % lua_value(k) if not isinstance(k, str) or k in ("nil",) else k
            parts.append(f"{key}={lua_value(v)}")
        return "{" + ", ".join(parts) + "}"
    if isinstance(value, _Function):
        return "nil --[[ function ]]"
    return "nil"


def _field_value(ins: Instr, idx: Optional[int], default: int = 0) -> int:
    if idx is None:
        return default
    return ins.f(idx, default)


def _slot(ins: Instr, roles: Dict[str, int], name: str, default: int = 0) -> int:
    return _field_value(ins, roles.get(name), default)


def _reg(ins: Instr, roles: Dict[str, int], name: str) -> str:
    idx = roles.get(name)
    if idx is None:
        return "nil"
    if name.endswith("_base"):
        return "R[%d]" % ins.f(idx)
    return "R[%d]" % ins.f(idx)


def _operand(ins: Instr, roles: Dict[str, int], name: str) -> str:
    """Render an operand that may be a register, a constant or an immediate."""
    idx = roles.get(name)
    if idx is None:
        return "nil"
    if name == "k":
        return "K[%d]" % ins.f(idx)
    if name == "imm":
        return str(ins.f(idx))
    if name.startswith("cb_") or name.endswith("_base"):
        return "R[%d]" % ins.f(idx)
    return "R[%d]" % ins.f(idx)


# ---------------------------------------------------------------------------
# one lifted instruction
# ---------------------------------------------------------------------------
@dataclass
class Lifted:
    pc: int
    op: int
    kind: str
    stmt: List[str] = field(default_factory=list)
    targets: List[int] = field(default_factory=list)
    fallthrough: bool = True
    halts: bool = False
    cond: Optional[str] = None
    comment: str = ""

    def lines(self) -> List[str]:
        out = []
        for stmt in self.stmt:
            out.append(stmt)
        return out


class Lifter:
    """Turns prototypes into Lua source and text listings."""

    def __init__(self, container: Container,
                 handlers: Dict[int, List[Handler]]) -> None:
        self.c = container
        self.handlers = handlers
        self.stats = {"instructions": 0, "statements": 0, "unresolved_branch": 0,
                      "decoy": 0, "unknown": 0, "returns": 0}

    # ------------------------------------------------------------------ public
    def lift(self) -> str:
        lines: List[str] = []
        lines.append("-- Deobfuscated by exd (ExFuscator deobfuscator)")
        lines.append("-- Virtual machine payload lifted from a captured container.")
        lines.append("")
        for pid in sorted(self.c.protos):
            lines.extend(self._lift_proto(self.c.protos[pid]))
            lines.append("")
        return "\n".join(lines) + "\n"

    def listing(self) -> str:
        saved = dict(self.stats)
        self.stats = {k: 0 for k in self.stats}
        out: List[str] = []
        for pid in sorted(self.c.protos):
            proto = self.c.protos[pid]
            out.append(f"=== prototype {pid}: {len(proto.instrs)} instructions, "
                       f"{len(proto.consts)} constants")
            for ins in proto.instrs:
                lifted = self._lift_instr(ins)
                body = "; ".join(lifted.stmt) or "--"
                out.append(f"  {ins.pc:4d}  op{ins.op:<5d} {lifted.kind:<10s} {body}"
                           + (f"   ; {lifted.comment}" if lifted.comment else ""))
            out.append("")
        self.stats = saved
        return "\n".join(out) + "\n"

    # ------------------------------------------------------------------ proto
    def _lift_proto(self, proto: Proto) -> List[str]:
        out: List[str] = []
        out.append(f"-- ===================== prototype {proto.id} "
                   f"({len(proto.instrs)} instructions) =====================")
        out.append(f"local function proto{proto.id}(...)")
        # constant pool
        consts = proto.consts.values
        if consts:
            out.append("  local K = {")
            for idx in sorted(consts):
                out.append(f"    [{idx}] = {lua_value(consts[idx])},")
            out.append("  }")
        else:
            out.append("  local K = {}")
        out.append("  local R = {}")
        out.append("  for i = 1, 64 do R[i] = nil end")
        out.append("  local pc = 1")
        out.append("  while true do")
        first = True
        for ins in proto.instrs:
            lifted = self._lift_instr(ins)
            head = "if" if first else "elseif"
            first = False
            out.append(f"    {head} pc == {ins.pc} then -- op{ins.op} {lifted.kind}")
            if lifted.halts:
                for stmt in lifted.stmt:
                    out.append("      " + stmt)
            else:
                for stmt in lifted.stmt:
                    out.append("      " + stmt)
                if lifted.cond and lifted.targets:
                    target = lifted.targets[0]
                    out.append(f"      if {lifted.cond} then pc = {target} else {INC} end")
                elif lifted.targets:
                    out.append(f"      pc = {lifted.targets[0]}")
                elif lifted.fallthrough:
                    out.append("      " + INC)
                else:
                    out.append("      return")
        if first:
            out.append("    if false then")
        out.append("    else")
        out.append(f"      error(\"prototype {proto.id}: bad pc \" .. tostring(pc))")
        out.append("    end")
        out.append("  end")
        out.append("end")
        return out

    # ------------------------------------------------------------- instruction
    def _lift_instr(self, ins: Instr) -> Lifted:
        self.stats["instructions"] += 1
        variants = self.handlers.get(ins.op) or []
        if not variants:
            self.stats["unknown"] += 1
            return Lifted(pc=ins.pc, op=ins.op, kind="UNKNOWN",
                          stmt=[INC], comment="handler not captured")
        h = variants[0]
        kind = h.kind
        roles = h.roles
        lifted = Lifted(pc=ins.pc, op=ins.op, kind=kind,
                        comment=h.norm[:90])
        targets = [t for t in (ins_next(ins)) if t != ins.pc + 1]
        fall = ins_next(ins)

        stmt = self._stmt(ins, h)
        if stmt is not None:
            lifted.stmt = [stmt] if isinstance(stmt, str) else list(stmt)
            self.stats["statements"] += len(lifted.stmt)

        # ---- control flow ------------------------------------------
        if kind in ("RET0", "RET1", "RET"):
            lifted.halts = True
            lifted.fallthrough = False
            self.stats["returns"] += 1
            n = roles.get("count", 1 if kind == "RET1" else 0)
            if kind == "RET1":
                lifted.stmt.append("return R[%d]" % roles.get("b", 0)
                                   if roles.get("b") else "return")
            elif n == 0:
                lifted.stmt.append("return")
            else:
                lifted.stmt.append("return " + ", ".join(
                    "R[%d]" % (roles.get("b", 0) + i) for i in range(n)))
            return lifted

        if kind in ("CMPJMP", "TESTJMP"):
            lifted.cond = self._cond(ins, h)
            lifted.targets = targets or ([t for t in fall])
            if not targets:
                self.stats["unresolved_branch"] += 1
            return lifted

        if kind == "JMP":
            lifted.fallthrough = False
            if "table_key" in roles:
                tgt = self._jump_table_target(ins, roles["table_key"])
                if tgt is not None:
                    lifted.targets = [tgt]
                elif targets:
                    lifted.targets = targets[:1]
                else:
                    self.stats["unresolved_branch"] += 1
                    lifted.stmt.append(
                        "-- unresolved table jump (field %d = %d)"
                        % (roles["table_key"], ins.f(roles["table_key"])))
                    lifted.stmt.append(INC)
                    return lifted
            elif targets:
                lifted.targets = targets[:1]
            elif "off" in roles:
                lifted.targets = [ins.pc + _field_value(ins, roles["off"])]
            else:
                self.stats["unresolved_branch"] += 1
                lifted.targets = [ins.pc + 1]
            return lifted

        if kind in ("FORLOOP", "LOOPDEC"):
            lifted.targets = targets or [ins.pc + 1]
            lifted.cond = self._loop_cond(ins, h)
            return lifted

        if kind == "DECOY":
            self.stats["decoy"] += 1
            lifted.stmt = ["-- decoy: anti-tamper guard, no effect"]
            return lifted

        if kind == "FUSED":
            return lifted

        if kind == "SETLIST":
            self.stats["statements"] += 1
            return lifted

        if not lifted.stmt:
            lifted.stmt = [INC]
        return lifted

    # ------------------------------------------------------------- statements
    def _stmt(self, ins: Instr, h: Handler) -> Optional[List[str]]:
        kind, roles = h.kind, h.roles
        if kind == "FUSED" and h.sub:
            out: List[str] = []
            for sub in h.sub:
                piece = self._stmt(ins, sub)
                if isinstance(piece, str):
                    out.append(piece)
                elif piece:
                    out.extend(piece)
            self.stats["statements"] += len(out)
            return out
        d = roles.get("dst")
        dst = "R[%d]" % _field_value(ins, d) if d is not None else None
        out: List[str] = []

        if kind == "MOVE" and dst:
            return f"{dst} = {_operand(ins, roles, 'b')}"
        if kind == "LOADK" and dst:
            return f"{dst} = {_operand(ins, roles, 'k')}"
        if kind == "LOADI" and dst:
            if "imm" in roles:
                return f"{dst} = {_field_value(ins, roles['imm'])}"
            return f"{dst} = {h.notes[-1].split('=')[-1] if h.notes else 'nil'}"
        if kind == "LOADBOOL" and dst:
            val = next((n.split("=")[-1] for n in h.notes if "=" in n), "true")
            return f"{dst} = {val}"
        if kind == "LOADNIL" and dst:
            return f"{dst} = nil"
        if kind == "NEWTABLE" and dst:
            return f"{dst} = {{}}"
        if kind in ("ARITH", "ARITHI", "ARITHK", "CONCAT") and dst:
            op = next((n.split("=")[-1] for n in h.notes if n.startswith("op=")), "add")
            lua_op = {v: k for k, v in _BIN.items()}.get(op, "+")
            a = _operand(ins, roles, "b")
            b = _operand(ins, roles, "c")
            if "count" in roles:
                parts = [f"R[{_field_value(ins, roles['b']) + i}]"
                         for i in range(int(roles["count"]))]
                return f"{dst} = " + " .. ".join(parts)
            return f"{dst} = {a} {lua_op} {b}"
        if kind == "UNM" and dst:
            return f"{dst} = -{_operand(ins, roles, 'b')}"
        if kind == "NOT" and dst:
            return f"{dst} = not {_operand(ins, roles, 'b')}"
        if kind == "LEN" and dst:
            base = _operand(ins, roles, "b")
            if "imm" in roles:
                return f"{dst} = #{base} + {_field_value(ins, roles['imm'])}"
            return f"{dst} = #{base}"
        if kind == "GETT" and dst:
            if roles.get("b") == -1:
                return f"{dst} = _G[{_operand(ins, roles, 'k')}]"
            table = _operand(ins, roles, "b")
            key = _operand(ins, roles, "k")
            return f"{dst} = {table}[{key}]"
        if kind == "SETT":
            table = _operand(ins, roles, "b")
            key = _operand(ins, roles, "k")
            value = self._value_operand(ins, h)
            return f"{table}[{key}] = {value}"
        if kind == "SETGLOBAL":
            key = _operand(ins, roles, "k")
            value = self._value_operand(ins, h)
            return f"_G[{key}] = {value}"
        if kind == "GETGLOBAL" and dst:
            return f"{dst} = _G[{_operand(ins, roles, 'k')}]"
        if kind == "FORLOOP":
            a = _field_value(ins, roles.get("a"))
            return [f"R[{a}] = R[{a}] + 1"]
        if kind == "LOOPDEC":
            a = _field_value(ins, roles.get("a"))
            return [f"R[{a}] = R[{a}] - 1"]
        if kind == "SETLIST" and dst:
            return ["-- bulk table construction (see body comment)"]
        if kind == "CALL":
            if dst:
                return [f"{dst} = --[[ call sequence, see comment ]]" + " nil"]
            return ["-- call sequence (see body comment)"]
        if kind in ("JMP", "CMPJMP", "TESTJMP", "RET0", "RET1", "RET"):
            return []
        if kind in ("DECOY", "NOP"):
            return ["-- no effect"]
        return None

    @staticmethod
    def _value_operand(ins: Instr, h: Handler) -> str:
        for note in h.notes:
            if note.startswith("value="):
                tok = note.split("=", 1)[1]
                if tok.startswith("R["):
                    return "R[%s]" % tok[2:-1]
                if tok.startswith("K["):
                    return "K[%s]" % tok[2:-1]
                if tok.startswith("F["):
                    return str(_field_value(ins, int(tok[2:-1])))
                return tok
        return "nil"

    # ------------------------------------------------------------- predicates
    def _cond(self, ins: Instr, h: Handler) -> str:
        cmp = next((n.split("=")[-1] for n in h.notes if n.startswith("cmp=")), "")
        roles = h.roles
        a = roles.get("ca")
        b = roles.get("cb")
        lhs = "R[%d]" % _field_value(ins, a) if a is not None else "nil"
        if cmp in ("truthy", "falsy"):
            return lhs if cmp == "truthy" else f"not {lhs}"
        rhs = None
        if b is not None:
            rhs = "R[%d]" % _field_value(ins, b)
        elif "ck" in roles:
            rhs = "K[%d]" % _field_value(ins, roles["ck"])
        if rhs is None:
            return lhs
        lua_cmp = {v: k for k, v in _REGOPS.items()}.get(cmp, "==")
        return f"{lhs} {lua_cmp} {rhs}"

    def _loop_cond(self, ins: Instr, h: Handler) -> str:
        cmp = next((n.split("=")[-1] for n in h.notes if n.startswith("cmp=")), "le")
        a = h.roles.get("a")
        lim = h.roles.get("limit")
        lhs = "R[%d]" % _field_value(ins, a)
        rhs = "R[%d]" % _field_value(ins, lim) if lim is not None else "0"
        return f"{lhs} {_REGOPS_INV.get(cmp, '<=')} {rhs}"

    def _jump_table_target(self, ins: Instr, key_field: int) -> Optional[int]:
        table = self.c.protos
        # the jump table lives in each prototype's context under a fixed key
        for proto in table.values():
            raw = proto.tables.get("6386804") or {}
            items = raw.get("items") or []
            mapping: Dict[int, int] = {}
            for pair in items:
                try:
                    k = pair[0]
                    v = pair[1]
                    kv = k.get("v") if isinstance(k, dict) else k
                    vv = v.get("v") if isinstance(v, dict) else v
                    if isinstance(kv, (int, float)) and isinstance(vv, (int, float)):
                        mapping[int(kv)] = int(vv)
                except Exception:
                    continue
            if mapping:
                key = ins.f(key_field)
                if key in mapping:
                    return mapping[key]
        return None


_REGOPS_INV = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "==", "ne": "~="}


def ins_next(ins: Instr) -> List[int]:
    """Program counters the harness observed for this instruction."""
    nxt = getattr(ins, "next", None)
    if nxt is None:
        return [ins.pc + 1]
    return [int(x) for x in nxt]


def lift_program(program: Program, handlers: Dict[int, List[Handler]]
                 ) -> Tuple[str, str, Dict[str, int]]:
    """Lift the payload of ``program``; returns (lua, listing, stats)."""
    container = program.payload()
    if container is None:
        raise SystemExit("no container with prototypes found")
    lifter = Lifter(container, handlers)
    lua = lifter.lift()
    listing = lifter.listing()
    stats = dict(lifter.stats)
    stats["protos"] = len(container.protos)
    return lua, listing, stats
