"""Data model for a captured ExVM program.

The capture harness (exd/harness.lua) dumps a JSON description of every
prototype the obfuscator embedded, the decoded instruction stream of each
prototype, the constant pools and a large batch of opcode-handler probe
observations.  This module turns that JSON into plain Python objects.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional


# ---------------------------------------------------------------- JSON values
def decode_value(node: Any) -> Any:
    """Convert the harness' tagged JSON value into a native Python value."""
    if node is None:
        return None
    if isinstance(node, (int, float, str, bool)):
        return node
    kind = node.get("t")
    if kind == "nil":
        return None
    if kind in ("n", "s", "b"):
        return node.get("v")
    if kind == "tbl":
        out = {}
        for pair in node.get("e") or []:
            k = decode_value(pair[0])
            v = decode_value(pair[1])
            if isinstance(k, (int, float)) and float(k).is_integer():
                k = int(k)
            try:
                out[k] = v
            except TypeError:          # unhashable key (nested table)
                out[repr(k)] = v
        return out
    if kind == "f":
        return _Function()
    if kind == "@ref":
        return _Ref()
    return None


class _Function:
    """Marker for a function value captured during probing."""

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        return "<function>"


class _Ref:
    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        return "<cycle>"


@dataclass
class ConstPool:
    """Constant pool of one prototype."""

    values: Dict[int, Any] = field(default_factory=dict)

    def get(self, index: int) -> Any:
        return self.values.get(index)

    def __len__(self) -> int:
        return len(self.values)


@dataclass
class Instr:
    """One decoded VM instruction."""

    pc: int
    op: int
    fields: Dict[int, int]
    next: List[int] = field(default_factory=list)

    def f(self, index: int, default: int = 0) -> int:
        return self.fields.get(index, default)

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        args = " ".join(f"f{k}={v}" for k, v in sorted(self.fields.items())
                        if k not in (1, 7, 8, 13))
        return f"<{self.pc}: op{self.op} {args}>"


@dataclass
class Proto:
    """A virtualized function."""

    id: int
    instrs: List[Instr] = field(default_factory=list)
    consts: ConstPool = field(default_factory=ConstPool)
    fields: Dict[str, Any] = field(default_factory=dict)
    tables: Dict[str, Any] = field(default_factory=dict)
    nparams: int = 0
    vararg: bool = False
    nregs: int = 0
    reg_base: int = 0
    children: List[int] = field(default_factory=list)
    upvalues: List[Any] = field(default_factory=list)
    ops: Dict[str, "OpSpec"] = field(default_factory=dict)
    name: str = ""

    # ------------------------------------------------------------------ helpers
    def handler_field(self, pc: int) -> Optional[int]:
        ins = self.instr(pc)
        return None if ins is None else ins.op

    def instr(self, pc: int) -> Optional[Instr]:
        if 0 <= pc - 1 < len(self.instrs):
            return self.instrs[pc - 1]
        return None

    def op_at(self, pc: int):
        ins = self.instr(pc)
        if ins is None:
            return None
        return self.ops.get(ins.op)

    def __len__(self) -> int:
        return len(self.instrs)


@dataclass
class OpSpec:
    """Recovered semantics of one build-specific opcode.

    ``kind`` names the canonical operation (``ADD``, ``LOADK``, ``CALL`` ...)
    while ``roles`` maps logical operand names to instruction field indexes.
    """

    op_id: int
    kind: str
    roles: Dict[str, int] = field(default_factory=dict)
    detail: Dict[str, Any] = field(default_factory=dict)
    confidence: str = "exact"

    def role(self, name: str, default: Optional[int] = None) -> Optional[int]:
        return self.roles.get(name, default)

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        return f"<op {self.op_id} {self.kind} {self.roles}>"


@dataclass
class ProbeResult:
    scen: str
    ok: bool
    ret: Any
    reads: List[int]
    writes: Dict[int, Any]
    ups: Dict[str, Any]
    pc: int
    err: Optional[str]
    init: Dict[int, Any] = field(default_factory=dict)
    tmut: List[Dict[str, Any]] = field(default_factory=list)
    gm: List[Dict[str, Any]] = field(default_factory=list)


@dataclass
class Container:
    """One embedded ExVM instance (an obfuscator "container")."""

    index: int
    disp_size: int
    protos: Dict[int, Proto] = field(default_factory=dict)
    runs: List[int] = field(default_factory=list)
    probes: Dict[str, List[ProbeResult]] = field(default_factory=dict)
    sample_fields: Dict[int, Dict[int, int]] = field(default_factory=dict)
    sample_proto: Dict[int, int] = field(default_factory=dict)

    def entry(self) -> Optional[int]:
        """Best guess for the payload entry prototype."""
        if not self.runs:
            return None
        # the payload entry is the prototype that is invoked with the script
        # arguments; in practice it is the first prototype called at top level
        # after the key-derivation stubs (which are much smaller).
        return self.runs[0]


@dataclass
class Program:
    input: str
    containers: List[Container] = field(default_factory=list)
    stages: List[str] = field(default_factory=list)
    run_ok: bool = True
    run_err: Optional[str] = None

    def payload(self) -> Optional[Container]:
        """Select the container that holds the user payload."""
        best = None
        best_key = None
        for cont in self.containers:
            if not cont.protos:
                continue
            ninstr = sum(len(p) for p in cont.protos.values())
            key = (cont.disp_size, ninstr)
            if best_key is None or key > best_key:
                best, best_key = cont, key
        return best

    # ------------------------------------------------------------------ parsing
    @classmethod
    def from_dump(cls, path: str) -> "Program":
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        prog = cls(input=data.get("input", ""),
                   stages=[s.get("path", "") for s in data.get("stages", [])],
                   run_ok=bool(data.get("ok")),
                   run_err=data.get("err"))
        for cdata in data.get("containers", []):
            cont = Container(index=int(cdata.get("index", 0)),
                             disp_size=int(cdata.get("dispSize", 0)),
                             runs=[int(r) for r in cdata.get("runs", [])])
            for pdata in cdata.get("protos", []):
                proto = Proto(id=int(pdata["id"]))
                for ins in pdata.get("instrs", []):
                    fields = {int(k): int(v) for k, v in (ins.get("f") or {}).items()}
                    proto.instrs.append(Instr(pc=int(ins["pc"]),
                                              op=int(fields.get(7, -1)),
                                              fields=fields,
                                              next=[int(x) for x in (ins.get("next") or [])]))
                for cst in pdata.get("consts", []):
                    proto.consts.values[int(cst["i"])] = decode_value(cst["v"])
                proto.fields = {k: decode_value(v) for k, v in (pdata.get("fields") or {}).items()}
                proto.tables = pdata.get("tables") or {}
                cont.protos[proto.id] = proto
            for opid, pdata in (cdata.get("ops") or {}).items():
                oid = int(re.match(r"(\d+)", opid).group(1))
                pid = int(pdata.get("sampleProto", -1))
                if pid >= 0:
                    cont.sample_proto.setdefault(oid, pid)
                cont.sample_fields[oid] = {int(k): int(v)
                                           for k, v in (pdata.get("sample") or {}).items()}
                results = []
                for r in pdata.get("results", []):
                    results.append(ProbeResult(
                        scen=r.get("scen", ""),
                        ok=bool(r.get("ok")),
                        ret=decode_value(r.get("ret")),
                        reads=[int(x["k"]) for x in r.get("reads", [])],
                        writes={int(w["k"]): decode_value(w["v"]) for w in r.get("writes", [])},
                        ups={u["name"]: decode_value(u["v"]) for u in r.get("ups", [])},
                        pc=int(r.get("pc", 0)),
                        err=r.get("err"),
                        init={int(k): decode_value(v)
                              for k, v in (r.get("init") or {}).items()},
                        tmut=[{"r": int(t["r"]), "k": decode_value(t.get("k")),
                               "v": decode_value(t.get("v"))}
                              for t in (r.get("tmut") or [])],
                        gm=[{"k": decode_value(g.get("k")),
                             "v": decode_value(g.get("v"))}
                            for g in (r.get("gm") or [])],
                    ))
                cont.probes[opid] = results
            prog.containers.append(cont)
        return prog
