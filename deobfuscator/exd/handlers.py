"""Static recovery of opcode semantics from the captured virtual machine.

The ExFuscator VM emitter writes its instruction handlers as *literal Lua
functions* into a dispatch table::

    local h = up[6387041]
    ...
    [196]=function(aat,ajb,aan,apf,aen) ajb[apf[3]+aan]=ajb[apf[4]+aan]-apf[2] return aen end

The handler names, operand register names and helper names are randomised per
build, but the *shape* of every body is fixed by the emitter's templates.  This
module harvests those bodies from the captured payload source, rewrites them to
a normalised form, and classifies them into canonical operations.

Normalisation maps the build-specific names to a stable vocabulary:

===================  ==================================================
`ajb[apf[N]+aan]`    ``R[N]``  -- register *N* of the current frame
`apf[N]`             ``F[N]``  -- instruction field *N*
`dn(acm,apf[N])`     ``K[N]``  -- constant pool entry #F[N]
`aat.st.gm`          ``GM``    -- the globals table
`aat.st`             ``ST``    -- the builtin/string table
`aat.jc`             ``JC``    -- the per-prototype jump map
`aat.halt`           ``HALT``  -- the "returning" marker
`aen`                ``pc``    -- the program counter (returned = fallthrough)
===================  ==================================================
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Tuple

META_FIELDS = {1, 7, 8, 13}


# ---------------------------------------------------------------------------
# extracted handler
# ---------------------------------------------------------------------------
@dataclass
class Handler:
    """One handler body with its normalised and raw forms."""

    op_id: int
    raw: str
    norm: str = ""
    kind: str = "UNKNOWN"
    roles: Dict[str, int] = field(default_factory=dict)
    notes: List[str] = field(default_factory=list)
    variant: int = 0
    sub: List["Handler"] = field(default_factory=list)

    def role(self, name: str) -> Optional[int]:
        return self.roles.get(name)

    def __repr__(self) -> str:  # pragma: no cover - debugging helper
        return f"<handler op={self.op_id} {self.kind} {self.roles}>"


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------
HANDLER_SIG = "function(aat,ajb,aan,apf,aen)"


def _balanced_function(src: str, start: int) -> str:
    """Return the body of the function whose header starts at ``start``."""
    i = src.index("(", start)
    depth_p = 0
    while i < len(src):
        if src[i] == "(":
            depth_p += 1
        elif src[i] == ")":
            depth_p -= 1
            if depth_p == 0:
                i += 1
                break
        i += 1
    start = i
    depth = 1
    while i < len(src):
        if src.startswith("function", i) and not re.match(r"[A-Za-z0-9_]",
                                                         src[i + 8:i + 9] or " "):
            depth += 1
            i += 8
            continue
        if re.match(r"end\b", src[i:]) and not re.match(r"[A-Za-z0-9_]",
                                                       src[i - 1:i] or " "):
            depth -= 1
            i += 3
            if depth == 0:
                return src[start:i - 3]
            continue
        i += 1
    return src[start:]


LITERAL_OP = re.compile(r"\[\s*(\d{1,6})\s*\]\s*=\s*function\(aat,ajb,aan,apf,aen\)")
GROUP_OP = re.compile(r"([A-Za-z_][A-Za-z0-9_]{0,20})\[\s*(\d{1,6})\s*\]=\s*\{"
                      r"function\(aat,ajb,aan,apf,aen\)")


def extract_handlers(source: str) -> Dict[int, List[Handler]]:
    """Harvest every handler body keyed by its build opcode."""
    out: Dict[int, List[Handler]] = {}
    for m in LITERAL_OP.finditer(source):
        body = _balanced_function(source, m.start())
        out.setdefault(int(m.group(1)), []).append(Handler(op_id=int(m.group(1)),
                                                           raw=body))
    # variant groups: name[op]={f1,f2,...}
    for m in GROUP_OP.finditer(source):
        op = int(m.group(2))
        pos = m.end() - len(HANDLER_SIG)
        idx = 0
        while True:
            nxt = source.find(HANDLER_SIG, pos)
            if nxt < 0:
                break
            # stop when the enclosing table literal has ended
            close = source.find("}", pos)
            if close >= 0 and close < nxt:
                break
            body = _balanced_function(source, nxt)
            out.setdefault(op, []).append(Handler(op_id=op, raw=body, variant=idx))
            idx += 1
            pos = nxt + len(body)
            if idx > 8:
                break
    return out


# ---------------------------------------------------------------------------
# normalisation
# ---------------------------------------------------------------------------
_REG = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\[(apf\[\d+\])(?:\+(\d+))?\+aan\]")


def normalise(body: str, source: str = "") -> str:
    """Rewrite a handler body into the canonical vocabulary."""
    s = " ".join(body.split())
    # registers: obj[apf[N]+aan] -> R[N];  obj[apf[N]+k+aan] -> R[N+k]
    s = re.sub(r"[A-Za-z_][A-Za-z0-9_]*\[\s*apf\[(\d+)\]\s*\+\s*(\d+)\s*\+aan\]",
               r"R[\1+\2]", s)
    s = re.sub(r"[A-Za-z_][A-Za-z0-9_]*\[\s*apf\[(\d+)\]\s*\+\s*([A-Za-z_][A-Za-z0-9_]*)\s*\+aan\]",
               r"R[\1+X]", s)
    s = re.sub(r"[A-Za-z_][A-Za-z0-9_]*\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*\+aan\]", r"R[X]", s)
    s = re.sub(r"[A-Za-z_][A-Za-z0-9_]*\[\s*apf\[(\d+)\]\s*\+aan\]", r"R[\1]", s)
    # constant pool lookups and substring helpers
    s = re.sub(r"[A-Za-z_][A-Za-z0-9_]*\(\s*acm\s*,\s*apf\[(\d+)\]\s*\)", r"K[\1]", s)
    s = s.replace("aat.st.gm", "GM").replace("aat.st", "ST")
    s = s.replace("aat.jc", "JC").replace("aat.halt", "HALT")
    s = s.replace("aat.P", "CTX").replace("aat.uv", "UV")
    s = re.sub(r"local acm=CTX\s*", "", s)
    # remaining instruction fields
    s = re.sub(r"\bapf\[(\d+)\]", r"F[\1]", s)
    s = re.sub(r"\baen\b", "pc", s)
    s = re.sub(r"\baan\b", "base", s)
    s = re.sub(r"\baat\b", "S", s)
    s = re.sub(r"\s+", " ", s).strip()
    s = strip_scaffolding(s)
    s = substitute_locals(s)
    s = strip_scaffolding(s)
    return s


def strip_scaffolding(s: str) -> str:
    """Remove template noise that carries no semantics."""
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r"^do\s+", "", s)
        s = re.sub(r"\s+return pc$", "", s)
        s = re.sub(r"\s+end$", "", s)
        s = re.sub(r"\(\s*(R\[\d+(?:\+\d+)?\]|K\[\d+\]|F\[\d+\])\s*\)", r"\1", s)
        s = re.sub(r"\(\s*((?:gh|GG)\([^()]*\))\s*\)", r"\1", s)
        s = re.sub(r"(?<![A-Za-z0-9_])\(([^()\[\]]*)\)", r"\1", s)  # harmless parens
        s = re.sub(r"\s+", " ", s).strip()
    return s


LOCAL_DECL = re.compile(r"local ([A-Za-z_][A-Za-z0-9_]*)=")


def substitute_locals(s: str, rounds: int = 4) -> str:
    """Inline `local x=<expr>` aliases so effects become explicit."""
    for _ in range(rounds):
        m = LOCAL_DECL.search(s)
        if not m:
            break
        name = m.group(1)
        start = m.end()
        # the expression ends at the next statement boundary
        depth = 0
        i = start
        while i < len(s):
            c = s[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and s.startswith(" local ", i):
                break
            elif depth == 0 and re.match(r"\s(if|then|return|elseif|else|end|for|while)\b", s[i:]):
                break
            elif depth == 0 and c == " " and re.match(r"R\[|pc=|UV=|GM\[|HALT", s[i + 1:]):
                break
            i += 1
        expr = s[start:i].strip()
        rest = s[i:]
        s = rest.strip()
        if not expr:
            continue
        s = re.sub(r"\b" + re.escape(name) + r"\b", lambda _m: "(" + expr + ")", s)
        s = strip_scaffolding(s)
    return s


# ---------------------------------------------------------------------------
# classification
# ---------------------------------------------------------------------------
_BIN = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod", "..": "concat"}
_REGOPS = {"==": "eq", "~=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}

R_REG = r"R\[(\d+)\]"
R_OFF = r"R\[(\d+)\+(\d+)\]"
VAL = r"(R\[\d+\]|R\[\d+\+\d+\]|K\[\d+\]|F\[\d+\]|true|false|nil|\{\}|-?[\w.]+)"

RE_ASSIGN = re.compile(rf"^(?P<lhs>{R_REG}|{R_OFF})=(?P<rhs>.+)$")
RE_BIN_RR = re.compile(rf"^(R\[\d+\])(\.\.|[+\-*/%])(R\[\d+\])$")
RE_BIN_RI = re.compile(rf"^(R\[\d+\])(\.\.|[+\-*/%])(F\[\d+\])$")
RE_BIN_RK = re.compile(rf"^(R\[\d+\])(\.\.|[+\-*/%])(K\[\d+\])$")
RE_BIN_IR = re.compile(rf"^(F\[\d+\])(\.\.|[+\-*/%])(R\[\d+\])$")
RE_NEG = re.compile(r"^-(R\[\d+\]|K\[\d+\]|F\[\d+\])$")
RE_LEN = re.compile(r"^#\(?(R\[\d+\]|K\[\d+\])\)?(?:\+F\[(\d+)\])?$")
RE_SETT = re.compile(rf"^R\[(\d+)\]\[(K\[\d+\]|F\[\d+\]|R\[\d+\])\]={VAL}$")
RE_GETT = re.compile(rf"^R\[(\d+)\]\[(K\[\d+\]|F\[\d+\]|R\[\d+\])\]$")
RE_NESTGET = re.compile(rf"^R\[(\d+)\]\[(K\[\d+\]|F\[\d+\])\]\[(K\[\d+\]|F\[\d+\])\]$")
RE_GSET = re.compile(r"^GM\[(K\[\d+\]|F\[\d+\]|R\[\d+\])\]=(.+)$")
RE_GGET = re.compile(r"^R\[(\d+)\]=(?:GM|GG|gh|GH)\((?:K|F)\[(\d+)\](?:,ST)?\)$")
RE_GGET2 = re.compile(r"^GM\[(K|F)\[(\d+)\]\]$")
RE_GGET_RHS = re.compile(r"^(?:GM|GG|gh|GH)\((?:(?:K|F)\[(\d+)\])(?:,ST)?\)$")
RE_UVSET = re.compile(r"^UV\[(F\[\d+\])\]\.r\[.+\]=")
RE_UVGET = re.compile(r"^UV\[(F\[\d+\])\]")
RE_JUMP = re.compile(r"^pc=(.+)$")
RE_IF = re.compile(r"^if (.+?) then (.+)$")
RE_FORPREP = re.compile(r"^F\[\d+\]")
RE_CALL = re.compile(r"R\[\d+\]\(")


STMT_START = re.compile(r"(?<![A-Za-z0-9_\[.])"
                        r"(?=(?:R\[\d+(?:\+\d+)?\](?:\[[^\]]*\])?|GM\[|UV\[)\s*=)")


def split_statements(body: str) -> List[str]:
    """Split a fused handler body into its individual statements."""
    starts = [m.start() for m in STMT_START.finditer(body)]
    if len(starts) < 2:
        return [body.strip()]
    parts = []
    for i, pos in enumerate(starts):
        end = starts[i + 1] if i + 1 < len(starts) else len(body)
        piece = body[pos:end].strip()
        piece = re.sub(r"\s+(local|if|for|return|end)\b.*$", "", piece).strip()
        if piece:
            parts.append(piece)
    return parts


def _field(tok: str) -> Optional[int]:
    m = re.fullmatch(r"[RK]F?\[(\d+)\]|F\[(\d+)\]", tok or "")
    if m:
        return int(m.group(1) or m.group(2))
    return None


def _reg(tok: str) -> Tuple[Optional[int], int]:
    """Return (field, offset) for a register token ``R[f]``/``R[f+k]``."""
    m = re.fullmatch(r"R\[(\d+)\]", tok or "")
    if m:
        return int(m.group(1)), 0
    m = re.fullmatch(r"R\[(\d+)\+(\d+)\]", tok or "")
    if m:
        return int(m.group(1)), int(m.group(2))
    return None, 0


def _slot(tok: str, name: str) -> Dict[str, int]:
    """Map an operand token to a role entry."""
    field, off = _reg(tok)
    if field is not None:
        if off:
            return {name + "_base": field, name + "_off": off}
        return {name: field}
    if tok.startswith("F["):
        return {"imm": int(tok[2:-1])}
    if tok.startswith("K["):
        return {"k": int(tok[2:-1])}
    return {}


def classify(h: Handler) -> Handler:
    s = h.norm or normalise(h.raw)
    h.norm = s

    # ---- interpreter-cache initialisation (no program-visible effect) --
    if re.fullmatch(r"if not (S\.\w+) then (S\.\w+)=\{\} (S\.\w+)=(S\.\w+)", s) \
            or re.fullmatch(r"(S\.\w+)=\{\}", s):
        h.kind = "NOP"
        h.notes.append("interpreter cache initialisation")
        return h

    # ---- anti-tamper guards and decoys ---------------------------------
    # Bodies whose only inputs are instruction *fields* cannot modify state;
    # they are the emitter's anti-tamper decoys (`if <tautology-ish> then
    # return -1 / error(...) end`).
    if "R[" not in s and re.search(r"F\[\d+\]", s) \
            and not re.search(r"\bpc\s*=", s) and "JC[" not in s:
        h.kind = "DECOY"
        if "error(" in s:
            h.notes.append("guard: raises on impossible input")
        else:
            h.notes.append("guard: halts on impossible input")
        return h

    # ---- control flow -------------------------------------------------
    m = RE_IF.match(s)
    if m:
        cond, tail = m.group(1), m.group(2)
        h.kind = "CMPJMP" if re.search(r"[<>=~]", cond) else "TESTJMP"
        cm = re.search(rf"R\[(\d+)\](==|~=|<|<=|>|>=)(R\[\d+\]|K\[\d+\]|F\[\d+\])", cond)
        if cm:
            h.roles["ca"] = int(cm.group(1))
            h.roles.update({k: v for k, v in _slot(cm.group(3), "cb").items()})
            h.notes.append(f"cmp={_REGOPS[cm.group(2)]}")
        else:
            tm = re.search(r"(not )?R\[(\d+)\]", cond)
            if tm:
                h.roles["ca"] = int(tm.group(2))
                h.notes.append("cmp=" + ("falsy" if tm.group(1) else "truthy"))
        if "JC[" in s:
            h.roles["target"] = -1
            h.notes.append("absolute target from jump map")
        else:
            fm = re.search(r"pc=pc\+F\[(\d+)\]|S?pc=F\[(\d+)\]", tail)
            if fm:
                h.roles["off"] = int(fm.group(1) or fm.group(2))
        return h

    m = RE_JUMP.match(s)
    if m:
        expr = m.group(1)
        if "JC[" in expr:
            h.kind, h.roles = "JMP", {"target": -1}
            h.notes.append("absolute target from jump map")
        elif re.fullmatch(r"CTX\[6386804\]\[F\[(\d+)\]\]", expr):
            h.kind = "JMP"
            h.roles = {"table_key": int(re.search(r"F\[(\d+)\]", expr).group(1))}
            h.notes.append("absolute target from the prototype jump table")
        else:
            fm = re.search(r"F\[(\d+)\]", expr)
            h.kind = "JMP"
            if fm:
                h.roles = {"off": int(fm.group(1))}
            else:
                h.roles = {}
                h.notes.append(f"target expr: {expr[:40]}")
        return h

    m = re.match(r"^HALT=\{n=(\d+)(?:,R\[(\d+)\])?.*\}?\s*return -1$", s)
    if m:
        n = int(m.group(1))
        h.kind = {0: "RET0", 1: "RET1"}.get(n, "RET")
        h.roles = {"count": n}
        if m.group(2):
            h.roles["b"] = int(m.group(2))
        return h
    if s in ("return -1", "HALT={n=0} return -1"):
        h.kind, h.roles = "RET0", {}
        return h
    if s == "return":
        h.kind = "RET0"
        return h

    # ---- loop increments followed by a branch ------------------------
    m = re.match(r"^(R\[(\d+)\])=R\[\d+\]([+-])1\s+if\s+(.+)$", s)
    if m:
        reg = int(m.group(2))
        cond = m.group(4)
        h.roles = {"a": reg}
        h.notes.append("step=" + m.group(3))
        cm = re.search(r"R\[(\d+)\]\s*(==|~=|<|<=|>|>=)\s*R\[(\d+)\]", cond)
        if "JC[" in s:
            h.kind = "FORLOOP"
            if cm:
                h.notes.append("cmp=" + _REGOPS[cm.group(2)])
                h.roles["limit"] = int(cm.group(3))
        else:
            h.kind = "LOOPDEC"
        return h

    # ---- assignments --------------------------------------------------
    m = RE_ASSIGN.match(s)
    if m:
        dst_tok = m.group("lhs")
        dst = int(re.match(r"R\[(\d+)", dst_tok).group(1))
        rhs = m.group("rhs")
        kind, roles, notes = _classify_rhs(dst, rhs, h.notes)
        if kind != "OTHER":
            h.kind, h.roles, h.notes = kind, roles, notes
            return h

    # ---- stores into tables / arrays --------------------------------
    m = re.match(r"^R\[(\d+)\]\[(K\[\d+\]|F\[\d+\]|R\[\d+\])\]=(.+)$", s)
    if m:
        roles = {"b": int(m.group(1)), "value": -1}
        roles.update(_slot(m.group(2), "k"))
        h.kind = "SETT"
        h.roles = roles
        h.notes.append(f"value={m.group(3)}")
        return h
    m = re.match(r"^GM\[(K\[\d+\]|F\[\d+\])\]=(.+)$", s)
    if m:
        h.kind = "SETGLOBAL"
        h.roles = {**_slot(m.group(1), "k"), "value": -1}
        h.notes.append(f"value={m.group(2)}")
        return h
    m = re.match(r"^R\[(\d+)\]=(?:gh|GH)\((K\[\d+\]|F\[\d+\]),ST\)\[(K\[\d+\]|F\[\d+\])\]$", s)
    if m:
        h.kind = "GETT"
        h.roles = {"dst": int(m.group(1)), "b": -1, "k": _field(m.group(3)) or -1}
        h.notes.append(f"global table {m.group(2)}")
        return h

    # ---- numeric for loops -----------------------------------------
    m = re.match(r"^R\[(\d+)\]=R\[\d+\]([+-])1 if R\[\d+\](<=|>=|~=|<|>)R\[(\d+)\] then", s)
    if m:
        h.kind = "FORLOOP"
        h.roles = {"a": int(m.group(1)), "limit": int(m.group(4))}
        h.notes.append("cmp=" + _REGOPS[m.group(3)])
        h.notes.append("step=" + m.group(2))
        return h
    m = re.match(r"^R\[(\d+)\]=R\[\d+\]([+-])1 local zq if JC", s)
    if m:
        h.kind = "LOOPDEC"
        h.roles = {"a": int(m.group(1))}
        h.notes.append("step=" + m.group(2))
        return h

    # statement sequences that start with something else
    if s.startswith("error(") or re.match(r"^if .*F\[\d+\].*then error\(", s):
        h.kind = "DECOY"
        h.notes.append("anti-tamper guard (raises on impossible input)")
        return h
    m = re.match(r"^(R\[\d+\]=.+?)\s+if ", s)
    if m:
        inner = Handler(op_id=h.op_id, raw=h.raw, norm=m.group(1))
        classify(inner)
        if inner.kind not in ("OTHER", "NOP"):
            h.kind = inner.kind + "|BRANCH"
            h.roles = dict(inner.roles)
            h.notes = inner.notes + ["followed by a branch"]
            return h
    if RE_CALL.search(s) or "cv(" in s:
        h.kind = "CALL"
        dm = re.search(r"R\[(\d+)\]=", s)
        if dm:
            h.roles["dst"] = int(dm.group(1))
        fm = re.search(r"R\[(\d+)\]\+1", s)
        h.notes.append("indirect/call sequence")
        return h
    if re.search(r"for .* do .*R\[", s) and "JC[" in s:
        h.kind = "FORLOOP"
        fm = re.search(r"R\[(\d+)\]", s)
        if fm:
            h.roles["ca"] = int(fm.group(1))
        return h
    if re.search(r"for .* do .*R\[", s):
        h.kind = "SETLIST"
        fm = re.search(r"R\[(\d+)\]", s)
        if fm:
            h.roles["dst"] = int(fm.group(1))
        return h
    if "UV[" in s:
        h.kind = "UPVAL"
        return h
    if "GM" in s:
        h.kind = "GLOBAL"
        return h
    if re.fullmatch(r"F\[\d+\]", s) or (re.search(r"F\[\d+\]", s) and "R[" not in s):
        h.kind = "DECOY"
        h.notes.append("pure-immediate predicate / guard")
        return h
    # ---- fused multi-operation carriers --------------------------------
    parts = split_statements(s)
    if len(parts) > 1:
        subs: List[Handler] = []
        ok = True
        for idx, part in enumerate(parts):
            sub = Handler(op_id=h.op_id, raw=h.raw, norm=part, variant=idx)
            classify(sub)
            if sub.kind in ("OTHER", "NOP") and "R[" in part:
                ok = False
                break
            subs.append(sub)
        if ok and subs:
            h.kind = "FUSED"
            h.sub = subs
            h.roles = {}
            h.notes.append(f"{len(subs)} fused operations")
            return h

    if re.search(r"R\[\d+\]", s):
        h.kind = "OTHER"
        h.notes.append("unclassified")
    else:
        h.kind = "NOP"
        h.notes.append("no effect")
    return h


def _classify_rhs(dst: int, rhs: str, notes: List[str]):
    """Classify the right-hand side of `R[dst]=...`."""
    roles: Dict[str, int] = {"dst": dst}

    if rhs in ("true", "false"):
        return "LOADBOOL", roles | {"value": -1}, notes + [f"value={rhs}"]
    if rhs == "nil":
        return "LOADNIL", roles, notes
    if rhs == "{}":
        return "NEWTABLE", roles, notes
    if re.fullmatch(r"-?\d+(\.\d+)?", rhs):
        return "LOADI", roles, notes + [f"value={rhs}"]

    # plain copies
    src, off = _reg(rhs)
    if src is not None and not off:
        return "MOVE", roles | {"b": src}, notes
    if off:
        return "MOVE", roles | {"b_base": src, "b_off": off}, notes
    if rhs.startswith("K["):
        return "LOADK", roles | {"k": int(rhs[2:-1])}, notes
    if rhs.startswith("F["):
        return "LOADI", roles | {"imm": int(rhs[2:-1])}, notes

    # binary expressions
    for rx, kind in ((RE_BIN_RR, "ARITH"), (RE_BIN_RI, "ARITHI"),
                     (RE_BIN_RK, "ARITHK"), (RE_BIN_IR, "ARITHI")):
        m = rx.match(rhs)
        if m:
            a, op, b = m.group(1), m.group(2), m.group(3)
            roles.update(_slot(a, "b"))
            roles.update(_slot(b, "c") if not b.startswith(("F[", "K[")) else _slot(b, "c"))
            notes = notes + [f"op={_BIN[op]}"]
            if op == "..":
                return "CONCAT", roles, notes
            return kind, roles, notes

    m = re.fullmatch(r"R\[(\d+)\](?:\.\.R\[\d+(?:\+\d+)?\])+", rhs.replace(" ", ""))
    if m and ".." in rhs:
        roles |= {"b": int(m.group(1))}
        fields = [int(x) for x in re.findall(r"R\[\d+\+(\d+)\]", rhs)]
        roles["count"] = (max(fields) + 1) if fields else 2
        notes = notes + ["register range concatenation"]
        return "CONCAT", roles, notes

    m = RE_NEG.match(rhs)
    if m:
        roles.update(_slot(m.group(1), "b"))
        return "UNM", roles, notes
    if rhs.startswith("not "):
        roles.update(_slot(rhs[4:], "b"))
        return "NOT", roles, notes
    m = RE_LEN.match(rhs)
    if m:
        roles.update(_slot(m.group(1), "b"))
        if m.group(2):
            roles["imm"] = int(m.group(2))
        return "LEN", roles, notes

    # table accesses
    m = RE_NESTGET.match(rhs)
    if m:
        roles.update(_slot(m.group(1), "b"))
        roles.update(_slot(m.group(2), "k"))
        notes = notes + ["nested index"]
        return "GETT", roles, notes
    m = RE_GETT.match(rhs)
    if m:
        roles.update(_slot(m.group(1), "b"))
        roles.update(_slot(m.group(2), "k"))
        return "GETT", roles, notes
    m = RE_GGET.match(rhs)
    if m:
        return "GETGLOBAL", roles | {"k": int(m.group(2))}, notes
    m = RE_GGET_RHS.match(rhs)
    if m:
        return "GETGLOBAL", roles | {"k": int(m.group(1))}, notes

    # helper-mediated mutations
    m = RE_SETT.match(rhs.replace(" ", "")) if False else None
    flat = rhs
    m = re.match(rf"^R\[(\d+)\]\[(K\[\d+\]|F\[\d+\]|R\[\d+\])\]=(.+)$", flat)
    if m:
        roles.update(_slot(m.group(1), "b"))
        roles.update(_slot(m.group(2), "k"))
        roles["value"] = -1
        notes = notes + [f"value={m.group(3)}"]
        return "SETT", roles, notes
    m = re.match(r"^GM\[(K\[\d+\]|F\[\d+\])\]=(.+)$", flat)
    if m:
        roles.update(_slot(m.group(1), "k"))
        notes = notes + [f"value={m.group(2)}"]
        return "SETGLOBAL", roles, notes
    if "UV[" in rhs:
        fm = re.search(r"UV\[F\[(\d+)\]\]", rhs)
        if fm:
            roles["imm"] = int(fm.group(1))
        return "UPVAL", roles, notes
    if RE_CALL.search(rhs):
        roles["value"] = -1
        notes = notes + ["call sequence"]
        return "CALL", roles, notes
    if "GM" in rhs:
        return "GLOBAL", roles, notes
    notes = notes + [f"rhs={rhs[:40]}"]
    return "OTHER", roles, notes


def recover(source: str) -> Dict[int, List[Handler]]:
    """Extract and classify all handlers of a captured payload source."""
    handlers = extract_handlers(source)
    for op_id, variants in handlers.items():
        for h in variants:
            classify(h)
    return handlers


def summarise(handlers: Dict[int, List[Handler]]) -> Dict[str, int]:
    counts: Dict[str, int] = {}
    for variants in handlers.values():
        kind = variants[0].kind
        counts[kind] = counts.get(kind, 0) + 1
    return counts
