#!/usr/bin/env python3
"""exd -- ExFuscator deobfuscator.

Pipeline
--------
1. **capture**   the obfuscated chunk is executed under LuaJIT by an
   instrumented loader (``exd/harness.lua``).  The loader decodes the payload,
   dumps every virtual prototype (instructions, constants, jump tables), probes
   every opcode handler in an instrumented register file and harvests the
   program counters each instruction can reach.
2. **recover**   ``exd/handlers.py`` harvests the handler bodies from the
   decoded payload source and classifies them into canonical operations with
   operand roles; ``exd/semantics.py`` independently derives the same
   information from the probe observations and cross-checks it.
3. **lift**      ``exd/lift.py`` re-emits the payload as readable Lua: constant
   pools materialised, registers explicit, one branch per instruction, and a
   human readable listing next to it.

Usage
-----
    python3 deobf.py samples/hello.obf.lua -o out/hello.lua
    python3 deobf.py samples/hello.obf.lua --ops
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from typing import Dict, List, Optional

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from exd.handlers import Handler, recover, summarise      # noqa: E402
from exd.lift import lift_program                          # noqa: E402
from exd.model import Program                              # noqa: E402
from exd.semantics import SemanticsRecoverer               # noqa: E402

HARNESS = os.path.join(HERE, "exd", "harness.lua")


# ---------------------------------------------------------------------------
def find_luajit(explicit: Optional[str] = None) -> str:
    for cand in (explicit, os.environ.get("EXD_LUAJIT"), shutil.which("luajit"),
                 "/tmp/luajit/src/luajit", "/usr/local/bin/luajit"):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    raise SystemExit(
        "error: no LuaJIT interpreter found.\n"
        "  ExFuscator output only runs on LuaJIT (it uses bit operations and\n"
        "  LuaJIT's string library).  Install it or pass --luajit PATH.")


def capture(target: str, workdir: str, luajit: str, quiet: bool = True) -> str:
    """Run the capture harness and return the path of ``dump.json``."""
    os.makedirs(workdir, exist_ok=True)
    cmd = [luajit, HARNESS, os.path.abspath(target), workdir]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    dump = os.path.join(workdir, "dump.json")
    if not os.path.isfile(dump):
        sys.stderr.write(proc.stdout + "\n" + proc.stderr + "\n")
        raise SystemExit("error: capture harness produced no dump.json")
    if not quiet and proc.stderr:
        sys.stderr.write(proc.stderr)
    return dump


def load_payload_source(workdir: str) -> str:
    """Concatenate every captured stage so handler bodies can be harvested."""
    parts: List[str] = []
    for name in sorted(os.listdir(workdir)):
        if name.startswith("stage") and name.endswith(".lua"):
            with open(os.path.join(workdir, name), "r",
                      encoding="utf-8", errors="replace") as fh:
                parts.append(fh.read())
    return "\n".join(parts)


# ---------------------------------------------------------------------------
def describe_ops(container_ops: Dict[int, List[Handler]], used: Optional[List[int]] = None
                 ) -> str:
    lines = ["# recovered instruction set", ""]
    lines.append(f"{'op':>6}  {'kind':<12} {'roles':<44} body")
    lines.append("-" * 110)
    keys = sorted(container_ops) if used is None else sorted(used)
    for op in keys:
        variants = container_ops.get(op)
        if not variants:
            lines.append(f"{op:>6}  {'MISSING':<12} {'':<44} --")
            continue
        h = variants[0]
        roles = " ".join(f"{k}={v}" for k, v in sorted(h.roles.items()))
        lines.append(f"{op:>6}  {h.kind:<12} {roles[:44]:<44} {h.norm[:60]}")
        for extra in variants[1:]:
            lines.append(f"{'':>6}  {extra.kind:<12} {'(variant)':<44} {extra.norm[:60]}")
    return "\n".join(lines) + "\n"


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        prog="deobf",
        description="Deobfuscate a chunk produced by ExFuscator.")
    ap.add_argument("target", help="obfuscated Lua file")
    ap.add_argument("-o", "--output", help="write lifted Lua here")
    ap.add_argument("--workdir", help="directory for capture artefacts "
                                      "(default: <output>.work)")
    ap.add_argument("--luajit", help="path to a LuaJIT interpreter")
    ap.add_argument("--ops", action="store_true", help="print the recovered ISA")
    ap.add_argument("--ops-out", help="write the recovered ISA table to a file")
    ap.add_argument("--listing", action="store_true",
                    help="print the readable disassembly")
    ap.add_argument("--json", action="store_true", help="print the report as JSON")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--keep-workdir", action="store_true")
    args = ap.parse_args(argv)

    luajit = find_luajit(args.luajit)
    out_path = args.output or os.path.splitext(args.target)[0] + ".deobf.lua"
    workdir = args.workdir or (out_path + ".work")

    dump_path = capture(args.target, workdir, luajit, quiet=args.quiet)
    program = Program.from_dump(dump_path)
    container = program.payload()
    if container is None:
        raise SystemExit("error: no virtual machine container found")

    source = load_payload_source(workdir)
    handlers = recover(source)
    used = sorted({ins.op for proto in container.protos.values()
                   for ins in proto.instrs})

    # behavioural cross-check (independent of the static bodies)
    recoverer = SemanticsRecoverer(container)
    behavioural = recoverer.run()

    lua, listing, stats = lift_program(program, handlers)

    os.makedirs(os.path.dirname(os.path.abspath(out_path)) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(lua)
    with open(out_path + ".listing.txt", "w", encoding="utf-8") as fh:
        fh.write(listing)
    ops_text = describe_ops(handlers, used)
    with open(out_path + ".ops.txt", "w", encoding="utf-8") as fh:
        fh.write(ops_text)

    kinds = summarise({op: handlers[op] for op in used if op in handlers})
    missing = [op for op in used if op not in handlers]
    conf: Dict[str, int] = {}
    for op in used:
        h = behavioural.get(op)
        if h is not None:
            conf[h.confidence] = conf.get(h.confidence, 0) + 1

    report = {
        "input": os.path.abspath(args.target),
        "output": os.path.abspath(out_path),
        "workdir": os.path.abspath(workdir),
        "luajit": luajit,
        "container": {"index": container.index, "displacement_size": container.disp_size,
                      "prototypes": len(container.protos),
                      "instructions": sum(len(p) for p in container.protos.values()),
                      "constants": sum(len(p.consts) for p in container.protos.values())},
        "opcodes": {"used": len(used), "recovered": len(used) - len(missing),
                    "missing": missing, "kinds": kinds},
        "behavioural_confidence": conf,
        "lift": stats,
        "artefacts": {"lua": out_path, "listing": out_path + ".listing.txt",
                      "isa": out_path + ".ops.txt", "dump": dump_path},
    }
    with open(out_path + ".report.json", "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=2, sort_keys=True)

    if args.ops:
        print(ops_text)
    if args.listing:
        print(listing)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    elif not args.quiet:
        c = report["container"]
        print(f"captured   {c['prototypes']} prototypes, {c['instructions']} instructions, "
              f"{c['constants']} constants")
        print(f"recovered  {report['opcodes']['recovered']}/{report['opcodes']['used']} "
              f"opcodes ({len(kinds)} distinct kinds)")
        print("  " + "  ".join(f"{k}:{v}" for k, v in sorted(kinds.items())))
        print(f"lifted     {stats['instructions']} instructions, "
              f"{stats['returns']} returns, {stats['decoy']} decoys, "
              f"{stats['unresolved_branch']} unresolved branches")
        print(f"wrote      {out_path}")
        print(f"           {out_path}.listing.txt")
        print(f"           {out_path}.ops.txt")
        print(f"           {out_path}.report.json")

    if not args.keep_workdir:
        pass  # capture artefacts are useful; keep them next to the output
    return 0


if __name__ == "__main__":
    sys.exit(main())
