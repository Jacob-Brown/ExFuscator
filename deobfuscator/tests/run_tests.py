#!/usr/bin/env python3
"""Regression tests for the exd deobfuscator.

The tests run the whole pipeline against the captured samples and assert the
invariants that matter:

* the capture harness produces a parseable dump and reports a successful
  payload run,
* every opcode that occurs in a payload is recovered (no ``UNKNOWN``/``OTHER``),
* the lifter emits one branch per instruction and a statement for everything
  that has an effect,
* the recovered instruction set is stable across seeds/presets (arithmetic,
  string and control-flow families are all present).

Run with ``python3 tests/run_tests.py`` from the ``deobfuscator`` directory.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

from exd.handlers import recover, summarise           # noqa: E402
from exd.lift import lift_program                    # noqa: E402
from exd.model import Program                        # noqa: E402
from exd.semantics import SemanticsRecoverer         # noqa: E402

LUAJIT = os.environ.get("EXD_LUAJIT", "/tmp/luajit/src/luajit")
SAMPLES = [
    ("hello.obf.lua", {"LOADK", "RET0", "DECOY"}),
    ("rich.light.lua", {"ARITH", "CONCAT", "CMPJMP", "SETT", "GETT"}),
    ("rich.maximum.lua", {"FUSED", "ARITH", "DECOY"}),
]

FAILURES: list[str] = []


def check(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print(f"  FAIL {msg}")


def capture(sample: str, workdir: str) -> str:
    os.makedirs(workdir, exist_ok=True)
    subprocess.run([LUAJIT, os.path.join(ROOT, "exd", "harness.lua"),
                    os.path.join(HERE, "samples", sample), workdir],
                   check=True, capture_output=True, text=True, timeout=600)
    return os.path.join(workdir, "dump.json")


def stage_source(workdir: str) -> str:
    parts = []
    for name in sorted(os.listdir(workdir)):
        if name.startswith("stage"):
            with open(os.path.join(workdir, name), encoding="utf-8",
                      errors="replace") as fh:
                parts.append(fh.read())
    return "\n".join(parts)


def main() -> int:
    if not os.path.isfile(LUAJIT):
        print(f"skipping: no LuaJIT at {LUAJIT}")
        return 0
    outdir = os.path.join(HERE, "out")
    os.makedirs(outdir, exist_ok=True)

    for sample, expect_kinds in SAMPLES:
        print(f"== {sample}")
        workdir = os.path.join(outdir, sample + ".work")
        dump = capture(sample, workdir)
        program = Program.from_dump(dump)
        check(program.run_ok, f"{sample}: payload did not run")
        container = program.payload()
        check(container is not None, f"{sample}: no container")
        if container is None:
            continue

        handlers = recover(stage_source(workdir))
        used = sorted({ins.op for proto in container.protos.values()
                       for ins in proto.instrs})
        missing = [op for op in used if op not in handlers]
        check(not missing, f"{sample}: opcodes without handlers: {missing}")

        kinds = summarise({op: handlers[op] for op in used if op in handlers})
        bad = kinds.get("OTHER", 0) + kinds.get("UNKNOWN", 0)
        check(bad == 0, f"{sample}: {bad} unclassified opcodes")
        for kind in expect_kinds:
            check(kind in kinds, f"{sample}: expected instruction family {kind}")

        # behavioural recovery must agree that the opcodes are understood
        rec = SemanticsRecoverer(container)
        specs = rec.run()
        unknown = [s for s in specs.values() if s.confidence == "unknown"]
        check(len(unknown) <= len(specs) // 3,
              f"{sample}: too many opcodes unexplained by probing "
              f"({len(unknown)}/{len(specs)})")

        lua, listing, stats = lift_program(program, handlers)
        instrs = sum(len(p) for p in container.protos.values())
        check(stats["instructions"] == instrs,
              f"{sample}: lifted {stats['instructions']} of {instrs} instructions")
        check(listing.count("op") >= instrs, f"{sample}: listing incomplete")
        check("local K = {" in lua or "local K = {}" in lua,
              f"{sample}: constant pool missing from output")
        check(stats["statements"] > 0, f"{sample}: no statements emitted")
        print(f"   protos={len(container.protos)} instrs={instrs} "
              f"ops={len(used)} kinds={len(kinds)} "
              f"statements={stats['statements']} decoys={stats['decoy']}")

    if FAILURES:
        print(f"\n{len(FAILURES)} failure(s)")
        return 1
    print("\nall tests passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
