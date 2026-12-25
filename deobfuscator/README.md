# exd — ExFuscator deobfuscator

`exd` takes a chunk produced by [ExFuscator](../README.md) and turns it back into
readable Lua: encrypted strings/number constants materialised, the virtual
machine's instruction set recovered, anti-tamper decoys identified, and every
virtual prototype re-emitted as explicit register code.

It is a *dynamic* deobfuscator: the payload is executed once under an
instrumented loader, which is what makes the obfuscator's own decoders do the
work of unpacking. No key, seed or build layout has to be guessed.

```
python3 deobf.py samples/hello.obf.lua -o out/hello.lua
```

## Requirements

* **LuaJIT** — ExFuscator output only runs on LuaJIT (bit operations, `string`
  library behaviour). Pass `--luajit PATH` or set `EXD_LUAJIT`.
* Python 3.10+ (standard library only).

## What it produces

For `out/hello.lua`:

| file | contents |
| --- | --- |
| `out/hello.lua` | lifted Lua: one function per virtual prototype, constant pools materialised, registers and `pc` explicit |
| `out/hello.lua.listing.txt` | readable disassembly: `pc`, build opcode, recovered instruction family, recovered statement, normalised handler body |
| `out/hello.lua.ops.txt` | the recovered instruction set: every opcode with its operand roles |
| `out/hello.lua.report.json` | machine-readable report (coverage, families, artefacts) |
| `out/hello.lua.work/` | capture artefacts: `dump.json`, `stage1.lua`, `stage2.lua` (the decrypted payload) |

Example listing (`out/hello.lua.listing.txt`):

```
=== prototype 7: 6 instructions, 10 constants
     1  op127   MOVE       R[1] = R[1]     ; R[2]=R[3]
     2  op152   LOADNIL    R[1] = nil      ; R[2]=nil
     3  op153   LOADK      R[1] = K[3]     ; R[2]=K[5]
     4  op112   UNM        R[4] = -R[3]    ; R[2]=-R[3]
     6  op193   RET1       return R[2]     ; HALT={n=1,R[2]} return -1
```

and the corresponding lifted function carries the decoded constant pool:

```lua
local function proto7(...)
  local K = { [1] = "nwzfw", [2] = -865474, [3] = "zkidx",
              [4] = "aavlzwaljs", [5] = 273378, ... }
  local R, pc = {}, 1
  while true do
    if pc == 1 then R[1] = R[1]; pc = pc + 1
    ...
    elseif pc == 6 then return R[2]
    end
  end
end
```

## How it works

### 1. Capture (`exd/harness.lua`)

The harness installs a pass-through `loadstring`/`load` hook and runs the chunk
under LuaJIT. Every stage the loader decrypts is written to disk. When the VM
module has been built, the harness locates the container context tables
(constant cache, instruction blobs, sub-prototype descriptors, per-opcode
handler dispatch table) and dumps:

* each prototype's **decoded instruction stream** (`pc`, all 13 instruction
  fields, build opcode id),
* each prototype's **constant pool**, already decoded by the obfuscator's own
  routines,
* each prototype's small tables (jump maps, prototype metadata),
* **handler probes**: every opcode's handler is called in an instrumented
  register file under ten register scenarios (numeric, reversed numeric, equal,
  zero, strings, tables, functions, booleans, mixed) with the instruction's real
  field values and again with *synthetic* field values (`ins[i] = 300 + i`),
  recording which registers were read, which were written and what values landed
  there, whether a table or the globals table was mutated, and the returned
  program counter,
* **control-flow edges**: each instruction's own handler is executed in a
  scratch state under a dozen register fillers and the set of reachable program
  counters is recorded, which resolves jumps that depend on runtime tables.

### 2. Instruction set recovery (`exd/handlers.py`, `exd/semantics.py`)

Two independent routes, so they cross-check each other.

**Static.** The emitter writes its handlers as literal Lua functions into the
dispatch table, e.g.

```lua
[196]=function(aat,ajb,aan,apf,aen) ajb[apf[3]+aan]=ajb[apf[4]+aan]-apf[2] return aen end
```

`handlers.py` harvests every body (including handlers stored in variant groups),
normalises the build-specific names into a stable vocabulary —

```
ajb[apf[3]+aan]  ->  R[3]     (register operand, field 3)
apf[2]           ->  F[2]     (immediate operand, field 2)
dn(acm,apf[5])   ->  K[5]     (constant pool operand, field 5)
aat.st.gm        ->  GM       (globals table)
aat.jc           ->  JC       (jump map)
```

inlines `local` aliases, peels the template scaffolding and then classifies the
result into instruction families with operand roles: `MOVE`, `LOADK`, `LOADI`,
`ARITH`, `ARITHI`, `ARITHK`, `CONCAT`, `UNM`, `NOT`, `LEN`, `NEWTABLE`,
`GETT`/`SETT` (register, constant and immediate keys), `GETGLOBAL`/`SETGLOBAL`,
`CMPJMP` (eq/ne/lt/le/gt/ge), `TESTJMP` (truthiness), `JMP` (relative, jump-map
and jump-table targets), `FORLOOP`, `LOOPDEC`, `SETLIST`, `CALL`, `RET0`/`RET1`,
plus `DECOY` for the anti-tamper guards (`if <arithmetic that never holds> then
return -1 / error(950xxx)`) and `NOP` for interpreter-cache setup. Procedures
that perform several of these at once — the emitter's *fused* super-operators at
the `maximum` preset — are split into their component statements and reported as
`FUSED`.

**Behavioural.** `semantics.py` ignores the source text and derives the same
information from the probe observations: destination fields from synthetic-field
writes, source fields from synthetic-field reads, then fits the observed values
against expression candidates (copies, unary, binary register/immediate/constant
forms, concatenation, length, table access, constant loads, NaN from `0 % 0`,
truthiness, and comparisons over 10 scenarios, including register-vs-constant
comparisons). It is used as an independent verifier: a disagreement between the
two routes is visible in `report.json` (`behavioural_confidence`).

### 3. Lifting (`exd/lift.py`)

Each prototype becomes

```lua
local function protoN(...)
  local K = { ... }          -- decoded constant pool
  local R = {}               -- register file
  local pc = 1
  while true do
    if pc == 1 then -- op67 LOADI
      R[2] = 0
      pc = pc + 1
    ...
    elseif pc == k then -- op196 ARITH
      R[7] = R[12] - 5
      if R[7] <= K[3] then pc = 41 else pc = pc + 1 end
    ...
    end
  end
end
```

Register numbers, field indices, constant indices and jump targets are all
resolved; decoys become comments; fused instructions expand into their component
statements. Literal constants (including strings recovered from the string
encryption layer) are emitted as Lua literals.

## Measured results

On the three checked-in fixtures (`tests/run_tests.py` asserts these):

| fixture | preset | prototypes | instructions | opcodes used | recovered | families | statements | decoys |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `hello.obf.lua` | light | 8 | 136 | 54 | 54 | 22 | 138 | 38 |
| `rich.light.lua` | light | 9 | 358 | 77 | 77 | 24 | 293 | 45 |
| `rich.maximum.lua` | maximum | 9 | 424 | 107 | 107 | 25 | 433 | 65 |

Every opcode that occurs in a payload is recovered; no instruction is left
unclassified. Opcode numbering is reshuffled per build, and the recovered table
differs between builds — that is expected and is exactly what the recovery step
is for.

## Known limits

* **Control-flow targets.** Most jumps are resolved from the harvested edges or
  from the prototype's jump table. Conditional branches whose taken edge the
  probe fillers never produce (typically comparisons against a specific constant
  or a table-typed value) are emitted with a comment and fall through; the
  report counts them as `unresolved_branch` (16/358 for `hello`, 46/358 for
  `rich.light`, 54/424 for `rich.maximum`). The *listing* is complete for those
  instructions even when the flow edge is not.
* **Call/upvalue/table-bulk families** (`CALL`, `SETLIST`, `UV`, string-method
  dispatch) are identified and shown with their full normalised bodies, but the
  lifted statement is a comment rather than executable code, because they rely
  on runtime helpers of the original VM module.
* The emitted Lua is a faithful *decompilation*, not a drop-in replacement for
  the original script: the payload is a virtualised function body, so the top
  level entry point still needs the argument convention recovered from the
  container. Use the listing as the primary artefact when auditing.
* Capture requires executing the sample once (which runs its payload). Use a
  sandbox.

## Layout

```
deobfuscator/
├── deobf.py              CLI driver
├── exd/
│   ├── harness.lua       instrumented loader + probe/edge capture
│   ├── model.py          dump → Python data model
│   ├── handlers.py       static handler harvest, normalisation, classification
│   ├── semantics.py      behavioural recovery and cross-check
│   └── lift.py           Lua emission and listings
└── tests/
    ├── run_tests.py      end-to-end regression suite
    └── samples/          obfuscated fixtures (light and maximum presets)
```
