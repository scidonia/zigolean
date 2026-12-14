# End-to-end correctness proof DAG

**Status:** active. Base `baaa986`. Target: a kernel-checked Lean theorem for the
shipped `loads`/`dumps` JSON library.

## Terminal claim

For the supported JSON-compatible Python object graph and input bytes:

```lean
theorem loads_dumps (x : PyJson) :
    PyLoads (PyDumps x) = .ok x

theorem dumps_loads (b : Bytes) (h : EncodableBytes b) :
    PyDumps (PyLoads b) = canonical b
```

plus the refusal/depth/surrogate/options/adapters correspondence.

The final theorem is only end-to-end if the items marked **external** below close.
They are named rather than assumed: the Zig compiler, the CPython interpreter,
the platform allocator and libc. No theorem in this repository can discharge them
without a formal semantics of those systems.

## Phase 0 — specification and boundary

| ID | Work | Depends on | Gate |
|---|---|---|---|
| E0 | **done** — freeze the terminal claim, supported Python/JSON subsets, options/adapters, and the external trust list | — | planner decision record |
| E1 | **done** — Formal `Json.Value`, `ValidDocument`, canonical form, byte/Unicode model | E0 | statements + witnesses |
| E2 | **done** — Reference serializer `encode` over `Json.Value` | E1 | statement |
| E3 | **done** — Reference parser `decode` linked to existing `decodeTape` | E1 | statement |
| E4 | **done** — Codec laws: `encode_valid`, `decode_encode`, canonicality | E2,E3 | proofs |

## Phase 1 — CPython model

| ID | Work | Depends on | Gate |
|---|---|---|---|
| C1 | **active** — Object universe and invariants for None/bool/int/float/str/bytes/list/tuple/dict | E0 | statements |
| C2 | Heap object, refcount, ownership, exception and borrow semantics | C1 | model + laws |
| C3 | API contract for every CPython entry point used by loads/dumps | C2 | exhaustive inventory |
| C4 | Allocator, `PyBytes`, private resize and Unicode-layout probes | C2 | contract or external |
| C5 | Python object graph ↔ `Json.Value` relation (`PyJson`, `Encodable`) | C1,E1 | statements |
| C6 | Options and adapter semantics (datetime, UUID, dataclass, enum, default) | C5 | statements |

## Phase 2 — loads refinement

| ID | Work | Depends on | Gate |
|---|---|---|---|
| L1 | Pure model of the fused parser: bytes → value/refusal | E3 | statement |
| L2 | Parser soundness, completeness and refusal precedence | L1,E4 | proofs |
| L3 | Zig source semantics/refinement for the fused parser and its helpers | L1,C3 | proof or external |
| L4 | CPython builder refinement: list/dict/scalars/key cache/UTF-8 | L3,C3,C5 | proof |
| L5 | End-to-end `PyLoads` theorem, including limits/depth/surrogates | L2,L4,C6 | proof |

## Phase 3 — dumps refinement

| ID | Work | Depends on | Gate |
|---|---|---|---|
| D1 | Pure encoder model for ints, floats, strings, containers, options | E2,E4 | statement |
| D2 | Encoder validity/round-trip/cycle/refusal laws | D1 | proofs |
| D3 | Zig source refinement for the dumps encoder and write path | D1,C3 | proof or external |
| D4 | CPython reader/adapter refinement and snapshot semantics | D3,C3,C6 | proof |
| D5 | End-to-end `PyDumps` theorem, including options/adapters/errors | D2,D4 | proof |

## Phase 4 — integration and external boundary

| ID | Work | Depends on | Gate |
|---|---|---|---|
| X1 | `loads_dumps` theorem over `PyJson` | L5,D5,C5 | proof |
| X2 | `dumps_loads` canonical/refusal theorem | L5,D5,E4 | proof |
| X3 | Zig compiler correctness or verified translation validation | L3,D3 | **external** |
| X4 | CPython interpreter correctness for the modeled API | C2–C6 | **external** |
| X5 | libc/allocator/machine semantics | C4,X3 | **external** |
| X6 | Final kernel-checked theorem and axiom/trust report | X1,X2,X3,X4,X5 | proof + review |

## Status and gates

- E0–E3 first wave: specification, reference codec, CPython inventory, Zig inventory.
- No theorem is accepted without a witness, `#print axioms` inside
  `{propext, Classical.choice, Quot.sound}`, and a reviewed statement.
- X3–X5 cannot be claimed by repository proofs; E0 must keep them explicit in the
  final theorem's trust base.
- The existing `ParserProof/Soundness/Tape.lean` is reusable evidence for E3/L2,
  not for the fused Zig path or `dumps`.

## Wave 1 findings and refinement expansion

The CPython and Zig inventories revise L3/D3 from single refinement items into
separate semantics, model, and refinement obligations.

### CPython boundary

- No Python headers, no limited API: hand-declared CPython 3.12/x86-64 ABI.
- 55 CPython functions (3 private), 18+3 data symbols, ~12 struct layouts.
- `zigolean_dumps.zig` has no CPython symbols; it writes through an `Owner`
  vtable. `zigolean_sink.zig` only aliases CPython types.
- `zigolean_dom.zig` and `zigolean_json_ext.zig` hold the actual boundary.
- `PyObject`/`PyVarObject`/float/long/Unicode offsets are partly probed and
  partly hard-coded; private `_PyBytes_Resize`, dict known-hash/presized, and
  Unicode layouts need explicit contracts or external assumptions.
- Allocator, refcount, exception, borrow and buffer lifetimes are all in scope.

### Zig boundary

- `loads` is the fused recursive-descent parser plus in-walk CPython
  construction (`zigolean_fused_ext.zig`, `zigolean_tiny_ext.zig`,
  `zigolean_dom.zig`).
- `dumps` is a CPython object walker (`zigolean_json_ext.zig`) over the
  CPython-free writer (`zigolean_dumps.zig`).
- The existing Lean model covers the pinned tape producer/walk and a small
  tape-fold builder; it does not model the fused parser, sink, encoder,
  allocation, or the Zig features used by the fast path.
- L3/D3 are therefore mostly new formalization, not reuse.

### Added items

| ID | Work | Depends on | Gate |
|---|---|---|---|
| Z0 | **active** — Formal Zig subset semantics for the features used by the fast path | E0 | statements |
| Z1 | Parser algorithm model: fused and tiny parser over bytes | L1 | statement |
| Z2 | Parser model soundness/refusal/limits | Z1,L2 | proofs |
| Z3 | Zig parser refinement: source semantics -> Z1 | Z0,Z1 | proof or external |
| Z4 | CPython builder model: scalar/string/container/refcount/key cache | Z3,C3,C5 | statements/proofs |
| Z5 | Encoder algorithm model: object graph -> bytes/options/errors | D1 | statement |
| Z6 | Encoder model soundness/round-trip/cycle/refusal | Z5,D2 | proofs |
| Z7 | Zig encoder refinement: source semantics -> Z5 | Z0,Z5 | proof or external |
| Z8 | CPython reader/adapter refinement and snapshot semantics | Z7,C3,C6 | proofs |
| C7 | CPython private API/allocator/refcount contracts for the used surface | C2,C4 | model + laws |
| C8 | CPython interpreter/machine semantics (external) | C1-C7 | **external** |

L3 = Z0+Z1+Z2+Z3+Z4; D3 = Z0+Z5+Z6+Z7+Z8. X3 may be satisfied by a verified
translation validator, otherwise it remains external.

## Current execution status

**Landed on main (`3b1377a`)**

- E0-E4: JSON value/canonical model, reference encode/decode, four codec laws.
- Z0: formal Zig subset syntax/semantics and refinement interface.
- C1-C3: CPython object/ownership model, refcount/exception laws, per-API contracts.
- D1: formal encoder model for shipped `dumps` policies.

**Partially complete / blocked**

- L1: fused-parser model modules compile; `Witnesses.lean` is unverified, so L2 and
  Z1/Z2 remain blocked. No commit; worktree `/home/gavin/.omp/wt/l1`.
- D2: B1-B4/S3/S5-S7 closed; S1/S4 open, S2 refuted by a kernel-checked
  counterexample, S8 conditional on missing `Float.Model` facts. Four `sorry`s;
  no commit; worktree `/home/gavin/.omp/wt/d1x`.

**Not started**

- C4: allocator, bytes, private resize and Unicode-layout contracts.
- C5: Python object graph <-> JSON value relation.
- C6: options and adapter semantics.
- C7: private API/allocator/refcount model consolidation beyond C3.
- L2-L5; Z1-Z4; D3-D5; Z5-Z8; X1, X2, X6.
- Tiny-parser, large-document, noncharacter, and option/refusal correspondence
  beyond the existing differential tests.

**External / not provable in this repository**

- X3: Zig compiler correctness or verified translation validation.
- X4/C8: CPython interpreter semantics for the modeled API.
- X5: libc/allocator/machine semantics.

Consequence: even after L/D/X1/X2/X6, the terminal theorem is conditional on
X3-X5 unless those systems are separately verified. The repository can prove the
model, contracts, and refinements it owns, not the toolchain/interpreter below them.

## North-star revision: shipped-source correctness and memory safety

The target is the current Python library version, at or above orjson parity, with
a proof that the shipped source path has no memory-safety violation for the
modeled CPython surface. The runtime/compiler/interpreter boundary remains X3-X5.

Added obligations:

| ID | Work | Depends on | Gate |
|---|---|---|---|
| M1 | Zig execution memory model for the fast path: allocation, ownership, pointer/offset validity, no use-after-free/double-free/OOB | Z0,C2 | model |
| M2 | Parser and encoder source-level memory-safety proof over M1 | M1,Z3,Z7 | proof |
| M3 | Allocator/CPython buffer/private-layout safety contracts, including failure paths | C4,C7 | proof or external split |
| M4 | FFI/ABI memory-safety boundary and non-vacuity witnesses | M1,M3 | proof + review |
| M5 | Performance-preservation gate: no unproven rewrite may fall below orjson parity on the recorded corpus | D5,X1 | benchmark |

C4 must be completed before M3; C5 before Z4/Z8. No memory-safety claim may rely
on differential tests alone.

## Remaining north-star DAG (after L2/L29b)

Status: active. Main ad6b899. Proved: E1-E4, Z0, C1-C7, D1-D2 (conditional S8), M1, L1-L2/L29b.
Remaining items:
- N1 Float glue: complete `Float.Model` canonical inverse and `Float.ofNat` fast-path agreement; realize `FloatModelGlue` and make S8 unconditional.
- N2 Parser refinement: formal source-level refinement of the actual Zig fused parser/loader (`zigolean_fused_ext`, `zigolean_sink`, `zigolean_dom`) to L1/L2 and M1, including memory safety.
- N3 Encoder refinement: formal source-level refinement of the actual Zig encoder (`zigolean_dumps`) to D1/D2 and M1, including snapshot/options/adapters and memory safety.
- N4 Memory/FFI bridge: connect M1/C1-C7 to the actual Zig/CPython ABI, allocator, input buffers, private APIs, ownership, and error paths; discharge M2-M4 under the CPython/compiler interface.
- N5 Integration X1: `loads_dumps` end-to-end theorem over supported PyJson objects.
- N6 Integration X2/X6: `dumps_loads` canonical/refusal theorem and final report.
- N7 External trust: Zig compiler/LLVM/ABI (X3), CPython interpreter (X4/C8), libc/allocator/machine (X5). These are not repository proofs; they remain explicit assumptions or require external verification.

Dependencies: N1 independent; N2/N3/N4 independent foundations; N5 after N1/N2/N3/N4; N6 after N5; N7 external across all claims.
Gates: all proof files sorry-free, no native_decide, allowed axioms only, whole-project kernel check, z1/z7, Pass 1/Pass 2/drift; no claim of unconditional end-to-end until N7 is separately discharged.
