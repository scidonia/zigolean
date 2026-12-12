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
| E0 | Freeze the terminal claim, supported Python/JSON subsets, options/adapters, and the external trust list | — | planner decision record |
| E1 | Formal `Json.Value`, `ValidDocument`, canonical form, byte/Unicode model | E0 | statements + witnesses |
| E2 | Reference serializer `encode` over `Json.Value` | E1 | statement |
| E3 | Reference parser `decode` linked to existing `decodeTape` | E1 | statement |
| E4 | Codec laws: `encode_valid`, `decode_encode`, canonicality | E2,E3 | proofs |

## Phase 1 — CPython model

| ID | Work | Depends on | Gate |
|---|---|---|---|
| C1 | Object universe and invariants for None/bool/int/float/str/bytes/list/tuple/dict | E0 | statements |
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
