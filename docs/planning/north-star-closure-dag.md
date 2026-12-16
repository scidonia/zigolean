# North-star closure DAG

Status: active. Base `203c688`.

Terminal claim: the shipped Python library's `loads` and `dumps` implementations
meet the formal codec, parser, builder, memory-safety and performance contracts,
with no UAF, double-free, out-of-bounds or invalid-free path, conditional only on
the explicitly recorded external compiler/CPython/libc boundary.

## Remaining obligations

| ID | Item | Depends on | Current state |
|---|---|---|---|
| C1 | Parser source closure: encode and prove the remaining 28 parser source wall rows and 50 Z0 feature wall rows; derive shipped-parser source refinement | R2h, R5 | open |
| C2 | Encoder source closure: close remaining 3 encoder/CPython walls and derive shipped-encoder source/CPython-read refinement | R8g, R3, D1, D2 | open |
| C3 | Memory closure: finish R4c and prove parser/encoder/CPython boundary safety, admissibility, ownership and no-fault results | R4b, R4c, M1, N4 | active/open |
| C4 | Parser and builder refinement: instantiate `RefinesSource` for the actual parser and `loads` builder; prove `PyJson` construction matches `L`/C5 relations | C1, C2, L1/L2, C1-C7 | blocked |
| C5 | End-to-end integration: `loads_dumps`, `dumps_loads`, refusal/limits/UTF-8/noncharacter correspondence, and final theorem/report | C3, C4, R6-R9 | blocked |
| C6 | Performance preservation gate: public `loads`/`dumps` same-process paired benchmark across all workloads and adapters; no regression from proof-side changes | C5 | open; adapter parity landed, final gate not run |
| C7 | External boundary: X3 Zig compiler/translation validation, X4 CPython interpreter, X5 libc/allocator. Either discharge externally or record as explicit assumptions in the terminal theorem | C5 | external |

## Work rules

- All Lean, Zig, Python and benchmark work runs on session-owned remote workers.
- No local Lean, lake, Zig or Python build or scratch execution.
- Each item reports exact changed paths, source hashes, remote build exit, axiom
  census (`propext`, `Classical.choice`, `Quot.sound` only; no `sorryAx` or
  `native_decide`), z1/z7, drift, Pass 1 and Pass 2.
- No item is closed on a green build alone: statement fidelity, witness
  non-vacuity, whole-project check and final-byte evidence are required.
- External layers are not silently assumed proved. The final report must state
  the exact trust boundary.

## Memory-safety closure wave

Executing from `origin/main = d6b45cb`. The objective is to close the shipped-path
memory-safety obligation, not merely reduce counts:

| Lane | Scope | Completion gate |
|---|---|---|
| M1 ParserClosure | Remaining 28 parser source walls and 50 Z0 feature walls | shipped parser source refinement (or exact external walls) |
| M2 MemoryClosure | 40 builder/input walls, 5 raw-payload/C3 walls, `ParserAdmissible`, `InputOps.Admissible`, `MultiSafe`, C3 bridge | partial: 21 builder/input walls (7 source-contract rows, 4 refcount-lane rows in `RefcountLane`, 6 builder source contracts in `Utf8Strict`/`ListOwnership`/`DictOwnership`/`ReleaseInline`/`FusedSourceContracts`, and 9 Unicode writer/Fused control rows in `UnicodeSourceContracts`/`FusedControlContracts` closed), 5 exact raw-payload/C3 walls; `ShippedFaultFreedom` proves the conditional loads-boundary fault-freedom, one-release buffer-token and non-freeability results and the concrete `imageOps` C3 bridge; shipped `materialize` `ParserAdmissible` frame wall open |
| M3 Integration | C4 parser/builder refinement and C5 `loads_dumps`/`dumps_loads`/memory theorem assembly | kernel-checked end-to-end theorem conditional only on X3-X5 |

## M2 memory-closure evidence

- `RefcountLane`: pinned low-32-bit refcount-lane add, alias cast, wrap store
  and immortal saturation correspond to `Invocation.retainCachedModel` under
  `Invocation.MultiSafe` below the all-ones lane saturation boundary
  (`e.refcnt < 2^32 - 1`; the step up to the all-ones lane is covered, the
  all-ones non-immortal lane is the explicit saturation wall); closes
  `retainCached`, `newNone`, `newTrue`, `newFalse` (40 to 36 builder/input
  source walls).
- Builder source contracts: `Utf8Strict` pins and proves strict UTF-8 step and
  body-scan denotations with span-read safety (`utf8StepStrict`, `scanUtf8Body`);
  `ListOwnership` proves the `newListFromRefs` slot-image/steal contract under
  `Invocation.MultiSafe`; `DictOwnership` proves the `newDictFromRefs` pair-loop
  ownership/slot-clearing contract with hash and set-item failure frames and
  `objectHashCached`; `ReleaseInline` relates the inline `release` fast path to
  `releaseOne` below the 32-bit lane boundary; `FusedSourceContracts` proves
  `Fused.releaseRange` and `Fused.finishValue` over `FusedRefs.Valid`/`OwnedBound`
  conditions (36 to 30 builder/input source walls). `UnicodeSourceContracts`
  closes the three compact-Unicode writers (`newAsciiString`, `newUnicodeKnown`,
  `newUnicodeFromCodes`) with allocation-to-storage images, exact branch write
  semantics and content denotations; `FusedControlContracts` closes the Fused
  receiver `init`, `cacheUsable`, `begin`, `beginArray`, `buildList` and
  `buildDict` rows over the frame/stack receiver model (30 to 21 builder/input
  source walls). The 36 builder source-contract slices are pinned exactly in
  `BuilderSourceContracts`, and the 66-row structural anchor manifest lives in
  `SourceSlices`/`slices.tsv`.
- `ShippedFaultFreedom`: a non-Zig input cell and the static empty cell are
  non-freeable (refused with `foreignFree`); every parser span is readable; a
  buffer view releases its exact acquired borrow once, restoring the original
  borrow count, and a second release is refused when that count was zero; the
  loads boundary preserves cells and well-formedness; `releaseOneAll` cannot
  over-release; the concrete payload image `imageOps` satisfies
  `InputOps.Admissible` and the definitionally equivalent seven C3 clauses.
- Remaining M2 walls: the shipped `ParserAdmissible` frame (N4-IB3), the 21
  anchored builder/input source rows, and the 5 exact raw-payload/C3 walls
  (`RawPayloadResidualWall`).

All lanes are remote-only. External X3-X5 remain explicit trust assumptions.
