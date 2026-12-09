# Hoare and separation layer for the Zigolean source semantics

**Status:** delivered as a subset of this proposed design.
`Zigolean/Semantics/Model/StoreFacts.lean`,
`Zigolean/Theory/Hoare/Spatial.lean`, and
`Zigolean/Theory/Hoare/Triple.lean` are the delivered modules. H4 and H6
were not delivered; `BasicRules.lean`, `Frame.lean`, `Separation.lean`,
`MemorySafe.lean`, and `Witness.lean` were not created. The delivered
disposition is §10; the design above remains the original proposal.

## 1. Why

`Zigolean/Theory/Source/Basic.lean` already has a semantic total-correctness
contract:

```lean
SourceTotalCorrect (c : Config)
  (pre : StateAssertion) (post : ResultAssertion)
  (R : AllocId → Alloc → Prop)
```

and `Rules.lean` has the operational rules for sequence, branch, load, store,
and the counted loop. `PushRecPre`/`PushRecPost` and `PackNonzero` use this
directly.

The missing piece is a reusable proof system:

- a `Triple`/Hoare judgment rather than a fresh `SourceTotalCorrect` proof each
  time;
- sequence, branch, consequence, and frame rules stated once;
- a separation layer for “this write touches only this region”;
- a memory-safety specialization that composes rather than being reproved.

The JSON writer and the escape-list audit show the cost of hand composition.
The goal is to make the next kernel cheaper without replacing the semantics.

## 2. Scope

### In scope

- A shallow embedding of total-correctness Hoare triples over `Config`/`Steps`.
- `seq`, `ite`, `while`, `consequence`, and `frame` rules.
- A separating conjunction for heap regions and slice/pointer disjointness.
- A `MemorySafe` specialization: normal completion under a pre, with no
  reachable memory-fault terminal.
- Retrofit `pushRec` and `packNonzero` as instances.
- Reuse the existing `MemSafe`/`ENoMemFault` vocabulary where possible.

### Out of scope

- A new operational semantics or a new surface language.
- Replacing the existing `Ptr`/`Slice` fault model.
- An external Iris/CSem dependency in the first iteration.
- A weakest-precondition or verification-condition generator.
- Automatic separation-logic inference.
- Whole-JSON or compiled-program memory safety.
- Partial correctness or nondeterministic programs.

## 3. Design decisions

### 3.1 Total-correctness triples, not partial triples

The source machine is deterministic, but the project’s existing contracts are
total. Keep that:

```lean
def Triple (P : StateAssertion) (s : Stmt) (Q : ResultAssertion)
    (R : AllocId → Alloc → Prop) : Prop :=
  ∀ l h, P l h →
    SourceTotalCorrect ⟨l, h, .run s, []⟩ P Q R
```

`Triple` therefore means:

- from every `P` state,
- a finite execution returns a value and heap satisfying `Q`,
- every allocation satisfying `R` survives.

No partial-correctness variant is introduced in the first layer.

### 3.2 A shallow embedding

`Triple` is a definition over the existing semantics, not a new inductive proof
system. The rules are theorems about that definition. This keeps the trusted
base small and makes every Hoare rule auditable against `Steps`.

### 3.3 Separation is about heap regions, not syntactic ownership

The heap is allocation-id based. The separation layer must define a
heap-composition/disjointness interface for the actual `Heap` representation,
then instantiate it for:

- whole allocations;
- byte ranges;
- slice descriptors;
- pointer element ranges.

Do not introduce a second heap model. If `Heap` cannot be composed directly, add
a proved `HeapDisjoint`/`HeapUnion` interface with the required laws and use it
only where the semantics already permits.

### 3.4 Frame rule

The frame rule should reuse `FramePreserved` and the existing `HeapFrame`
relations from the writer development:

```text
Triple P s Q R
Triple (P * F) s (Q * F) R'
```

The exact post shape must account for the returned value and the final heap.
The first implementation may restrict the frame to allocations, then extend to
slices/pointers once the region algebra is proved.

### 3.5 Loops

`while_rule` reuses the existing `loop_body_rule` pattern: an invariant indexed
by a decreasing variant, plus an exit assertion. The Hoare layer should not
invent a second loop principle.

### 3.6 Memory safety

The existing `MemSafe`/`ENoMemFault` predicates are the semantic target. Define a
specialization:

```lean
def MemorySafe (P : StateAssertion) (s : Stmt) : Prop :=
  Triple P s (fun _ _ => True) ...
```

with the precise frame argument supplied by the caller. The important fact is
that total correctness already excludes a memory-fault terminal. Do not claim
that a Hoare triple itself magically proves global memory safety outside its
pre/post and frame.

## 4. Proposed modules

| Module | Contents |
| --- | --- |
| `Zigolean/Theory/Hoare/Triple.lean` | `Triple`, consequence, sequencing |
| `Zigolean/Theory/Hoare/BasicRules.lean` | branch, load, store, while |
| `Zigolean/Theory/Hoare/Frame.lean` | frame and heap-region interface |
| `Zigolean/Theory/Hoare/Separation.lean` | separating conjunction and slice/pointer instances |
| `Zigolean/Theory/Hoare/MemorySafe.lean` | no-fault specialization |
| `Zigolean/Theory/Hoare/Witness.lean` | small non-vacuity examples |
| `Zigolean/Writer/Hoare.lean` (later) | `pushRec` retrofit |
| `Zigolean/Theory/Source/PackNonzeroHoare.lean` (later) | `packNonzero` retrofit |

The first five modules are the framework. The last two are adoption evidence. This table is the original proposal; §10 records which modules were delivered, folded into another module, or not created.

## 5. Work plan

### H0 — Interface and soundness

- Define `Triple` and prove it is defeq to the intended `SourceTotalCorrect`
  instance.
- Prove consequence/pre-strengthening/post-weakening.
- Add a minimal non-vacuity witness.

**Acceptance:** kernel check; no new axioms; no semantics change.

### H1 — Sequential rules

- Sequence, branch, skip, assignment/declaration as needed.
- Prove each from the existing `Rules.lean` and `Steps`.

**Acceptance:** each rule has a small witness; no circular assumptions.

### H2 — Frame and heap regions

- Define the heap disjointness/union interface for `Heap`.
- Prove the frame rule for allocation-level framing.
- Extend to byte ranges and slices if the heap laws support it.

**Acceptance:** frame rule composes with at least one `Ptr`/`Slice` access.

### H3 — Separation instances

- Define separating conjunction.
- Prove disjointness for `Ptr` element ranges and `Slice` byte ranges.
- State the write footprint of a `Slice`/`Ptr` write.

**Acceptance:** a two-region witness proves only the written region changes.

### H4 — Memory-safety specialization

- Define `MemorySafe`/no-fault triple.
- Connect to `MemSafe`/`ENoMemFault`.
- State exactly which faults are excluded and which are outside the model.

**Acceptance:** a writer access is proved safe under its precondition.

### H5 — Adoption

- Prove `pushRec` using the Hoare layer; compare with the existing
  `pushRec_total_correct`.
- Prove `packNonzero` using the Hoare layer; compare with
  `packNonzero_correct`.
- Retire duplicated hand-written composition only where the new proof is
  equivalent and reviewed.

**Acceptance:** both retrofits kernel-check; existing public theorem names and
release claims remain unchanged unless a plan revision explicitly replaces
them.

### H6 — JSON use

- Apply the frame/memory-safety layer to one writer/JSON access path.
- Do not claim whole-JSON safety; keep the M3 opaque boundary.
- Record whether the Hoare layer reduces the proof or merely wraps it.

**Acceptance:** a measured comparison of proof size/duplication and a clear
statement of what remains hand-written.

## 6. Parallelisation

After H0:

- **H1** (sequential rules) and **H2** (frame/heap region) can run in parallel,
  with disjoint modules.
- **H3** depends on H2, but its `Ptr` and `Slice` instances can be split into
  two lanes after the separation interface is fixed.
- **H4** depends on H1 + H3.
- **H5** has two independent retrofits (`pushRec`, `packNonzero`) after H4.
- **H6** depends on H5 and the M3 inventory.

Likely wall clock: H0 0.5-1 day; H1-H3 2-4 days; H4 1 day; H5 1-2 days; H6 1-2
days, assuming the heap-composition interface is natural. The main risk is H2;
if `Heap` cannot support a clean union/disjointness law, stop and revise the
design before building separation syntax.

## 7. Risks

| Risk | Mitigation |
| --- | --- |
| Heap composition is not well-defined for the existing `Heap` | Prove the interface first; if it fails, keep the frame rule allocation-only and do not invent separation syntax |
| Separation logic proves the wrong heap model | Every rule is a theorem over `Steps`; no new trust |
| Total-correctness rules become unwieldy for loops | Reuse `loop_body_rule`; do not duplicate the variant calculus |
| Hoare layer duplicates rather than reduces proofs | H5 measures the retrofit; keep the old proof if the new one is not smaller/clearer |
| External library coupling | No Iris/CSem dependency in the first iteration |
| Overclaiming memory safety | `MemorySafe` is scoped by pre/post/frame; M3 opaque sites remain named |

## 8. Non-negotiable checks

- No `sorry`, no `axiom`, no `native_decide` in the new framework.
- `#print axioms` for every public rule, within
  `{propext, Classical.choice, Quot.sound}`.
- No change to `Zigolean/Semantics/*`, `Zigolean/Core/*`, or existing public
  theorem statements without a separate revision.
- The framework is sound only if every rule is proved from `Steps`; an
  unproved rule is a design failure, not a placeholder.
- H5 must compare against the existing proofs, not merely restate them.

## 9. Open decisions

1. Is the first separation layer allocation-level only, or byte-range from day
   one?
2. Should `Triple` carry a frame `R` explicitly, or should the frame rule add it?
3. Does `MemorySafe` live in `Theory/Hoare` or reuse `Semantics/Exec/MemSafe`
   directly?
4. Is a `Hoare`-specific `Config` wrapper desirable, or should rules continue to
   expose `l`, `h`, and frames explicitly?

Resolve 1-3 before H2 starts; resolve 4 before H1 stabilises.

## 10. Delivered subset and disposition

| Proposed | Disposition |
|---|---|
| `Zigolean/Theory/Hoare/Triple.lean` | Delivered as a continuation-indexed layer over the surface machine: `SSpec`/`STriple`, skip, sequence, block, pointer/dereference store, consequence, branch, loop, and spatial-frame adapters (13 theorems). It is not the proposed `Triple` over `Config`/`SourceTotalCorrect`; the writer target statement is unchanged and is proved through this layer. |
| `Zigolean/Theory/Hoare/BasicRules.lean` | Not created; its branch, store, and loop rules live in `Triple.lean`. |
| `Zigolean/Theory/Hoare/Frame.lean` | Not created; the frame adapters `frame_spec` and `frame_spec_heapFrame` live in `Triple.lean`. |
| `Zigolean/Theory/Hoare/Separation.lean` | Not created; no separating conjunction was introduced. `Spatial.lean` supplies `HeapFrame.mono` and the overlap witnesses, and `StoreFacts.lean` supplies the byte/read disjointness laws the clients use. |
| `Zigolean/Theory/Hoare/MemorySafe.lean` | Not created; H4 was not delivered. |
| `Zigolean/Theory/Hoare/Witness.lean` | Not created. `Zigolean/Semantics/Model/Witness.lean` is the pre-existing heap/slice model witness, not the proposed Hoare witness module. |
| `Zigolean/Writer/Hoare.lean` | Not created; the writer application lives in `Zigolean/Writer/PushRecProof.lean`. |
| `Zigolean/Theory/Source/PackNonzeroHoare.lean` | Not created; `packNonzero` was not retrofitted. |

| Stage | Disposition |
|---|---|
| H0 interface and soundness | Delivered as `SSpec`/`STriple` and `triple_of_spec` over the surface machine; the layer is not defeq to `SourceTotalCorrect` because it acts on `SStmt`/`SSteps`, not the core `Config`. |
| H1 sequential rules | Delivered: skip, sequence, block, branch, store contracts. |
| H2 frame and heap regions | Initially measured negative at `a66f156`; adopted in Phase 3 as general infrastructure and applied to `pushRec_correct`. The framework ledger is separate; no client break-even claim is made. |
| H3 separation instances | Partially delivered: `HeapFrame.mono`, the byte/read disjointness laws, and the overlap counterexample; no separating conjunction and no `Separation.lean`. |
| H4 memory-safety specialization | Not delivered. The existing `ENoMemFault`/`MemSafe` claims remain the release contract, and no client consumed a composed `MemorySafe` triple. |
| H5 adoption | `pushRec` delivered through the triple layer; `packNonzero` not retrofitted. |
| H6 JSON use | Not delivered; now the separate JSON example re-layering item, which also owns the `Zigolean.JsonSurface.DenoteExt.Machine` move. No whole-JSON safety claim is made. |

The delivered subset changes no public theorem statement and no release claim.
The generic modules are `Zigolean/Semantics/Model/StoreFacts.lean`,
`Zigolean/Theory/Hoare/Spatial.lean`, and `Zigolean/Theory/Hoare/Triple.lean`;
the writer-specific tape law stays in `Zigolean/Writer/PushRecDefs.lean`.
