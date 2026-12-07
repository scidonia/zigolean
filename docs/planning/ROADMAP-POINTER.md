# Zigolean roadmap — representation predicates and verified pointer lowering

A second delivery over the first one, built from the
[pointer-refinement handoff](zigolean-pointer-refinement-handoff.md). The first
delivery's theory, lowering, placement relation, and loop simulation are already on
`main`; this plan finishes the byte-slice vertical slice and adds an in-place linked-list
reversal with a proved consumer.

The plan is a dependency graph of independently deliverable items. Each item names an
observable outcome, the paths it owns, and the evidence that proves it. An edge exists
only where one item consumes a declaration, module, or decision another produces.

## Status: paused

The active North Star moved on 3 December 2026 to a Zig surface semantics with a
denotation (`docs/planning/zigolean-surface-semantics-pivot.md`). The items below remain
delivered evidence for the configurations they measured; no new certified-compilation
item is started.

## Delivery decisions

- Collector branch: `dag/pointer-refinement`, based on `main` at `15c3a95`.
- Accepted items land on the collector by local merge; no pull request is opened until
  one is asked for.
- CI is advisory: the local build and kernel check named by an item's evidence is the
  gate. Lean-LLVM stays pinned at `dcfcb07` and is imported, not vendored.
- Source representation, footprint interpretation, and the pointer contracts are
  `Assurance`; front-end plumbing, fixtures, and artifact checks are `Standard`.
- Native artifacts are consumed evidence, not kernel claims: the initialization boundary
  keeps stale physical bytes outside `Placement.Bytes` and carries logical initialization
  through the native correspondence.

## Interfaces

| Interface | Producer | Consumers |
| --- | --- | --- |
| `AllocId`, `Footprint`, source assertions, separation on logical footprints | P1 | P2, P6 |
| `interpret` from source claims to LeanLLVM `Claim`, separation preservation | P2 | P4, P6 |
| admitted `{u32, ?*Node}` record, typed field locations | P3 | P6, P7 |
| operand map and loop path theorem for `packNonzero`, `Satisfies` of emitted body | P4 | P5 |
| `ListRep`, `NodeFields`, unfold/fold rules with ghost node sequence | P6 | P7, P8 |
| reversal contract and its emitted-body `Satisfies` | P7 | P8, P9 |
| read-view consumer and order-sensitive regression fixtures | P8 | P9 |
| ABI/record evidence, artifact hashes, native reference comparison | P9 | — |

## Work items

| Item | Title | Depends on | Owned paths |
| --- | --- | --- | --- |
| P1 | Footprint model and source assertions | — | `Zigolean/Memory/Basic.lean`, `Zigolean/Memory/Assertion.lean` |
| P2 | Placement interpretation of claims | P1 | `Zigolean/Memory/Interpret.lean` |
| P3 | Front end record and nullable pointer | — | `Zigolean/Surface/`, `Zigolean/Elab/`, `docs/spec/` |
| P5 | Producer and hand-authored consumer composition | P15 | `Zigolean/Lowering/Pack/Compose.lean` |
| P12 | Per-constructor evaluation decomposition | P2 | `Zigolean/Lowering/Pack/Step.lean`, `Zigolean/Lowering/Pack/Eval.lean` |
| P15 | Per-state split of the packNonzero proof | P12 | `Zigolean/Lowering/Pack/Loop.lean`, `Zigolean/Lowering/Pack/Equality.lean` |
| P6 | `ListRep` and node field predicates | P2, P3 | `Zigolean/Representation/List.lean` |
| P7 | In-place reversal lowering and contract | P3, P6, P11 | `Zigolean/Representation/Reverse.lean`, `Zigolean/Lowering/Reverse/` |
| P8 | Reversal consumer and case fixtures | P7 | `Zigolean/Representation/Consumer.lean`, `tests/fixtures/list/` |
| P9 | Native artifact and ABI evidence | P7, P8 | `Zigolean/Artifact/Pointer/`, `docs/abi/`, `tools/checks/`, `tests/native/` |
| P10 | Nullable pointer assertion repair | P2, P6 | `Zigolean/Memory/Interpret.lean`, `Zigolean/Memory/Assertion.lean`, `tests/fixtures/pointer/` |
| P11 | Emitted next load | P10 | `Zigolean/Lowering/Load/` |

P4 (byte loop) is **blocked and superseded**: its definitional lowering equality was measured at 58.7 GiB with `maxSteps`, 9.9 GiB without but over simp's step cap, and 32 GiB oom for the compositional rewrite; it is replaced by P12 (per-constructor evaluation decomposition) and P13 (contract via the decomposition). No P4 bytes land.

P13 (contract via the first decomposition attempt) is **blocked**: its `pack_body` while-equation rewrites re-expanded record states and peaked 38.75 GiB against the 32 GiB cap. It is replaced by P15, the per-state split recorded in P13.plan.md Rev 2. No P13 bytes land.

## Parallelism

The module import graph, not the feature list, sets the parallel work:

- Wave 1 — P1 and P3. Footprint definitions and the front-end record in disjoint paths.
- Wave 2 — P2 on P1's definitions.
- Wave 3 — P4 and P6. The byte-loop path theorem and the list predicate share the
  interpretation, not a module; front-end support is then in place for both.
- Wave 4 — P10. The nullable-pointer repair, on the interpretation and the predicate.
- Wave 5 — P5 and P11. The byte-loop consumer and the emitted next load.
- Wave 6 — P7.
- Wave 7 — P8.
- Wave 8 — P9.

Items that share a module run one after the other: P4 then P5 both live under
`Lowering/Pack/`, and P6 then P7 then P8 both live under `Representation/`.

## Non-goals for this delivery

Shared borrows, fractional permissions, allocation lifetimes beyond caller-provided live
nodes, cycles or repeated nodes in the exclusive list view, dynamic arrays, and a richer
resource algebra than lowercase `star` over footprints. The hand-authored LLVM
`sumBytes` consumer stays as it is; the Zig consumer is the read-view traversal.

```json
{
  "version": 1,
  "collector": "dag/pointer-refinement",
  "base": "main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "items": [
    {
      "id": "P1",
      "title": "Footprint model and source assertions",
      "outcome": "Zigolean/Memory defines logical byte locations (AllocId, offset), footprints over them, and the supported source assertion constructors - byte ranges, scalar and pointer fields, separating conjunction, and pure facts - with decidable separation and the basic alignment and extent lemmas, independent of LLVM.",
      "dependsOn": [],
      "ownedPaths": ["Zigolean/Memory/Basic.lean", "Zigolean/Memory/Assertion.lean"],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "AllocId, offset and footprint types with membership and disjointness predicates",
        "constructors for byte range, scalar field, pointer field, star and pure fact",
        "separation is decidable on closed footprints and star is commutative on disjoint footprints",
        "kernel build of the modules with no sorry and the recorded axiom set"
      ],
      "commit": "memory: define logical footprints and source assertions"
    },
    {
      "id": "P2",
      "title": "Placement interpretation of claims",
      "outcome": "Zigolean/Memory/Interpret interprets source assertions at a placement as LeanLLVM Claims, proves that a valid placement maps separated valid footprints to disjoint extents agreeing with lower-case star, and preserves the interpretation of an unrelated claim under a framed store to a disjoint footprint.",
      "dependsOn": ["P1"],
      "ownedPaths": ["Zigolean/Memory/Interpret.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "interpret sends byte ranges, scalar and pointer fields, star and pure facts to Claims with the image footprint base id + offset",
        "Placed and ZigHolds imply the interpreted Claim holds on the target memory",
        "separated valid footprints imply interpret of star agrees with LeanLLVM.star of the interpretations on the same footprint",
        "a field update framed by a disjoint node preserves that node's interpretation",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "memory: interpret source assertions as placement-targeted claims"
    },
    {
      "id": "P3",
      "title": "Front end record and nullable pointer",
      "outcome": "The admitted surface and elaborator accept one fixed-layout record with a u32 payload and a nullable pointer to the same record type, pin field offsets, size, alignment and pointer encoding for the x86-64 SysV target, and reject nullable-pointer forms outside the admitted constructors.",
      "dependsOn": [],
      "ownedPaths": ["Zigolean/Surface/", "Zigolean/Elab/", "docs/spec/"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "grammar and elaboration rules for the record type, field access, null literal and pointer comparison",
        "layout table for the record: offsets, size, alignment and pointer encoding at 64-bit usize",
        "admitted and rejected fixtures parse and elaborate as specified",
        "pinned Zig release accepts the admitted fixtures",
        "kernel build and the front-end test target green"
      ],
      "commit": "surface: admit the nullable node record"
    },
        {
      "id": "P5",
      "title": "Producer and hand-authored consumer composition",
      "outcome": "The packNonzero producer composes with the hand-authored LLVM sumBytes consumer through the returned length and address; a reader requiring k+1 bytes is unprovable from the producer's guarantee alone, and the failing case is recorded.",
      "dependsOn": ["P15"],
      "ownedPaths": ["Zigolean/Lowering/Pack/Compose.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "consumer entry derived from the producer's actual exit state with the same address and returned length",
        "composition theorem for the valid k-byte read",
        "k+1-byte read obligation stated and shown to fail from the producer's contract alone",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "lowering: compose packNonzero with the hand-authored consumer"
    },
    {
      "id": "P6",
      "title": "ListRep and node field predicates",
      "outcome": "Zigolean/Representation defines NodeFields and ListRep with the node sequence as a ghost witness that fixes the footprint, proves the unfolding and folding rules for empty, singleton, repeated-payload and noncontiguous-node cases, and proves the interpretation of the two fields as byte claims at their placed offsets.",
      "dependsOn": ["P2", "P3"],
      "ownedPaths": ["Zigolean/Representation/List.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "NodeFields records initialized u32 payload and pointer field claims at pinned offsets",
        "ListRep unfold and fold for nil and cons with explicit node-identity witnesses",
        "separating conjunction excludes repeated nodes in the exclusive list view",
        "interpreted claims describe the same abstract list on the target memory",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "representation: define node fields and the list representation predicate"
    },
    {
      "id": "P7",
      "title": "In-place reversal lowering and contract",
      "outcome": "The reversal program is admitted, emitted and proved: given ListRep(head, xs, ns) it returns a head satisfying ListRep(result, xs.reverse, ns.reverse), preserves allocation identities and payloads and caller memory outside the next fields, justifies every pointer access, and terminates by todo.length; the emitted LLVM establishes the ordered abstract result, node reuse and access confinement.",
      "dependsOn": ["P3", "P6", "P11"],
      "ownedPaths": ["Zigolean/Representation/Reverse.lean", "Zigolean/Lowering/Reverse/"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Zig reversal source admitted by the front end and emitted to one LLVM body",
        "reversal contract with the reversed payload and node sequences and payload/identity preservation",
        "loop invariant: reversed prefix and remaining suffix disjoint, done.reverse ++ todo = xs, with the node-identity equation",
        "old next read before the new link is written; every access permitted and in bounds",
        "Satisfies noCalls emittedReverse reversalContract with the todo.length fuel bound",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "representation: verify and lower in-place list reversal"
    },
    {
      "id": "P8",
      "title": "Reversal consumer and case fixtures",
      "outcome": "A read-view traversal consumes the published reversal contract without reopening the reversal proof: a sum over the list is proved from ListRep alone, and an order-sensitive modular fold plus empty, singleton, repeated-payload and noncontiguous-node fixtures exercise the contract.",
      "dependsOn": ["P7"],
      "ownedPaths": ["Zigolean/Representation/Consumer.lean", "tests/fixtures/list/"],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "read-view predicate with its interpretation and unfold rules",
        "sum consumer proved from the reversal contract only",
        "order-sensitive modular fold regression with a defined recurrence",
        "empty, singleton, repeated-payload and noncontiguous-node fixtures",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "representation: verify a read-view consumer of reversal"
    },
    {
      "id": "P9",
      "title": "Native artifact and ABI evidence",
      "outcome": "The emitted reversal IR is built and linked natively with the recorded x86-64 SysV ABI, artifact hashes and backend assumptions; a reference run matches the kernel result on the same fixtures, and the manifest identifies the exact program, IR and native binary at each boundary.",
      "dependsOn": ["P7", "P8"],
      "ownedPaths": ["Zigolean/Artifact/Pointer/", "docs/abi/", "tools/checks/", "tests/native/"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "record layout and pointer encoding evidence for the selected ABI",
        "emitted IR hashes and the emitted body tied to the theorem",
        "native build and reference comparison on the fixture set",
        "artifact manifest naming program, IR and binary at each boundary",
        "recorded backend and native correspondence assumptions"
      ],
      "commit": "artifact: check the reversal ABI and native result"
    },
    {
      "id": "P10",
      "title": "Nullable pointer assertion repair",
      "outcome": "The pointer codec distinguishes a failed read or decode from an initialized null, the source and target field claims require an actual successful read returning the expected Option Loc, and the interpretation, footprint, framing and ListRep fold/unfold results are re-established; singleton regressions reject an uninitialized next and a rejected non-null encoding, and accept an initialized null and a two-node successor.",
      "dependsOn": ["P2", "P6"],
      "ownedPaths": ["Zigolean/Memory/Interpret.lean", "Zigolean/Memory/Assertion.lean", "Zigolean/Representation/List.lean", "tests/fixtures/pointer/"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "codec result type separates read/decode failure (none) from initialized null (some none) and a placed pointer (some (some loc))",
        "source and target field claims require the actual field read to return the expected successor",
        "interpretation, footprint locality, framing and ListRep fold/unfold re-proved after the repair",
        "singleton regression: fixed payload, reject uninitialized next, reject codec-rejected encoding, accept initialized null, accept two-node successor",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "memory: distinguish initialized null pointers from failed reads"
    },
    {
      "id": "P11",
      "title": "Emitted next load",
      "outcome": "For a typed fixture that loads a node's next field, execution of the exact emitted body or counted segment reaches its exit within a stated bound without modeled undefined behavior, reads only the admitted pointer field at the placed offset and width, preserves memory, and returns the target null value for an initialized null or the placed successor address for a valid non-null field.",
      "dependsOn": ["P10"],
      "ownedPaths": ["Zigolean/Lowering/Load/"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "typed fixture loading the next field admitted by the front end and emitted to one body or counted segment",
        "execution reaches the exit within the stated bound and is free of modeled undefined behavior",
        "read confined to the placed pointer field offset and width; memory preserved",
        "initialized null returns the target null value; valid non-null returns the placed successor address",
        "failing read/decode cases retained as regressions",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "lowering: prove the emitted next load"
    },
    {
      "id": "P12",
      "title": "Per-constructor evaluation decomposition",
      "outcome": "Every admitted core expression and statement gets a computable evaluation equation relating its execution to its emitted LLVM step, proved per constructor with explicit intermediate states and bounded elaboration; a composed loop-simulation lemma walks the emitted body one step at a time, with no definitional rfl over the whole lowering state.",
      "dependsOn": ["P2"],
      "ownedPaths": ["Zigolean/Lowering/Pack/Step.lean", "Zigolean/Lowering/Pack/Eval.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "an evaluation lemma per admitted expression and statement constructor, each with explicit intermediate state and emitted step",
        "loop-simulation lemma composed from those equations, with a stated fuel/budget",
        "each build records peak RSS and stays under 32 GiB; no maxHeartbeats 0",
        "no proof uses rfl/simp over the whole lowered StateT/Except term",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "lowering: decompose the evaluation of the admitted core"
    },
    {
      "id": "P15",
      "title": "Per-state split of the packNonzero proof",
      "outcome": "Equality.lean's pack_body is proved with each intermediate state a closed private definition, so every P12 equation instantiates at constant states and no record-update term is duplicated; the frozen packNonzero statements then compose into Satisfies noCalls emittedPack liftedPackContract, with every build peak RSS recorded under 32 GiB.",
      "dependsOn": ["P12"],
      "ownedPaths": ["Zigolean/Lowering/Pack/Loop.lean", "Zigolean/Lowering/Pack/Equality.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "statements byte-identical to the frozen P4 plan",
        "preheader, iteration and exit composed from P12's per-constructor equations",
        "Satisfies noCalls emittedPack liftedPackContract with defined completion, compacted prefix, initialization and frame preservation",
        "peak RSS recorded under 32 GiB for every build",
        "kernel check with #print axioms and no sorry"
      ],
      "commit": "lowering: prove the packNonzero contract by per-state composition"
    },
    {
      "id": "P14",
      "title": "Supersession record",
      "outcome": "The blocked P4 attempt is recorded as superseded: its measured shapes (58.7 GiB rfl failure, 9.9 GiB simp step cap, 32 GiB compositional oom) and the design reason are stated where the next reader meets the roadmap, and no blocked bytes land.",
      "dependsOn": [],
      "ownedPaths": ["docs/planning/pointer-refinement-supersession.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a dated note in docs/ recording the three measured shapes and the per-constructor decomposition decision"
      ],
      "commit": "docs: record why the definitional lowering equality was abandoned"
    }
  ]
}
```
