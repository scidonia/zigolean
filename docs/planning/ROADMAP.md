# Zigolian roadmap

A verified lowering from a small, real Zig surface to the LLVM AST of
[Lean-LLVM](https://github.com/scidonia/lean-llvm/tree/dcfcb07491d200cde9179b59e044a0f49a3db722)
(`dcfcb07`). The design is the repository's [theory handoff](zig-theory-handoff.md), extended by the
[refinement handoff](zigolean-lean-llvm-refinement-handoff.md); this file is the plan
of record for how it is built.

The plan is a dependency graph of independently deliverable work items, not a linear
sequence. Each item names an observable outcome, the paths it owns, and the evidence that
proves the outcome. Edges exist only where one item consumes a declaration, module, or
decision another produces; `.`-level adjacency is not an edge.

## Delivery decisions

- Collector branch: `dag/zigolean-subset`, based on `main`.
- Accepted items land on the collector by local merge. No pull request is opened until
  one is asked for.
- CI is advisory: the local build and kernel check named by an item's evidence is the
  gate.
- The first delivery is milestones A and B of the handoff (source theory and the first
  lowering theorem). C and D are in the graph behind them and are not started early.
- The project is greenfield, and its module layering and core abstractions are
  foundational: the source representation, heap model, and lowering relation are
  `Assurance`. Scaffolding, front-end plumbing, and artifact work are `Standard`.
- **North Star pivot (3 December 2026)**: the active goal is a Zig surface semantics
  with a denotation covering the fragment the JSON kernel uses, not certified
  compilation. Certified-compilation items are paused, not deleted. Phase L carries
  the pivot; see `docs/planning/zigolean-surface-semantics-pivot.md`.

## ReleaseFast release record

The ReleaseFast release record is
`Zigolean/ReleaseFast/Release/RELEASE.md`. It states the conditional
public-boundary theorem over the derived staged entry, with a disposition table
for all 50 pinned branches (29 discharged by a landed theorem, 6 discharged
under a named premise, 1 semantics-preserving reduction, 5 excluded, 9 assumed
with a recorded source) and the assumption register; it is conditional on
`StagedBodySafe`, `AdapterPre` and the adapter reference replay. It also states
the public JSON guarantee: the all-input theorem
`publicTarget_of_realization : NativeObjectRealization → publicTarget` in
`Zigolean/ReleaseFast/Public/RealizationWiring.lean`, with the per-input
composition `publicTargetAt_of_releasePremises` under the one-field
`ReleasePremises bs` bundle (`image`) and the success, refusal and
bounded-completeness corollaries `produced_native_sound`,
`produced_native_refuses` and `produced_native_complete`. The earlier
`ExecutionFacts` audit is historical: `noUniversalExecutionFacts`,
`noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`
refute its universal `clean` and `prefilter` facts.

The JSON proof North Star is termination, soundness and bounded completeness for the public entry.

The current guarantee is the all-input theorem `publicTarget_of_realization : NativeObjectRealization → publicTarget`, where `publicTarget := ∀ bs, publicTargetAt bs`. For every input `bs`, a successful native call returns a tape whose input is `bs` and whose ordered tokens and count are the reference `parseBytes` tape's, with extent `16 + 8 * count`; `produced_native_sound` also decodes it to a `ValidDocument bs v`. A refusal returns the reference parser's exact `ParseError` (`produced_native_refuses`), and an over-limit input is covered by the target: both entries refuse it as `.inputTooLong`. Bounded completeness is the corollary `produced_native_complete`: for `ValidDocument bs v` within the default input, depth and token limits (`bs.size ≤ Limits.default.maxInput`, `v.depth ≤ Limits.default.maxDepth`, `v.tokenCount ≤ Limits.default.maxTokens`), the entry succeeds and decodes to that same `v`; it requires `ReleasePremises bs`, which `NativeObjectRealization` supplies at every input, so its realization scope is that same all-input assumption, not an unconditional theorem.

The earlier `ExecutionFacts` audit is historical: `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation` refute its universal `clean` and `prefilter` facts. The bridge route is history as well: `publicTarget_of_bridge` is vacuous, and `noNativeEntryBridge` proves `NativeEntryBridge` is uninhabited.

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. `ReleasePremises` has one field, `image`: `image` is the writer/ABI object layout (`NativeObjectImage`); the scanning arm's reference-to-model direction is the theorem `producedPremises_polRefines`; the repaired walk's soundness is the proposition `WalkSound`, proved by `walkSound`, and `noncharBytes_pinnedWalk_aborted` records the raw U+FDD0 refusal. `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged as theorems at every produced staging, not bundle fields. The bundle is conditional per input: the repaired `pinnedWalk` refuses the raw U+FDD0 document (`noncharBytes_pinnedWalk_aborted`), and the old staged-walk counterexample is historical. The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`: `NativeObjectRealization` supplies the writer/ABI object image at every input, so `image` is the only remaining trust row and the result stays conditional on that assumption. The mathematical rows of the bundle are inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`).

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution. The repaired source walk's termination is the theorem `pinnedWalk_terminates`: at every staged payload of a permitted, resource-sufficient execution the repaired walk either takes the policy-abort exit (`PinnedWalkAborts`) or is the bounded model walk (`PinnedWalkBounded`), and `producedCall_returns` proves the produced source call returns at every input within the default input limit. That model/source termination is not compiled-entry termination: compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem, because `CompilerProgressTransfer` is a hypothesis with no Lean witness and `nativeTapeRun` is opaque. `PublicBoundary.notAborted` is over `stagedWalk`, the model walk, so it does not contradict the separate `pinnedWalk` policy-abort exit.

The trust rows are explicit: `NativeObjectRealization` is the environmental realization, the returned object equals the source image; `SourceWriteLink` is not proved inhabited; compiled-call progress is the assumed `CompilerProgressTransfer`; and `zigCompilerFidelity` carries the stock-compiler obligation. No compiled-entry termination theorem is stated. The benchmark and the executable differential are unaffected.

The benchmark and the executable differential are unaffected. The
`ExecutionFacts` hypotheses are historical, and the five source-to-native
obstacles are the safety register's `BoundaryItem` items. The 18-line
transitive axiom report is the census at
`Zigolean/ReleaseFast/Public/Repaired.lean:281-298`; no declaration depends on
an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The earlier
bridge route is kept as refuted history:
`Zigolean/ReleaseFast/Public/Entry.lean` proves `publicTarget_of_bridge` from a
nine-field `NativeEntryBridge`, and `noNativeEntryBridge` proves
`NativeEntryBridge` is uninhabited, so that route is vacuous. The record is not a compiled-object,
Zig-lowering, adapter-memory or benchmark-entry theorem. It pins the source
identity and build configuration, records the current differential identity and
the superseded R6 run, and reproduces the R7 measured hashes as observations,
without asserting equality with R1's recorded build hashes.

The record also carries the measured public entry. The V1 differential reports
45 rows agree, 0 divergences (observation stream `1200f77f…`), and records the
V1 executable `7c1ac599…` as provenance; its timing was not measured. The V2
measurement used a rebuilt release candidate, sha256 `69712c88…`, built from a
clean `87e66e1` checkout under the configuration recorded in
`Zigolean/ReleaseFast/Benchmark/expected-v2/metadata.txt` and
`Zigolean/ReleaseFast/Benchmark/expected-v2/differential/metadata.txt`; it
passed its 28-row equality gate and recorded medians of `1.003073` (`1003073`
ppm) end-to-end and `0.948489` (`948489` ppm) on the walk gate. Those are
measurements of named executables, not theorems.

The policy milestone is recorded as progress: the policy-arm noncharacter
refusal is modelled and exposed at the boundary
(`Policy.policyBodyFull_of_noncharacter`, `Policy.adapterOut_policyBodyFull`),
the per-entry clean-or-refuse split is derived from `StagedBodyClean` and the
named prefilter soundness, and the differential's three former
raw-noncharacter divergences are required agreements. The public source walk is
`pinnedWalk`, which uses the policy-aware body step; the old `walkFull` body-step
divergence is historical. The revision to tag is the commit carrying this record on
`dag/zigolean-subset`, based on `5f7352e`; the measured artifact's source
revision is `87e66e1`, and no byte-identity between the tag tree and that
revision is claimed.

## Build environment

The project is a Nix flake pinned to the Lean toolchain `Lean-LLVM@dcfcb07` uses
(Lean 4.35.0) and to a nixpkgs revision that carries the pinned Zig compiler. Lean
elaboration, Mathlib-dependent dependencies, and proof checking run on a remote Linux
build host from the flake's archived closure. The host never resolves a flake input or a
git dependency itself: the closure is archived from the checkout and copied, so a build
is reproducible without forge access. Local `nix develop -c lake build` must produce the
same result as the remote one; no item may require a check that only the remote host can
perform.

## Pinned inputs

| Input | Revision | Where recorded |
| --- | --- | --- |
| Lean toolchain | `leanprover/lean4:v4.35.0` | `lean-toolchain` |
| Lean-LLVM | `dcfcb07491d200cde9179b59e044a0f49a3db722` | `lakefile.toml`, `lake-manifest.json` |
| nixpkgs (Lean, Zig) | the flake lock revision | `flake.lock` |
| Zig compiler | the version the locked nixpkgs provides | `docs/spec/zig-surface.md`, build manifest |

## Refinement checkpoint and pin policy

Lean-LLVM stays an external dependency pinned by full commit SHA (`dcfcb07`), imported
directly rather than vendored. A lemma stated entirely in Lean-LLVM vocabulary belongs
upstream in Lean-LLVM; a lemma relating Zigolean allocation identities or initialized
bytes to an LLVM memory state belongs in `Zigolean/Refinement/`, next to the placement
relation, and the public theorem keeps the exact emitted `Function` in view so the
emitter and the proof name the same body.

Z15 is the early checkpoint of the refinement work: a typed-core write/read fixture with
two slice views of one allocation, lowered to one function, proved with a concrete fuel
bound and a `Satisfies` postcondition, and a deliberately failing variant. The demo
`packNonzero` and hand-authored `sumBytes` composition remain Z11–Z13.

Moving the pin is one dedicated change: update `lakefile.toml`, the `leanllvm` flake
input and `leanllvmRev` in `flake.nix`, `tools/gen-lake-manifest.sh`, `flake.lock`, and
the regenerated `lake-manifest.json` together, then rerun `tools/checks/z1-devshell.sh`
and the affected refinement checks. The build never runs `lake update`. Offline builders
receive the new source through the existing flake archive.

## Interfaces

Each edge below is a declaration surface the dependent item consumes.

| Producer | Interface the dependent consumes |
| --- | --- |
| Z1 | `lake build` entry point, module roots, `AGENTS.md` allowed axiom set, Zig executable path from the dev shell |
| Z2 | `Zigolean.Core` types, values, slice descriptors, allocation ids, spans, core syntax |
| Z3 | `Zigolean.Surface` parser and span-carrying surface AST |
| Z4 | `elaborate : Surface → Except ElabError Core` |
| Z5 | `Heap`, `Slice`, access and fault predicates, `Step` preconditions |
| Z6 | `Step` relation, `Interp` fuel interpreter, agreement theorem |
| Z8 | `SourceTotalCorrect` and the rule lemmas for the demo kernel |
| Z9 | `lower : Core → Except LowerError LLVM.Function` and its printer path |
| Z15 | the write/read bridge: placement equality for two views of one allocation and a fuel-bounded `Satisfies` theorem over the emitted `Function` |
| Z10 | `Placement`, the related-state relation, primitive simulation lemmas |
| Z11 | `BudgetSound` and the loop simulation |
| Z12 | `liftContract` and the property-transport theorem |
| Z13 | the exit-to-entry composition rule |

## Work items

| Item | Title | Depends on | Owned paths |
| --- | --- | --- | --- |
| Z0 | Surface specification | Z1 | `docs/spec/` |
| Z1 | Nix build and remote compilation | — | `flake.nix`, `flake.lock`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `AGENTS.md`, `.gitignore`, `Zigolean.lean`, `tools/`, `README.md` |
| Z2 | Typed core representation | Z1 | `Zigolean/Core/` |
| Z3 | Surface parser | Z1 | `Zigolean/Surface/` |
| Z4 | Elaborator | Z2, Z3 | `Zigolean/Elab/` |
| Z5 | Heap and slice model | Z2 | `Zigolean/Semantics/Model/` |
| Z6 | Execution semantics and interpreter | Z2, Z5 | `Zigolean/Semantics/Exec/` |
| Z7 | Zig fixtures and reference comparison | Z1, Z4, Z6 | `tests/`, `examples/zig/` |
| Z8 | Source total-correctness contract | Z4, Z6 | `Zigolean/Theory/Source/` |
| Z9 | LLVM lowering | Z1, Z2 | `Zigolean/Lowering/Emit/` |
| Z15 | Write/read refinement checkpoint | Z5, Z9 | `Zigolean/Refinement/` |
| Z10 | Placement and primitive simulation | Z15 | `Zigolean/Lowering/Rel/` |
| Z11 | Loop simulation and budget | Z8, Z10 | `Zigolean/Lowering/Sim/` |
| Z12 | Lifted contract and property transport | Z11 | `Zigolean/Lowering/Lift/` |
| Z13 | Region composition | Z8, Z12 | `Zigolean/Lowering/Compose/`, `examples/llvm/` |
| Z14 | Native artifact and maintenance check | Z7, Z13 | `Zigolean/Artifact/`, `bench/`, `tests/native/` |
| Z16 | Surface and elaborator reconciliation | Z0, Z3, Z4 | `docs/spec/`, `Zigolean/Surface/`, `Zigolean/Elab/` |

## Parallelism

The module import graph, not the feature list, sets the parallel work:

- Wave 1 — Z1. The build entry point, toolchain pin, and remote build.
- Wave 2 — Z0, Z2, and Z3. The written surface, core representation, and parser in disjoint paths.
- Wave 3 — Z4, Z5, Z9. Elaboration, heap model, and lowering emission in disjoint modules.
- Wave 4 — Z6 and Z15. Execution semantics and the write/read refinement checkpoint,
  disjoint module trees.
- Wave 5 — Z7, Z8, and Z10. Reference comparison, the source contract, and the
  generalized placement relation.
- Wave 6 — Z11, then Z12, Z13, Z14 in dependency order.

Two items that share a module are run one after the other even when no logical edge
separates them. Z2 and Z3, Z4 and Z5 and Z9, Z6 and Z10, and Z7 and Z8 each touch
disjoint directories, so they run together.

## Non-goals for the first grammar

General `comptime`, arbitrary builtins and imports, raw pointer casts, allocation and
deallocation, error unions, floating point, SIMD, volatile access, and concurrency stay
out of the admitted surface until a kernel supplies a need and a fixture. Scalar returns
only; first-order calls are added with a static call graph when an admitted program needs
them.

```json
{
  "version": 1,
  "collector": "dag/zigolean-subset",
  "base": "main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "items": [
    {
      "id": "Z0",
      "title": "Surface specification",
      "outcome": "docs/spec states the admitted Zig surface grammar, the elaboration and coercion rules, the rejection list, and the pinned Zig release and x86-64 target, matching the theory handoff.",
      "dependsOn": [
        "Z1"
      ],
      "ownedPaths": [
        "docs/spec/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "every admitted expression and statement form enumerated with its grammar",
        "coercion table listing exactly the admitted coercions and their preconditions",
        "unsupported forms and rejection list, including ill-typed writes",
        "pinned Zig release, target triple, and 64-bit usize recorded"
      ],
      "commit": "docs: specify the admitted Zig surface and elaboration rules"
    },
    {
      "id": "Z1",
      "title": "Nix build and remote compilation",
      "outcome": "nix develop -c lake build builds the empty Zigolean library from the pinned flake, and the same build runs on a fresh remote NixOS host from the archived flake closure with no forge access and no local store paths.",
      "dependsOn": [],
      "ownedPaths": [
        "flake.nix",
        "flake.lock",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "AGENTS.md",
        ".gitignore",
        "Zigolean.lean",
        "tools/",
        "README.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "clean local nix develop -c lake build on the pinned toolchain",
        "remote build on a fresh host with only the archived closure copied",
        "Lean-LLVM at dcfcb07 resolved by the build without worker-side forge access",
        "pinned Zig compiler version printed from the dev shell",
        "AGENTS.md records allowed axioms, build commands, and test decisions"
      ],
      "commit": "build: pin the Lean toolchain, LeanLLVM baseline, and Zig release"
    },
    {
      "id": "Z2",
      "title": "Typed core representation",
      "outcome": "Zigolean/Core defines the admitted types, values, slice descriptors, allocation identities, spans, and typed core syntax, independent of LLVM and of the surface parser.",
      "dependsOn": [
        "Z1"
      ],
      "ownedPaths": [
        "Zigolean/Core/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "constructors for every admitted core expression and statement",
        "decidable well-formedness predicates for types and slice descriptors",
        "module import set limited to the pinned standard library",
        "kernel build of the module"
      ],
      "commit": "core: define types, values, slices, and typed core syntax"
    },
    {
      "id": "Z3",
      "title": "Surface parser",
      "outcome": "Zigolean/Surface parses claimed Zig source into a span-carrying surface AST, and rejects syntax outside the admitted grammar with the offending span.",
      "dependsOn": [
        "Z1"
      ],
      "ownedPaths": [
        "Zigolean/Surface/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "parses the demo kernel and one fixture per admitted form",
        "rejects unsupported syntax with its source span",
        "structural parse tests for every admitted expression and statement",
        "kernel build of the module"
      ],
      "commit": "frontend: parse the admitted Zig surface with spans"
    },
    {
      "id": "Z4",
      "title": "Elaborator",
      "outcome": "Zigolean/Elab resolves names to locals, records mutability, applies the admitted coercions, produces core, and reports ill-typed or unsupported programs at their spans.",
      "dependsOn": [
        "Z2",
        "Z3"
      ],
      "ownedPaths": [
        "Zigolean/Elab/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "elaborates the demo kernel to the typed core",
        "one test per admitted coercion and per rejected coercion",
        "rejection tests for ill-typed writes and unsupported forms, with spans",
        "kernel build of the module"
      ],
      "commit": "frontend: elaborate the surface into the typed core"
    },
    {
      "id": "Z5",
      "title": "Heap and slice model",
      "outcome": "Zigolean/Semantics/Model defines allocations, heaps with initialisation, slice descriptors, aliasing and overlap, permissions, logical bounds, and the fault predicates used by execution.",
      "dependsOn": [
        "Z2"
      ],
      "ownedPaths": [
        "Zigolean/Semantics/Model/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "allocation, extent, byte map, and initialisation definitions",
        "slice identity, offset, length, and access-mode definitions",
        "aliasing, overlap, logical bounds, and empty-slice rules stated",
        "read, write, subslicing, and fault predicates",
        "kernel build of the module"
      ],
      "commit": "semantics: define the heap, slice, and access model"
    },
    {
      "id": "Z6",
      "title": "Execution semantics and interpreter",
      "outcome": "Zigolean/Semantics/Exec defines the deterministic step relation, normal returns and semantic faults, an interpreter with fuel, and proves the interpreter agrees with the relation at sufficient fuel.",
      "dependsOn": [
        "Z2",
        "Z5"
      ],
      "ownedPaths": [
        "Zigolean/Semantics/Exec/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "step relation covering every admitted core form",
        "fuel interpreter with exhaustion as a distinct result",
        "agreement theorem between interpreter and relation at sufficient fuel",
        "kernel check, #print axioms, and a non-triviality witness"
      ],
      "commit": "semantics: add the step relation, fuel interpreter, and agreement theorem"
    },
    {
      "id": "Z7",
      "title": "Zig fixtures and reference comparison",
      "outcome": "tests/fixtures holds the admitted programs, examples/zig holds the stock-Zig kernels, and a harness runs the Lean interpreter and the pinned Zig executable on the same empty, all-zero, all-nonzero, and mixed byte inputs.",
      "dependsOn": [
        "Z1",
        "Z4",
        "Z6"
      ],
      "ownedPaths": [
        "tests/",
        "examples/zig/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "four input classes per fixture, with both results recorded",
        "stock Zig run at the pinned release and target",
        "rejection fixtures for unsupported syntax and ill-typed writes",
        "harness command and output recorded"
      ],
      "commit": "tests: compare the interpreter with the pinned Zig compiler"
    },
    {
      "id": "Z8",
      "title": "Source total-correctness contract",
      "outcome": "Zigolean/Theory/Source defines SourceTotalCorrect, the rules for sequencing, branches, loads, stores, and the counted loop, and proves the packNonzero contract with its invariant, variant, exact output prefix, and frame.",
      "dependsOn": [
        "Z4",
        "Z6"
      ],
      "ownedPaths": [
        "Zigolean/Theory/Source/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "SourceTotalCorrect with termination, postcondition, and retained frame",
        "one rule each for sequence, branch, load, store, and loop",
        "packNonzero proof with k <= i <= src.len, the compaction invariant, and variant src.len - i",
        "kernel check, #print axioms, and a non-triviality witness"
      ],
      "commit": "theory: prove total correctness for the packNonzero kernel"
    },
    {
      "id": "Z9",
      "title": "LLVM lowering",
      "outcome": "Zigolean/Lowering/Emit lowers every admitted core form to the pinned Lean-LLVM AST and prints .ll, emitting only the instruction fragment the theorem covers.",
      "dependsOn": [
        "Z1",
        "Z2"
      ],
      "ownedPaths": [
        "Zigolean/Lowering/Emit/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "lowering for scalars, slices, indexing, subslicing, arithmetic, branches, loops, and return",
        "LLVM verifier accepts the printed module",
        "printing and re-parsing the emitted fragment agree",
        "no inbounds, overflow flags, or aliasing attributes emitted",
        "kernel build of the module"
      ],
      "commit": "lowering: emit the admitted core forms as LeanLLVM AST"
    },
    {
      "id": "Z10",
      "title": "Placement and primitive simulation",
      "outcome": "Zigolean/Lowering/Rel defines placement and the related-state relation and proves simulation for scalar arguments, byte loads and stores, and branch joins, with justified accesses and adequate target fuel.",
      "dependsOn": [
        "Z15"
      ],
      "ownedPaths": [
        "Zigolean/Lowering/Rel/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "placement maps live allocations to target extents preserving intended aliasing and separation",
        "related-state relation for scalar locals, slice descriptors, and initialised bytes",
        "simulation lemmas for loads, stores, and branch joins",
        "fuel adequacy for each simulated segment",
        "kernel check, #print axioms, and non-triviality witnesses"
      ],
      "commit": "lowering: relate source and target states and simulate primitive steps"
    },
    {
      "id": "Z15",
      "title": "Write/read refinement checkpoint",
      "outcome": "Zigolean/Refinement lowers a typed-core fixture in which two slice views share one allocation and a retained byte, with the shared byte logically uninitialized, and proves placement maps both views to one address, the write through the writable view initializes the byte, the read through the read-only view returns it, caller storage outside the write is preserved, and the emitted Function returns within a concrete fuel bound with a Satisfies postcondition about the actual return and memory excluding .ub.",
      "dependsOn": [
        "Z5",
        "Z9"
      ],
      "ownedPaths": [
        "Zigolean/Refinement/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "typed-core fixture with two slice views of one allocation and offset, plus a separate retained byte",
        "placement proves both views map to the same address and the read-only view observes writes through the alias",
        "the write initializes the byte; the read returns the written value; the retained byte and other storage are preserved",
        "concrete fuel bound and a defined return from every admitted entry state",
        "Satisfies postcondition about the actual return and memory, excluding .ub",
        "failing case: removing the initializing write, or granting the reader only the first byte, fails the proof",
        "kernel check, #print axioms, and a non-triviality witness"
      ],
      "commit": "refinement: prove the write/read memory bridge over the pinned backend"
    },
    {
      "id": "Z11",
      "title": "Loop simulation and budget",
      "outcome": "Zigolean/Lowering/Sim proves the demo loop simulation, the progress bound for the actual emitted execution, and budget soundness derived from the source variant.",
      "dependsOn": [
        "Z8",
        "Z10"
      ],
      "ownedPaths": [
        "Zigolean/Lowering/Sim/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "loop simulation with carried locals resolved to SSA values and phi nodes",
        "progress bound for the emitted execution, not only behaviour inclusion",
        "BudgetSound under the source precondition and placement",
        "kernel check, #print axioms, and a non-triviality witness"
      ],
      "commit": "lowering: simulate the demo loop and bound the emitted execution"
    },
    {
      "id": "Z12",
      "title": "Lifted contract and property transport",
      "outcome": "Zigolean/Lowering/Lift defines liftContract over LeanLLVM's Satisfies and proves the main theorem carrying a source contract to the generated function's LLVM contract.",
      "dependsOn": [
        "Z11"
      ],
      "ownedPaths": [
        "Zigolean/Lowering/Lift/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "liftContract precondition and postcondition relating arguments, memory, and allocator base",
        "main theorem from SourceTotalCorrect and BudgetSound to Satisfies",
        "noCalls instance for exactly the generated body",
        "kernel check, #print axioms, and a non-triviality witness"
      ],
      "commit": "lowering: lift source contracts onto generated LLVM functions"
    },
    {
      "id": "Z13",
      "title": "Region composition",
      "outcome": "Zigolean/Lowering/Compose proves exit-to-entry contract implication under a common placement, applies it to compose packNonzero with a hand-authored sumBytes region, and rejects the variant requiring k+1 readable bytes.",
      "dependsOn": [
        "Z8",
        "Z12"
      ],
      "ownedPaths": [
        "Zigolean/Lowering/Compose/",
        "examples/llvm/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "composition rule retaining execution, framing, and access guarantees",
        "hand-authored sumBytes region proved against the same interface",
        "sum modulo 2^64 and the consumer read footprint",
        "k+1 variant fails at the interface",
        "all-zero workspace-reuse case checked",
        "kernel check, #print axioms, and non-triviality witnesses"
      ],
      "commit": "lowering: compose generated and hand-authored regions"
    },
    {
      "id": "Z14",
      "title": "Native artifact and maintenance check",
      "outcome": "bench builds the emitted IR directly, compares the linked Lean entry with the reference on identical inputs, rebuilds the caller proof with an unrolled sum region, and records Lean checking time separately from manual proof work.",
      "dependsOn": [
        "Z7",
        "Z13"
      ],
      "ownedPaths": [
        "Zigolean/Artifact/",
        "bench/",
        "tests/native/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "object compiled from the emitted IR with llc",
        "artifact manifest records target, compiler flags, and hashes binding the checked IR to the linked object",
        "linked entry matches the reference on identical inputs",
        "unrolled sum region rebuilds against the same contract",
        "Lean checking time and manual proof effort recorded separately",
        "native baseline benchmark with the same ABI and observable outputs"
      ],
      "commit": "artifact: compile the emitted IR and measure the linked entry"
    },
    {
      "id": "Z16",
      "title": "Surface and elaborator reconciliation",
      "outcome": "The published specification, the parser, and the elaborator agree on every admitted form, with one recorded decision per divergence: @intCast, chained postfix, and reserved binding names. The specification's verification section cites the executing consumers that enforce each row.",
      "dependsOn": [
        "Z0",
        "Z3",
        "Z4"
      ],
      "ownedPaths": [
        "docs/spec/",
        "Zigolean/Surface/",
        "Zigolean/Elab/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "one recorded decision for @intCast, chained postfix, and reserved binding names",
        "spec rows and rejection rules match the parser and elaborator behaviour on the decided forms",
        "fixtures exercise each decided form",
        "build and the existing checks pass",
        "the spec's limits section names which rows are enforced by an executing consumer"
      ],
      "commit": "frontend: reconcile the specification with parser and elaborator"
    },
    {
      "id": "L1",
      "title": "JSON surface fragment specification",
      "outcome": "The Zig constructs the JSON kernel uses are extracted mechanically from kernel/json/zig/, listed with counts and anchors, and the denotation scope is fixed from that list rather than from the whole admitted grammar.",
      "dependsOn": [],
      "ownedPaths": [
        "json-surface/spec/",
        "json-surface/scan.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "json-surface/scan.sh run against kernel/json/zig/ records the file set and one count/first-anchor row per construct",
        "json-surface/spec/zig-surface-json.md lists the included constructs, the ones absent from the kernel and therefore out of scope, and the denotation rule for each included form",
        "the scan command and its output are reproducible from the pinned tree"
      ],
      "commit": "spec: extract the JSON kernel's Zig surface fragment"
    },
    {
      "id": "L2",
      "title": "Surface AST and parser for the JSON fragment",
      "outcome": "A span-carrying surface syntax for exactly the extracted fragment (the 31 nonzero forms in json-surface/spec/zig-surface-json.md) parses the JSON kernel's Zig constructs: integer and vector literals, casts, @sizeOf/@offsetOf, extern struct layouts and extern fn declarations with callconv, structs, slices and pointers, if/else, while, return, and calls. The 16 zero forms, including enum, for and try, are rejected with a span and stable codes.",
      "dependsOn": [
        "L1"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/Syntax/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "parser admits every construct L1 lists and rejects forms outside the fragment with a span",
        "parser admits exactly the 31 nonzero forms and rejects each of the 16 zero forms with a span and a stable code",
        "build and the pinned checks pass"
      ],
      "commit": "surface: parse the JSON kernel's Zig fragment"
    },
    {
      "id": "L3",
      "title": "Surface denotation and core soundness",
      "outcome": "The surface subset's denotation is defined and its simulation theorem proved against the core Step relation. The subset is scalar and slice forms; many-item pointers, single-item pointers and executable calls are rejected with recorded errors, and that limit is stated in the module docs and here. It is a theorem, not an axiom.",
      "dependsOn": [
        "L2",
        "Z4",
        "Z6"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/Denote/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "#print axioms for the soundness theorem shows only propext, Classical.choice, Quot.sound",
        "the denotation matches the resolved core by construction and a covering fixture exercises each included construct",
        "build and the pinned checks pass",
        "the module docs and this roadmap state that pointers and executable calls are outside the denotation"
      ],
      "commit": "surface: denote the JSON fragment and prove it sound against the core"
    },
    {
      "id": "L4",
      "title": "Fragment coverage check over the JSON kernel",
      "outcome": "A check reports which constructs in kernel/json/zig/ are covered by the surface model, fails on a construct the model does not admit, and names the uncovered construct with its anchor.",
      "dependsOn": [
        "L1",
        "L2"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/Coverage/",
        "json-surface/checks/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "coverage check against a pinned copy of the kernel names every construct and exits nonzero for an unmodelled one",
        "tests/surface fixtures exercise a covered and an uncovered case",
        "build and the pinned checks pass"
      ],
      "commit": "surface: check model coverage against the JSON kernel"
    },
    {
      "id": "L5",
      "title": "Pointer and call denotation",
      "outcome": "The denotation models many-item pointers, single-item pointers and executable calls for the admitted element types, with the simulation theorem extended over the new forms. Pointer and slice returns, recursion, forward/extern calls and pointer casts remain rejected with recorded errors; the roadmap does not claim the kernel's full signatures.",
      "dependsOn": [
        "L3"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/DenoteExt/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "each pointer form and executable call has an SStep/core Step simulation case",
        "a kernel-shaped fixture with [*]const u8 parameters and an internal call denotes and simulates",
        "build and pinned checks pass",
        "the L3/L5 limits text states pointer parameters, local-id store bases and scalar returns; pointer returns are rejected",
        "the new DenoteExt limits note states pointer parameters, local-id store bases, scalar returns, entry-only EFunc.wf, and externs recorded but not type-resolved"
      ],
      "commit": "surface: denote pointers and executable calls"
    },
    {
      "id": "L6",
      "title": "Kernel-signature and extern-call denotation",
      "outcome": "PAUSED by the stock-Zig pivot: the denotation admits the JSON kernel's signature forms L5 excludes, but this is not on the active path until pushRec or its callers require them.",
      "dependsOn": [
        "L5"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/DenoteKernel/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a kernel-shaped fixture with c_int returns, a *Ctx parameter and an extern call denotes and simulates",
        "extern calls are boundary calls with typed results, not executed and not silently dropped",
        "comptime parameters are elided with a recorded rule",
        "build and the pinned checks pass on a remote host",
        "landed at 47db373 (25283b1) after the D12 fixes, with delta pass 1, pass 2 correction and planner sign-off; whole build 222 jobs EXIT=0"
      ],
      "commit": "surface: denote the kernel signatures and extern calls"
    },
    {
      "id": "L7",
      "title": "Signed c_int range",
      "outcome": "The denotation models negative signed c_int values and signed comparisons over the full 32-bit range, extending the simulation and the value domain without changing the admitted positive-range behaviour.",
      "dependsOn": [
        "L6"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/DenoteSigned/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "negative c_int literals and signed comparisons denote and simulate",
        "the L6 limits note is updated to remove the non-negative narrowing",
        "build and pinned checks pass on a remote host",
        "landed at e3982ff (0d0b35f): signed literals/comparisons over -2^31..2^31-1, @as/@intCast recovery, table erasure, positive-range replay; full build 229 jobs EXIT=0"
      ],
      "commit": "surface: denote the signed c_int range"
    },
    {
      "id": "S1",
      "title": "Pin the verified source and harness",
      "outcome": "The exact Zig source, callers, linked helpers, compiler version, target, build mode and flags are pinned for the pushRec milestone, and a harness that includes the same pushRec body from the pinned file is recorded.",
      "dependsOn": [],
      "ownedPaths": [
        "source-verification/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "source, harness and build configuration hashes recorded at Lean-LLVM 89250da",
        "harness includes the pinned pushRec body, not a copy",
        "the differential suite can be rebuilt from the record"
      ],
      "commit": "source: pin the writer milestone"
    },
    {
      "id": "S2",
      "title": "Fragment support for the writer",
      "outcome": "The admitted surface fragment covers the forms pushRec and its callers use: the void call and its return, indexed word store, mutable count dereference, and the specific casts, shifts and bitwise operations, with the simulation extended.",
      "dependsOn": [
        "L5"
      ],
      "ownedPaths": [
        "Zigolean/JsonSurface/Writer/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "each required form has a simulation case and a rejection for what stays outside",
        "a writer-shaped fixture denotes and simulates",
        "build and pinned checks pass on a remote host"
      ],
      "commit": "surface: support the writer fragment"
    },
    {
      "id": "S3",
      "title": "pushRec contract and proof",
      "outcome": "A generic Lean contract states the pre- and postcondition from the handoff for the actual pushRec source, and total correctness (termination, normal return, specified effects) is proved for every state satisfying the precondition.",
      "dependsOn": [
        "S1",
        "S2"
      ],
      "ownedPaths": [
        "Zigolean/Writer/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the theorem names the function obtained from the pinned source",
        "the postcondition covers count increment, tape prefix, packed word and untouched regions",
        "axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "writer: prove the pushRec contract"
    },
    {
      "id": "S4",
      "title": "Caller proofs and differential suite",
      "outcome": "The two caller obligations are proved using the writer contract without unfolding it, and a differential suite compares Zigolean with pinned stock Zig on defined inputs, including canaries and a deliberate mismatch control.",
      "dependsOn": [
        "S3"
      ],
      "ownedPaths": [
        "Zigolean/Writer/Callers/",
        "differential/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "valueAtToken and objectLoop establish room and bounds and consume the writer postcondition",
        "differential run compares outcome, count cell, tape words and untouched regions with recorded hashes",
        "a changed expected word or frame byte is caught"
      ],
      "commit": "writer: prove the callers and run the differential suite"
    },
    {
      "id": "T1",
      "title": "Parser phase inventory and contracts",
      "outcome": "The parser phases above pushRec and their linked externs are inventoried from the pinned source, with a stated contract for each phase (input span, tape/count state, accept/reject result, error representation) and the exact functions the later proofs name.",
      "dependsOn": [
        "S3"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Core/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "each parser phase names its pinned function and source span",
        "contracts state acceptance and rejection result plus tape/count preservation",
        "the inventory covers the external entry and the phases it calls"
      ],
      "commit": "parser: inventory the phases and state their contracts"
    },
    {
      "id": "T2",
      "title": "Parser acceptance, rejection, termination and memory safety",
      "outcome": "The fifteen parser-phase contract realizations are proved and green: each phase contract from T1 is realized, with one #print axioms line per contracted theorem and no sorry. Agreement, termination/memory safety and extern/writer consumption are separate items T6, T7 and T8.",
      "dependsOn": [
        "T1"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Agreement/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "15/15 contract theorems with axiom lines within propext, Classical.choice, Quot.sound",
        "remote build green on the final snapshot",
        "no sorry/axiom/native_decide"
      ],
      "commit": "parser: prove agreement, termination and memory safety"
    },
    {
      "id": "T3",
      "title": "Linked extern contracts",
      "outcome": "Every linked extern the covered entry relies on has a recorded contract (pre/post, fault behaviour, aliasing), with a differential or native test where executable, and the parser proof consumes those contracts without proving the extern bodies.",
      "dependsOn": [
        "S1",
        "S3"
      ],
      "ownedPaths": [
        "Zigolean/Externs/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "one contract per linked extern the entry calls",
        "each contract names the ABI and aliasing assumptions",
        "executable externs have a native or differential check"
      ],
      "commit": "externs: record and check the linked contracts"
    },
    {
      "id": "T4",
      "title": "Shipping-build performance re-run",
      "outcome": "The performance comparison is re-run on the chosen shipping build of the pinned source, recorded with compiler, target, mode and flags, and compared against the C walk on the same documents.",
      "dependsOn": [
        "T2",
        "T3"
      ],
      "ownedPaths": [
        "perf/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "shipping build identified by source and configuration hashes",
        "per-document ratios vs C with medians and worst rows",
        "rerun stays within 10% of C or the exception is recorded"
      ],
      "commit": "perf: re-run the comparison on the shipping build"
    },
    {
      "id": "T5",
      "title": "Full-domain parse agreement",
      "outcome": "For every input satisfying the parser entry precondition (T14 walkFull, T12 Stage1 Spec, bounds/config, <256 byte bound; no global ASCII), the pinned parser and parseBytes agree on acceptance, on the tape/count/error/refusal/frame on acceptance, and on the rejection class (invalid vs limit), given the explicit body-oracle hypothesis on string bodies; T16 landed the raw-byte bridge; the model-level BodyOracle still excludes raw surrogate/noncharacter bodies where the model accepts and the reference refuses, recorded as named divergences. Exact rejection reason and position are proved on the TokenAligned domain in Diagnostics/Exact; outside it the named divergences remain non-claims. Reason+position are diagnostic per the pin; the contract outcome is the error class.",
      "dependsOn": [
        "T6",
        "T14",
        "T17"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/ReferenceFull/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "accepts_iff and accept_tape over the full covered domain",
        "reject_class over the full domain",
        "the body-oracle hypothesis is explicit; exact diagnostics are proved on TokenAligned by H2",
        "non-ASCII string bodies are outside this item until T16"
      ],
      "commit": "parser: prove full-domain agreement with the reference"
    },
    {
      "id": "T6",
      "title": "Literal-only parse agreement",
      "outcome": "For the literal-only covered class, the pinned parser entry accepts iff the Lean reference parseBytes accepts, returns the same public error shape on rejection, and preserves the tape representation on acceptance.",
      "dependsOn": [
        "T2"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Reference/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "acceptance/rejection agreement over the literal-only class",
        "error shape and tape preservation",
        "axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: prove the literal-only agreement"
    },
    {
      "id": "T7",
      "title": "Termination and memory safety",
      "outcome": "The covered parser entry terminates within the stated bound and accesses memory safely over its root precondition, with faults only where the model specifies.",
      "dependsOn": [
        "T2"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Safety/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "termination theorem with an explicit bound",
        "memory-safety theorem over the root precondition",
        "axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: prove termination and memory safety"
    },
    {
      "id": "T8",
      "title": "Extern and writer consumption",
      "outcome": "The parser proof consumes the T3 extern contracts and the S3 writer contract without unfolding their bodies, with explicit post-consistency and tape-projection lemmas.",
      "dependsOn": [
        "T2",
        "T3",
        "S3"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Consume/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "extern post-consistency and writer tape-projection lemmas",
        "no unfolding of pushRec or extern bodies",
        "axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: consume the extern and writer contracts"
    },
    {
      "id": "T9",
      "title": "Initialization and provenance in the parser model",
      "outcome": "The parser model represents byte initialization and pointer provenance, so memory safety can state and prove the absence of uninitialized reads and provenance violations, not only fault-freedom for the modelled primitives.",
      "dependsOn": [
        "T7"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Provenance/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "initialization and provenance state added to the model without changing admitted behaviour",
        "memory-safety theorem covers uninitialized reads and provenance",
        "T7's limits caveat remains and is accurate: T9 does not model initialization inside PhaseState/M, so the text is not removed (recorded as unresolved)"
      ],
      "commit": "parser: model initialization and provenance"
    },
    {
      "id": "T10",
      "title": "Source/memory model for extern call identity",
      "outcome": "A model of the pinned C memory and runtime argument values ties each recorded extern call site's arg/mem fields to the pinned call, so the extern post-consistency statements quantify over real args and memory rather than an interface assumption.",
      "dependsOn": [
        "T8"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/SourceModel/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the memory/argument model is defined and related to the pinned C calls",
        "the recorded sites' arg/mem identity becomes a theorem over that model",
        "T8's limits text is updated to remove the interface-only caveat"
      ],
      "commit": "parser: model the extern call sites' arguments and memory"
    },
    {
      "id": "T11",
      "title": "Parser acceptance soundness",
      "outcome": "Acceptance implies a well-formed JSON value at the accepted span and a tape that encodes exactly that value; `.invalid` rejection implies no such value is encoded there. Depth-limit rejection is handled by the class theorem, not this soundness claim. The theorem is stated against the tape-format semantics, not only relative to parseBytes.",
      "dependsOn": [
        "T5"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Soundness/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "acceptance implies validity and a tape encoding of the value under CoveredPre and BodyOracle",
        "`.invalid` rejection implies no encoded value at the span",
        "the theorem is not merely relative to the reference parser"
      ],
      "commit": "parser: prove acceptance soundness against the tape semantics"
    },
    {
      "id": "T12",
      "title": "Stage-1 entry-array model",
      "outcome": "A Lean model of the pinned stage-1 scan computes the per-value entry array and is related to parseValue, so the parser's entry-array precondition is discharged by a model rather than assumed.",
      "dependsOn": [
        "T5"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Stage1/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "stage-1 model computes ep and agrees with the pinned scan on pinned inputs",
        "the entry-array relation to parseValue is proved",
        "T5's stage-1 oracle hypothesis is discharged"
      ],
      "commit": "parser: model stage-1 entry arrays"
    },
    {
      "id": "T13",
      "title": "String-body semantics bridge",
      "outcome": "A proved relation between the T3 string-body contracts and LeanLLVM scanChars validity, so bad escapes, control characters and unterminated strings are reasoned about semantically rather than by a trusted oracle.",
      "dependsOn": [
        "T5"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/StringBody/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "scanChars-validity relation proved for accepted and rejected bodies",
        "BodyVerdictAt is proved per span from SpanOk via the string-body bridge; the global BodyOracle remains an explicit hypothesis",
        "native or differential check on defined bodies"
      ],
      "commit": "parser: bridge string-body validity to scanChars"
    },
    {
      "id": "T15",
      "title": "Vendor the full JSON reference model",
      "outcome": "The full LeanLLVM JSON closure is recorded from the sibling working tree as an audit copy: every file with source path and sha256, a provider map (pin-identical vs sibling-differs), and a check that the pinged package supplies the model. No vendored module is claimed, because a duplicate module name is undecidable for importers; T5 imports the pin's modules directly.",
      "dependsOn": [
        "T5"
      ],
      "ownedPaths": [
        "vendor/leanllvm-json/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "provider map: 276 files, 275 pin-identical, 1 sibling-differs (ParseNative, pin superset used), claimed=0",
        "verify.sh checks the closure, hashes and provider split",
        "recorded that the pinned source already contains the full model; the vendor copy is provenance, not a build input"
      ],
      "commit": "vendor: import the full JSON reference model"
    },
    {
      "id": "T14",
      "title": "Full walk model: containers, strings, trailing",
      "outcome": "The Lean machine for the pinned parser implements containers (empty/nested arrays and objects), strings (valid, invalid bodies, unterminated), numbers, whitespace/gaps and trailing-input handling, replacing the accept-with-no-change loop stubs and the literal-only branch, with the T2 contracts re-realized on the extended model.",
      "dependsOn": [
        "T2"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/ModelFull/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "container and string behaviours are modelled from the pinned source, not stubs",
        "T2's contract realizations are re-established on the extended model",
        "termination and fault-freedom still hold for the extended machine"
      ],
      "commit": "parser: model containers, strings and trailing input"
    },
    {
      "id": "T16",
      "title": "Raw-byte string-body domain",
      "outcome": "The raw-byte span domain and the raw policy-scan bridge cover raw UTF-8, badUTF8, raw noncharacter and surrogate byte sequences via llzig_body_scan, removing the ASCII-only span limit T13 records. At the ModelFull/reference body level, raw surrogate and noncharacter cases where the model accepts and the reference refuses are recorded as named divergences, not as agreement.",
      "dependsOn": [
        "T13"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/StringBytes/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "bridge theorems over the raw-byte span domain and the policy scan",
        "badUTF8, raw noncharacter/surrogate cases accepted/refused consistently by the raw validator; model-vs-reference divergences recorded as theorems",
        "axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: bridge the raw-byte string-body domain"
    },
    {
      "id": "T17",
      "title": "ModelFull depth and fuel fidelity",
      "outcome": "The extended walk machine uses a derived fuel bound (two units per staged entry plus six) and an explicit depth counter, so the 129-open input is a limit rejection matching the reference depthExceeded and valid deep inputs are accepted on the covered staging. The bound's universal spine adequacy is not proved; the delivered evidence is the arithmetic nesting-cost lemma plus semantic witnesses.",
      "dependsOn": [
        "T14"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/ModelFull/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the derived machineFuel bound is stated as an arithmetic nesting-cost lemma; universal spine/fuel adequacy is explicitly unproved",
        "kernel witnesses: legal 100-deep accepted, 129 opens .limit/.depthExceeded 128 on both counted and padded staging, old fuel truncates, an out-of-bounds entry read rejects",
        "T14 contracts unchanged; axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: fix ModelFull depth and fuel bounds"
    },
    {
      "id": "H1",
      "title": "Body-oracle producer and raw boundary",
      "outcome": "A theorem produces the parser's BodyOracle whenever every string-opening entry has a raw-byte span whose raw scan accepts, and a complementary theorem shows the raw surrogate/noncharacter spans that cannot produce it; the admitted string-body class is stated explicitly and BodyOracle is never made unconditional.",
      "dependsOn": [],
      "ownedPaths": [
        "Zigolean/ParserProof/BodyOracle/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "producer theorem from per-span RawSpanOk and an accepting raw scan to BodyOracle",
        "negative theorems for raw surrogate/noncharacter spans",
        "full build, zero sorry, axioms only propext, Classical.choice, Quot.sound"
      ],
      "commit": "parser: produce the body oracle on accepted raw spans"
    },
    {
      "id": "H2",
      "title": "Exact rejection diagnostics",
      "outcome": "On the TokenAligned domain, the model's rejection reason and offset agree with the pinned reference; every remaining diagnostic divergence is a named theorem with a witness, and no exact-diagnostic claim is made outside that domain.",
      "dependsOn": [
        "T5"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Diagnostics/",
        "Zigolean/ParserProof/ReferenceFull/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "reason and offset mapping theorem on TokenAligned",
        "named divergence theorems outside it with witnesses",
        "full build, zero sorry, allowed axioms only"
      ],
      "commit": "parser: prove exact rejection diagnostics on aligned spans"
    },
    {
      "id": "H3",
      "title": "Compiled C byte-view correspondence",
      "outcome": "The model's byte view, entry array and cursor relate to the pinned C parser's ABI state for the covered entry, as a theorem over the pinned source with every assumption named; no claim is made about the Zig compiler lowering the source.",
      "dependsOn": [],
      "ownedPaths": [
        "Zigolean/ParserProof/Compiled/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "state relation between the model and the pinned C entry",
        "the correspondence theorem with its assumptions printed",
        "full build, zero sorry, allowed axioms only"
      ],
      "commit": "parser: relate the model to the compiled C entry"
    },
    {
      "id": "H4",
      "title": "Kernel consumer integration record",
      "outcome": "The verified parser model and writer are exercised on the actual kernel consumer path with a reproducible record of the pinned source, build, inputs and differential outcome; the record states what the differential does and does not establish.",
      "dependsOn": [
        "H1"
      ],
      "ownedPaths": [
        "Zigolean/ParserProof/Consumer/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "tracked differential driver and corpus over the kernel path",
        "recorded source/build hashes and observed outcome",
        "run on a remote host"
      ],
      "commit": "parser: record kernel consumer integration"
    },
    {
      "id": "R1",
      "title": "ReleaseFast entry pin and theorem interface",
      "outcome": "The scored ReleaseFast JSON entry is pinned with its source, C staging and adapter, flags, target, toolchain, linked externs, specialization dispatch conditions and one public Lean call trace; a branch table maps every reachable branch to its source contract and the theorem interface states the remaining premises visibly.",
      "dependsOn": [],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Pin/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "pinned source/build identity with hashes",
        "dispatch map for validate-only, no-policy and empty-escape paths",
        "theorem interface and reachable-branch table with assumptions printed"
      ],
      "commit": "releasefast: pin the scored entry and theorem interface"
    },
    {
      "id": "R2",
      "title": "ReleaseFast staging agreement at the entry",
      "outcome": "From the adapter's public precondition and the staging run, the entry-array specification, initialized readable ranges, padding-versus-logical-document relation, capacity and depth bounds, specialization-selection facts and early staging refusals are derived; one staging-to-walk branch is proved as the first composable step.",
      "dependsOn": [
        "R1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Staging/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "staging precondition derivation",
        "entry-array and readable-range theorem",
        "one staging-to-walk branch proved, remaining branches named"
      ],
      "commit": "releasefast: derive staging and the entry array"
    },
    {
      "id": "R3",
      "title": "ReleaseFast body-oracle discharge",
      "outcome": "The body oracle is derived for every string body the ReleaseFast walk reads, using the per-span results and establishing whether staging or the selected policy excludes the raw surrogate/noncharacter divergences before the model step; any disagreement that reaches the step is aligned and carries a regression fixture.",
      "dependsOn": [
        "R1",
        "R2",
        "H1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Body/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "entry-plus-staging theorem producing BodyOracle for reachable spans",
        "raw surrogate/noncharacter handling with fixtures",
        "remaining assumptions named"
      ],
      "commit": "releasefast: discharge the body oracle at the entry"
    },
    {
      "id": "R4",
      "title": "ReleaseFast termination and memory safety",
      "outcome": "For the ReleaseFast configuration, a loop or recursion measure and the needed bound are proved over the entry domain, and initialization, allocation provenance and the tape frame are tracked at the actual calls and accesses, reusing the writer and extern contracts where their preconditions are established.",
      "dependsOn": [
        "R1",
        "R2"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Safety/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "termination measure and bound",
        "memory-safety theorem at actual accesses",
        "ABI/extern assumptions recorded"
      ],
      "commit": "releasefast: prove termination and memory safety"
    },
    {
      "id": "R5",
      "title": "ReleaseFast public boundary composition",
      "outcome": "At the public observable boundary, both directions of acceptance, exact ordered tape words and count on success, and the specified refusal behavior are proved; exposed reason and offset are proved or the adapter's reference replay is shown to supply them.",
      "dependsOn": [
        "R1",
        "R2",
        "R3",
        "R4",
        "H2"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Boundary/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "public entry theorem, both acceptance directions",
        "tape/count equality and refusal fields",
        "reason/offset proof or adapter replay argument"
      ],
      "commit": "releasefast: compose the public release entry"
    },
    {
      "id": "R6",
      "title": "ReleaseFast semantic fidelity differential",
      "outcome": "The same pinned source and defined inputs are run through the Lean model and stock Zig, comparing ordered tape words, count, refusal fields and relevant memory effects across raw UTF-8, surrogate/noncharacter, specialization boundaries, depth limits and escaped strings; the record names the entry and mode each test exercises.",
      "dependsOn": [
        "R1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Differential/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "tracked differential driver and corpus",
        "zero divergences or named divergences with fixtures",
        "recorded entry/mode, source/build hashes and observed output"
      ],
      "commit": "releasefast: run the release-fidelity differential"
    },
    {
      "id": "R7",
      "title": "ReleaseFast walk and end-to-end benchmark",
      "outcome": "The walk baseline is re-run on the chosen build and the chosen Zig build is measured through the public Lean entry against guarded C and, for library claims, simdjson and yyjson at matched output work; the record labels historical C figures and pins binary and corpus identity with aggregate and per-document ratios.",
      "dependsOn": [
        "R1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Benchmark/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "same-session walk ratios with compiler/target/mode/flags",
        "end-to-end ratios through the public entry",
        "binary and corpus hashes; historical labels stated"
      ],
      "commit": "releasefast: benchmark the release entry"
    },
    {
      "id": "R8",
      "title": "ReleaseFast branch coverage close",
      "outcome": "Every reachable ReleaseFast branch, including the public refusal path and fallbacks, is covered by a checked theorem or a named semantics-preserving reduction, and the release record states the remaining ABI/extern assumptions and the exact build and inputs.",
      "dependsOn": [
        "R2",
        "R3",
        "R4",
        "R5",
        "R6",
        "R7"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Release/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "branch-coverage table with every branch discharged or named",
        "release theorem and record tied to the measured build",
        "remaining assumptions and non-claims"
      ],
      "commit": "releasefast: close the release branch coverage"
    },
    {
      "id": "N1",
      "title": "Model the scored policy-arm noncharacter refusal",
      "outcome": "The scored validate-only policy arm models `llzig_body_scan` after body validation and before the string token is appended: on an admitted string span a noncharacter at body-relative offset `at` yields the public refusal pair `(noncharacter, quote + 1 + at)`, while the internal `aborted/sinkAbort` result and its separate offset stay distinct. A generic policy lemma and the proof that the adapter exposes the pair are delivered, and the three recorded model/reference divergences are named as its intended targets.",
      "dependsOn": [
        "R3",
        "R5"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Policy/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: model the policy-arm noncharacter refusal",
      "evidence": [
        "a generic policy-arm refusal lemma over an admitted string span, with the validation and dispatch facts that make the step reachable",
        "the public refusal pair carries `noncharacter` and the byte offset, and the internal sink abort is proved separate",
        "the adapter exposes the public refusal pair",
        "the three raw-noncharacter divergences are named against the new lemma"
      ]
    },
    {
      "id": "N2",
      "title": "Derive the clean-or-refuse split over the release entry",
      "outcome": "On the scanning path, agreement is proved for a clean span and for a refusal. On the skipping path, the actual staging and dispatch guard establishes that no reachable body contains a raw policy noncharacter; escape-freedom is not used as a proxy for raw bytes. The clean-or-refuse split is derived from the entry and used to remove the noncharacter-free portion of `StagedBodySafe` from the public theorem, with the remaining body-safety premises still explicit.",
      "dependsOn": [
        "N1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Body/",
        "Zigolean/ReleaseFast/Boundary/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: derive the clean-or-refuse split",
      "evidence": [
        "clean-span and refusal agreement on the scanning path",
        "the skipping path's staging and dispatch guard implies no raw noncharacter in any reachable body",
        "the entry derives the clean-or-refuse split",
        "the noncharacter-free portion of `StagedBodySafe` is removed from the public theorem; other premises remain explicit"
      ]
    },
    {
      "id": "N3",
      "title": "Compose the public noncharacter refusal at the boundary",
      "outcome": "The public boundary distinguishes an internal sink abort carrying a policy refusal from the public invalid result, revisits the staged no-abort statement over its enlarged domain, and proves the public refusal on the newly covered inputs including the byte offset, while keeping the stock-Zig compiler assumption and the tested entry/build identified.",
      "dependsOn": [
        "N2"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Boundary/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: expose the public noncharacter refusal",
      "evidence": [
        "the internal policy abort and the public invalid result remain distinct",
        "the staged no-abort statement is re-established or revised over the enlarged domain",
        "public refusal with byte offset is proved on the newly covered inputs",
        "the compiler assumption and tested entry/build remain identified"
      ]
    },
    {
      "id": "N4",
      "title": "Differential regressions for raw noncharacters",
      "outcome": "The three pinned raw-noncharacter divergences become required agreements through the scored ReleaseFast build exercised through the public Lean entry, comparing public reason and byte offset, with added cases for a multibyte prefix, a supplementary-plane noncharacter, the same code point escaped, an ordinary Unicode string that activates the prefilter, and a mixed malformed-escape/noncharacter precedence case. Raw walk results are kept in the record so a mismatch is locatable before or after adapter exposure.",
      "dependsOn": [
        "N1",
        "R6"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Differential/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "commit": "releasefast: require raw-noncharacter agreement",
      "evidence": [
        "`raw-noncharacter-fffe` yields `invalid/noncharacter/1` in both Lean and stock Zig",
        "`raw-noncharacter-fdd0` yields `invalid/noncharacter/1`",
        "`raw-noncharacter-key` yields `invalid/noncharacter/2`",
        "multibyte-prefix, supplementary-plane, escaped, clean-prefilter and malformed/noncharacter precedence cases are recorded",
        "raw walk results and adapter-exposed results are both in the record"
      ]
    },
    {
      "id": "N5",
      "title": "Record the raw-noncharacter policy milestone",
      "outcome": "The policy milestone is recorded as progress toward the public-entry release: the new refusal lemma and exposed pair, the divergences that became agreements, the remaining body/staging premises, the tested entry/build and what is still not claimed. No earlier proved theorem is reopened.",
      "dependsOn": [
        "N2",
        "N3",
        "N4",
        "R8"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Release/",
        "docs/planning/zigolean-current-handoff.md",
        "ROADMAP.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "commit": "releasefast: record the raw-noncharacter policy close",
      "evidence": [
        "the policy lemma and exposed refusal pair are recorded with the divergences that became agreements",
        "the remaining body/staging premises and the tested entry/build are identified",
        "the public-entry release claim is not claimed complete by this item",
        "no earlier proved theorem is reopened"
      ]
    },
    {
      "id": "E1",
      "title": "Freeze the public ReleaseFast entry and state its target theorem",
      "outcome": "The scored ReleaseFast public call path is frozen: entry symbol, dispatch conditions, padding guarantees, build flags, linked helpers, binary identity and configuration. The target public theorem is written before bridge lemmas, and its obligations are mapped to the actual staging, adapter, specialization, output and delivery facts.",
      "dependsOn": [
        "R8"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "commit": "releasefast: freeze the public entry and target theorem",
      "evidence": [
        "the public entry symbol, dispatch conditions, padding, flags, helpers and binary identity are recorded",
        "the target theorem is stated over the public contract before bridge work",
        "each public-theorem obligation is mapped to an actual staging, adapter, specialization, output or delivery contract",
        "the frozen map names which obligations are open"
      ]
    },
    {
      "id": "E2A",
      "title": "Relate public staging and early exits to the model",
      "outcome": "The actual adapter and staging contracts imply the modeled entry facts, including initialized readable ranges, logical length versus padding, capacity, depth and entry-array correctness. Early refusals, allocator outcomes and reachable fallbacks satisfy the public contract under the declared assumptions.",
      "dependsOn": [
        "E1",
        "N3"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Staging.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: relate public staging to the model",
      "evidence": [
        "adapter and staging contracts imply the modeled entry facts, including readable ranges, length versus padding, capacity, depth and entry array",
        "early refusals, allocator outcomes and reachable fallbacks meet the public contract",
        "the remaining staging premise is named if not discharged"
      ]
    },
    {
      "id": "E2B",
      "title": "Relate each public walk arm to the model",
      "outcome": "A source-to-model argument covers the policy, no-policy and empty-escape arms on their actual guards, with termination, initialized accesses and the tape frame for admitted states. It consumes the split refusal surface and names any remaining body or extern premise at the entry.",
      "dependsOn": [
        "E1",
        "R4",
        "N3"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Walk.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: relate the public walk arms to the model",
      "evidence": [
        "the policy, no-policy and empty-escape arms are related to the model on their actual guards",
        "termination, initialized accesses and the tape frame are proved for admitted states",
        "the split refusal surface is consumed",
        "remaining body or extern premises are named at the entry"
      ]
    },
    {
      "id": "E3",
      "title": "Compose public output, refusal diagnostics and delivery trust",
      "outcome": "The model result is composed with the adapter's memory and observation contract: ordered tape words, count and extent on success, both acceptance directions and every public refusal class, including reason and offset, by direct proof or a proved reference-replay mapping. The tested executable is shown to reach the pinned implementation with the admitted layouts and externs, and the stock-compiler, ABI, runtime and residual C assumptions are stated.",
      "dependsOn": [
        "E2A",
        "E2B",
        "R5"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Output.lean",
        "Zigolean/ReleaseFast/Public/Delivery.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: compose public output and delivery",
      "evidence": [
        "ordered tape words, count and extent are proved on success",
        "both acceptance directions and every public refusal class are covered, including reason and offset",
        "the tested executable reaches the pinned implementation with admitted layouts and externs",
        "compiler, ABI, runtime and residual C assumptions are stated at the entry"
      ]
    },
    {
      "id": "V1",
      "title": "Build the public-entry executable and run the differential through it",
      "outcome": "The release executable is built with the agreed toolchain and its hash, link selection, configuration and corpus are recorded. The stock-Zig differential runs through that public entry and covers policy, staging, depth, limit and fallback cases, recording exact tape and public error comparisons.",
      "dependsOn": [
        "E3",
        "N4"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Checks.lean",
        "Zigolean/ReleaseFast/Differential/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "commit": "releasefast: run the differential through the public entry",
      "evidence": [
        "the public-entry executable's hash, link selection, configuration and corpus are recorded",
        "the differential runs through the public entry",
        "policy, staging, depth, limit and fallback cases are covered",
        "exact tape and public error comparisons are recorded"
      ]
    },
    {
      "id": "V2",
      "title": "Measure the public Lean call end to end",
      "outcome": "The exact release executable is compared on one host against the guarded C route with identical output work, under a frozen corpus and aggregation rule. The walk gate uses the existing 1.10× C threshold; the end-to-end gate is stated before scoring. A simdjson/yyjson claim requires its own matched-output comparison, and historical C figures retain their original build label.",
      "dependsOn": [
        "V1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Bench.lean",
        "Zigolean/ReleaseFast/Benchmark/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "commit": "releasefast: measure the public Lean call end to end",
      "evidence": [
        "same-host comparison uses the exact release executable and identical output work",
        "corpus and aggregation are frozen before timing",
        "the walk gate uses 1.10× C and the end-to-end gate is declared before scoring",
        "any competitor claim is measured at matched output work; historical figures keep their original build label"
      ]
    },
    {
      "id": "V3",
      "title": "Close the public-entry release",
      "outcome": "The release theorem and its entry assumptions, build and run commands, executable hash, regression results and timings are recorded. The public README is updated against those results and the revision to tag is identified. The policy milestone is reported as progress if it is the only part landed.",
      "dependsOn": [
        "V2",
        "N5",
        "P1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Release/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "commit": "releasefast: close the public-entry release",
      "evidence": [
        "the public theorem and its entry assumptions are recorded",
        "build and run commands, executable hash, regression results and timings are recorded",
        "README is updated against the measured results",
        "the revision to tag is identified and any partial milestone is labelled progress"
      ]
    },
    {
      "id": "P1",
      "title": "Prove the native entry contracts",
      "outcome": "`NativeEntryContracts` is established for the pinned public entry under the declared trust assumptions: status is zero exactly when the reference accepts for every default-limit input, including early exits, policy refusal, fallback and `.inputTooLong`; on a reference success the native object has the exact header and `16 + 8 * count` extent, and its ordered words decode to the reference token list with stage/walk initialization, capacity, bounds, termination and framing carried in. `publicTarget_of_native` then yields the all-input public theorem. Superseded: `NativeEntryContracts` is not established — the only route to it is `nativeEntryContracts_of_bridge` on the uninhabited `NativeEntryBridge`, so `publicTarget_of_native` yields nothing; the audit module `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean` refutes the universal `clean` and `prefilter` facts, and the held all-input correctness claim in the release section above is the current release decision.",
      "dependsOn": [
        "E3",
        "V1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Entry.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: prove the native entry contracts",
      "evidence": [
        "status is zero exactly when the reference accepts for every default-limit input",
        "early exits, policy refusal, fallback and `.inputTooLong` are covered or proved unreachable under the theorem assumptions",
        "successful output has the exact header and `16 + 8 * count` extent",
        "ordered words decode to the reference token list with initialization, capacity, bounds, termination and framing",
        "`publicTarget` requires the nine `ExecutionFacts` hypotheses; the audit refutes the universal `clean` and `prefilter` facts"
      ]
    },
    {
      "id": "A2",
      "title": "Model one actual public execution",
      "outcome": "The pinned public call is modeled with its input, runtime state, allocator outcome, staging outcome and returned object. The execution induces the corresponding `StageRun`, and the observed bytes are proved to come from the same call.",
      "dependsOn": [
        "P1"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Execution.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: model one public execution",
      "evidence": [
        "an execution record carries input, runtime, allocator, staging and returned object",
        "the execution induces the corresponding StageRun",
        "the observed bytes are proved to come from the same call"
      ]
    },
    {
      "id": "A3",
      "title": "State and use the allocation-sufficient precondition",
      "outcome": "The JSON agreement target states sufficient allocation as a runtime precondition and derives exclusion of both allocation-failure branches for executions satisfying it. Allocation failure remains representable on other executions; any resource-failure API is specified separately.",
      "dependsOn": [
        "A2"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Alloc.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: state the allocation precondition",
      "evidence": [
        "sufficient allocation is a runtime precondition of the public theorem",
        "both allocation-failure branches are excluded for satisfying executions",
        "allocation failure remains representable elsewhere",
        "the chosen scope is recorded in the theorem and README"
      ]
    },
    {
      "id": "A4",
      "title": "Derive status and output observations for the execution",
      "outcome": "For the modeled execution, status agreement is derived covering over-limit, BOM/UTF-8, fallback, policy and ordinary paths with exact ParseError replay; success derives the object's `16 + 8 * count` extent and ordered words from the actual writes, using the packed-token inverse. Staging, bounds, termination and frame obligations are carried through.",
      "dependsOn": [
        "A2",
        "A3"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Observe.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: derive the execution observations",
      "evidence": [
        "status agreement covers over-limit, BOM/UTF-8, fallback, policy and ordinary paths",
        "exact ParseError replay is derived",
        "success derives the header extent and ordered packed words",
        "staging, bounds, termination and frame obligations are carried"
      ]
    },
    {
      "id": "A5",
      "title": "Compose the repaired public theorem",
      "outcome": "The repaired all-execution public theorem is composed under the agreed trust boundary, with the explicit runtime/allocator precondition, stock-Zig and FFI/helper assumptions stated individually, and a transitive axiom report. The vacuous bridge is not used.",
      "dependsOn": [
        "A3",
        "A4"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Public/Repaired.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "commit": "releasefast: compose the repaired public theorem",
      "evidence": [
        "the all-execution theorem quantifies over permitted executions with the runtime/allocator precondition",
        "the vacuous bridge is not used",
        "trust-boundary assumptions are stated individually",
        "the transitive axiom report is published"
      ]
    },
    {
      "id": "A6",
      "title": "Republish the release record",
      "outcome": "The checked repaired theorem, hypotheses, axiom report, link/build record and unchanged benchmark evidence are republished; the conditional theorem, the two refutations of the universal `clean` and `prefilter` facts, the held all-input correctness claim and the three next obligations are recorded; the revision to tag is identified.",
      "dependsOn": [
        "A5"
      ],
      "ownedPaths": [
        "Zigolean/ReleaseFast/Release/",
        "README.md",
        "docs/planning/zigolean-current-handoff.md",
        "ROADMAP.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "commit": "releasefast: republish the repaired release record",
      "evidence": [
        "the repaired theorem and hypotheses are published",
        "the axiom and build/link records are published",
        "the all-input claim is held and the two refutations are recorded",
        "the benchmark evidence is not reattributed",
        "the tag revision is identified"
      ]
    }
  ]
}
```
