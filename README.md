# Zigolean

![Zigolean](assets/zigolean.png)

**Reason about Zig programs in Lean. Run them with stock Zig.**

Zigolean gives a supported fragment of Zig an executable semantics in [Lean](https://lean-lang.org/). You write systems code in Zig and state its contract in Lean. The semantics lets you prove what the code returns, which memory it changes, and whether it terminates under the contract’s preconditions. You can then use that contract when proving properties of code that calls it.

The goal is to make it practical to build fast applications whose critical behavior has a precise specification. A program can use ordinary Zig for the application and concentrate proof effort on the code that interprets inputs, updates shared data structures, or passes results across an interface.

## A fast JSON parser with a precise contract

JSON is the first substantial application. The Zig walk validates the document and emits a **packed tape** of token kinds and byte spans. Downstream code can use those spans to identify values in the original input. The reference parser in Lean specifies what an accepted document means, which tokens the tape should contain, and how refusals are classified. [Pinned Zig walk](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/zig/walk.zig) · [Lean reference agreement](Zigolean/ParserProof/ReferenceFull/Agreement.lean)

A concrete example is the tape writer. Its Lean contract says that, given a valid writer with room for one more record, appending a token writes the packed tag and offsets, advances the count by one, and preserves unrelated memory. Parser code can use that contract at each call site. The same pattern works for an application’s own components: specify the operation at the boundary, prove it against the Zig semantics, and use the result in callers. [Writer proofs and callers](Zigolean/Writer/Callers)

## Performance

The relevant comparison is against **simdjson** and **yyjson**. On the same AMD EPYC 9B45 host and the same ten-document corpus, the ReleaseFast Zig walk measures as follows (ratio = Zigolean walk median ÷ competitor median; lower is faster):

| Comparison | simdjson 5.0.5 | yyjson 0.13.0 |
| --- | ---: | ---: |
| **Parse only** (no summary produced) | **1.11×** | **1.29×** |
| **Parse + digest** (DOM walk + 64-bit digest) | **0.68×** | **0.70×** |

Against a parse-only comparator the Zig walk is slower, because it also emits the packed token tape. Against a comparator that additionally builds a DOM and folds a digest it is faster, but the outputs still differ: Zigolean emits ordered token kinds, spans and count, not one hash. This is therefore **not a matched-output claim**: no comparison yet gives both sides the same tape (or both the same digest). Per-document rows and the work caveat are in [Competitor benchmark](Zigolean/ReleaseFast/Benchmark/COMPETITORS.md); the walk harness and its own ratios are in [Benchmark method and data](Zigolean/ReleaseFast/Benchmark/RECORD.md).

![Zigolean ReleaseFast JSON performance against simdjson and yyjson](assets/zigolean-vs-simdjson-yyjson-dark.png)

*Chart: geometric mean of the ten per-workload parse+digest ratios; parse-only arms are omitted because they emit no summary. Outputs differ, so this is not a matched-output claim.*

## What is proved today

- **Zig semantics.** The supported source fragment elaborates into a typed core with an executable step semantics. The surface-to-core simulation lets Lean proofs use that model for the supported operations. [Surface fragment](json-surface/spec/zig-surface-json.md) · [Simulation](Zigolean/JsonSurface/DenoteExt/Simulation.lean)
- **Parser model.** Under the stated staging and string-body assumptions, the ReleaseFast model accepts exactly when the pinned reference accepts. On success it produces the same ordered packed tape and count. Rejection classes agree on the covered domain, and exact diagnostics are proved on the separately stated token-aligned domain. [Public-boundary theorem](Zigolean/ReleaseFast/Boundary/Entry.lean) · [Release record](Zigolean/ReleaseFast/Release/RELEASE.md)
- **Native evidence.** The pinned stock-Zig differential records **30 agreements, three known divergences and four cases resolved during staging**. In the three divergences, stock Zig rejects a raw Unicode noncharacter in a string while the Lean model accepts it. The release roadmap tracks that policy gap and the remaining connection from the public adapter and native entry to the model. The intended delivery path trusts the pinned compiler for defined executions and uses differential testing to check the model against native behavior. [Differential record](Zigolean/ReleaseFast/Differential/RECORD.md) · [Release roadmap](ROADMAP.md)

## Try it

The preview described here is on `dag/zigolean-subset` at `e5d0331`. The development shell pins Lean 4.35.0 and Zig 0.17.1.

```bash
git clone https://github.com/scidonia/zigolean.git
cd zigolean
git checkout e5d0331
nix develop -c lake build
bash Zigolean/ReleaseFast/Release/checks/release-record.sh
bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh
```

Start with [the byte-compaction example](examples/zig/kernels/packNonzero.zig) and [its total-correctness proof](Zigolean/Theory/Source/PackNonzero.lean) for a small example of the workflow. See [the differential record](Zigolean/ReleaseFast/Differential/RECORD.md) and [the benchmark record](Zigolean/ReleaseFast/Benchmark/RECORD.md) for reproduction instructions and source pins.


## ReleaseFast release

The ReleaseFast release record is
[`Zigolean/ReleaseFast/Release/RELEASE.md`](Zigolean/ReleaseFast/Release/RELEASE.md).
It states the `releaseClaim` bundle — the conditional public-boundary theorem,
the 50-row branch table, the assumption register and the pinned build inputs —
and the public JSON guarantee. The guarantee is the all-input theorem
`publicTarget_of_realization : NativeObjectRealization → publicTarget` in
[`Zigolean/ReleaseFast/Public/RealizationWiring.lean`](Zigolean/ReleaseFast/Public/RealizationWiring.lean),
with the per-input composition `publicTargetAt_of_releasePremises` under the
one-field `ReleasePremises bs` bundle (`image`) and the success, refusal and
bounded-completeness corollaries `produced_native_sound`,
`produced_native_refuses` and `produced_native_complete`. The earlier
`ExecutionFacts` audit is historical: `noUniversalExecutionFacts`,
`noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`
refute its universal `clean` and `prefilter` facts. The earlier bridge is
history too: `noNativeEntryBridge` proves `NativeEntryBridge` is uninhabited,
so `publicTarget_of_bridge` is vacuous.
The five source-to-native obstacles are recorded by the safety register's
`BoundaryItem` rows.

The JSON proof North Star is termination, soundness and bounded completeness for the public entry.

The current guarantee is the all-input theorem `publicTarget_of_realization : NativeObjectRealization → publicTarget`, where `publicTarget := ∀ bs, publicTargetAt bs`. For every input `bs`, a successful native call returns a tape whose input is `bs` and whose ordered tokens and count are the reference `parseBytes` tape's, with extent `16 + 8 * count`; `produced_native_sound` also decodes it to a `ValidDocument bs v`. A refusal returns the reference parser's exact `ParseError` (`produced_native_refuses`), and an over-limit input is covered by the target: both entries refuse it as `.inputTooLong`. Bounded completeness is the corollary `produced_native_complete`: for `ValidDocument bs v` within the default input, depth and token limits (`bs.size ≤ Limits.default.maxInput`, `v.depth ≤ Limits.default.maxDepth`, `v.tokenCount ≤ Limits.default.maxTokens`), the entry succeeds and decodes to that same `v`; it requires `ReleasePremises bs`, which `NativeObjectRealization` supplies at every input, so its realization scope is that same all-input assumption, not an unconditional theorem.

The earlier `ExecutionFacts` audit is historical: `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation` refute its universal `clean` and `prefilter` facts. The bridge route is history as well: `publicTarget_of_bridge` is vacuous, and `noNativeEntryBridge` proves `NativeEntryBridge` is uninhabited.

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. `ReleasePremises` has one field, `image`: `image` is the writer/ABI object layout (`NativeObjectImage`); the scanning arm's reference-to-model direction is the theorem `producedPremises_polRefines`; the repaired walk's soundness is the proposition `WalkSound`, proved by `walkSound`, and `noncharBytes_pinnedWalk_aborted` records the raw U+FDD0 refusal. `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged as theorems at every produced staging, not bundle fields. The bundle is conditional per input: the repaired `pinnedWalk` refuses the raw U+FDD0 document (`noncharBytes_pinnedWalk_aborted`), and the old staged-walk counterexample is historical. The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`: `NativeObjectRealization` supplies the writer/ABI object image at every input, so `image` is the only remaining trust row and the result stays conditional on that assumption. The mathematical rows of the bundle are inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`).

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution. The repaired source walk's termination is the theorem `pinnedWalk_terminates`: at every staged payload of a permitted, resource-sufficient execution the repaired walk either takes the policy-abort exit (`PinnedWalkAborts`) or is the bounded model walk (`PinnedWalkBounded`), and `producedCall_returns` proves the produced source call returns at every input within the default input limit. That model/source termination is not compiled-entry termination: compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem, because `CompilerProgressTransfer` is a hypothesis with no Lean witness and `nativeTapeRun` is opaque. `PublicBoundary.notAborted` is over `stagedWalk`, the model walk, so it does not contradict the separate `pinnedWalk` policy-abort exit.

The trust rows are explicit: `NativeObjectRealization` is the environmental realization, the returned object equals the source image; `SourceWriteLink` is not proved inhabited; compiled-call progress is the assumed `CompilerProgressTransfer`; and `zigCompilerFidelity` carries the stock-compiler obligation. No compiled-entry termination theorem is stated. The benchmark and the executable differential are unaffected.

The 18-line transitive axiom report is the census at
`Zigolean/ReleaseFast/Public/Repaired.lean:281-298`; every line reports only
`propext`, `Classical.choice` and `Quot.sound`.
The earlier bridge `NativeEntryBridge` is uninhabited:
[`Zigolean/ReleaseFast/Public/NativeBridgeCounterexample.lean`](Zigolean/ReleaseFast/Public/NativeBridgeCounterexample.lean)
proves `noNativeEntryBridge : ¬ NativeEntryBridge`, because on the empty byte
array both the input-length and capacity guards pass, so the staging relation
admits `.adapterNoMemory` while the bridge's universal `noAlloc` field excludes
it. `publicTarget_of_bridge` is vacuous; this refutes the bridge specification,
not the executable, and the repaired theorem does not use the bridge.
The benchmark and the executable differential are unaffected.

The public-entry differential in
[`Differential/PUBLIC-RECORD.md`](Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md)
ran the repository-built executable over 45 cases: 45 rows agree, 0
divergences, observation stream `1200f77f…`. The V1 executable `7c1ac599…` is
recorded there as provenance; its timing was not measured.

The V2 measurement in
[`Benchmark/RECORD-V2.md`](Zigolean/ReleaseFast/Benchmark/RECORD-V2.md) measured
a rebuilt release candidate, sha256 `69712c88…`, built from a clean `87e66e1`
checkout under the configuration recorded in
`Zigolean/ReleaseFast/Benchmark/expected-v2/metadata.txt` and
`Zigolean/ReleaseFast/Benchmark/expected-v2/differential/metadata.txt`. It
passed its 28-row equality gate and recorded an end-to-end median of `1.003073`
(`1003073` ppm) and a walk-gate median of `0.948489` (`948489` ppm). Those are
measurements of named executables, not a theorem.

The revision to tag is the commit carrying this record on `dag/zigolean-subset`,
based on `5f7352e`; the measured artifact's source revision is `87e66e1`, and
no byte-identity between the tag tree and that build is claimed. A rebuild at
the tag revision is a separate measurement; a changed executable hash must not
reuse the recorded timings.


## Layout

| Path | Contents |
| --- | --- |
| `Zigolean.lean` | root library module |
| `lakefile.toml` | root package, default target, Lean-LLVM git pin |
| `lake-manifest.json` | committed package manifest: Lean-LLVM, mathlib, and mathlib's requires |
| `lean-toolchain` | Lean 4.35.0 |
| `flake.nix`, `flake.lock` | pinned dev shell, input sources, and Lake path overrides |
| `tools/gen-lake-manifest.sh` | regenerates `lake-manifest.json` from the pinned LeanLLVM source |
| `tools/checks/` | build and resolution checks |

## Build pins

- Lean-LLVM `dcfcb07491d200cde9179b59e044a0f49a3db722` (`dcfcb07`).
- mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, resolved but never
  nix-built.
- Lean `4.35.0`, Zig `0.17.1`, from the locked nixpkgs.

The flake exposes the pins as `.#pins.leanVersion`, `.#pins.zigVersion`,
`.#pins.leanllvmRev`, `.#pins.leanllvmSrc`, `.#pins.mathlibRev`,
`.#pins.mathlibSrc`, and `.#pins.lakePackages`.

`lake update` is never run. The committed `lake-manifest.json` makes Lake use
the flake's `--packages` path override instead of auto-updating, and the `lake`
wrapper in the dev shell refuses `update` and `upgrade`.

## Checks

```bash
bash tools/checks/z1-devshell.sh
bash tests/checks/z7-compare.sh
```

The first scenario copies the tree to a fresh directory, evaluates the pins with
`nix eval --offline`, and runs `tools/checks/z1-probe.sh` in `nix develop
--offline` with a dead proxy, then asserts the pinned revisions and versions,
that the package override points LeanLLVM and mathlib at the pinned store paths,
that the materialized LeanLLVM copy matches the archived source with no `.git`,
and that `lake build` exits 0 without a fetch marker.

The second runs the admitted fixtures through the Lean interpreter and the
pinned Zig compiler on the same empty, all-zero, all-nonzero, and mixed byte
inputs, compares the two result tables, and checks the rejection fixtures
against their error kinds.

## Remote build

Run from the repository root, against a host that can reach the store the
archive is copied to:

```bash
nix flake archive --to ssh-ng://<host> .
tar --exclude=.lake --exclude=.git --exclude='result*' -czf - . \
  | ssh <host> 'rm -rf /tmp/zigolean && mkdir -p /tmp/zigolean && tar -xz -C /tmp/zigolean'
ssh <host> 'cd /tmp/zigolean && nix develop -c lake build'
```

`nix flake archive` copies the flake and every input's source tree into the
host's store, so the host resolves no input and clones no dependency. The one
non-archive substitution is `cache.nixos.org`: the remote build has no GitHub
route, so only the Lean, Zig, and build-input store paths come from the binary
cache. The sanitized LeanLLVM tree and the packages JSON are built from the
archived source on the host; Lake then copies each pinned package into
`.lake/packages` (about 219 MB, no network).

## Limits of this coverage

- **Body oracle.** Parser agreement and acceptance soundness carry `BodyOracle`
  explicitly. `BodyVerdictAt` is proved per span on `SpanOk`; no theorem
  composes the covered domain into a global `BodyOracle`. The raw-byte bridge
  covers the raw policy scan; at the model level, raw surrogates and
  noncharacters are accepted by the model while the reference refuses them, and
  those cases are recorded as divergences rather than claimed as agreement.
- **Exact diagnostics.** On `TokenAligned`, `Diagnostics/Exact` proves that the
  model's rejection reason and offset equal the pinned reference mapping, with
  non-vacuous `1 2`, `[tru ]` and control-body witnesses. Outside that domain the
  named divergences (for example the unterminated-control row) remain explicit
  non-claims; no exact-diagnostic claim is made there.
- **Surface semantics scope.** The denotation covers the fragment the JSON
  kernel uses. Signed `c_int` covers literals and comparisons; untracked
  comparison operands (arithmetic results, unbound call results) keep the
  kernel's unsigned comparison, as stated in `DenoteSigned/Limits.lean`.
- **Compiled bridge.** `Compiled/Reachable.lean` proves `stateRel_stage` /
  `stateRel_exists`: the model's byte view, entry array and cursor satisfy a
  `StateRel` to a `Stage2ABI` record over a canonical flat memory. It is not a
  relation to a compiled C object's memory and registers, and no theorem
  relates it to the Zig compiler's lowering; that compiled-state remainder is
  a named open obligation (`Compiled/Obligation.lean`), with no inhabitant and
  no consumer.
- **ReleaseFast release is conditional.** The repaired public-entry theorem
  `publicTarget_of_executionFacts` in
  `Zigolean/ReleaseFast/Public/Repaired.lean` is conditional on the nine
  universal `ExecutionFacts` hypotheses; `repairedTargetStatus` remains the historical A6
  scope string, superseded by the audit; the held-claim sentence in this record
  is the release decision, not that constant's value. The all-input correctness
  claim is held. The per-input composition `publicTargetAt_of_releasePremises`
  in `Zigolean/ReleaseFast/Public/Composition.lean` states the result per input
  under `ReleasePremises bs`; the all-input form is
  `publicTarget_of_realization : NativeObjectRealization → publicTarget`,
  conditional on the `NativeObjectRealization` writer/ABI assumption. The universal `clean`
  and `prefilter` facts are refuted even with sufficient allocation by the lone
  quote and the quoted raw U+FDD0, proved in
  `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`
  (`Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`) as
  `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and
  `noUniversalPrefilterEvenWithAllocation`; the conditional theorem is not
  usable as correctness. The earlier bridge `NativeEntryBridge` is uninhabited
  (`noNativeEntryBridge`), so `publicTarget_of_bridge` is vacuous; that route is
  history, and the failure is in the bridge specification, not the executable.
  The benchmark and the executable differential are unaffected.
  The public-entry differential (45 rows agree, 0 divergences) and the V2
  end-to-end numbers are executable measurements of the named executables, not
  a proof of the repaired conditional theorem and not a benchmark-entry
  theorem, and the public source walk is `pinnedWalk`, whose refusal is `noncharBytes_pinnedWalk_aborted`.
- **Paused compilation path.** Z10–Z14 (placement, loop budget, property
  transport, region composition, native artifact) are paused. Z8's source
  total-correctness result and Z9's lowering remain available if that path
  resumes.
- `bash tools/checks/z1-devshell.sh` covers the local no-forge build: every
  input is evaluated offline, the packages override resolves from the store,
  and the build runs behind a dead proxy.
- The fresh-host leg is a recorded run on `zigolean-01a23129`, not an automated
  check. No script here drives a remote host or asserts anything about one.
- The `nix flake archive` step needs the local network once, at archive time;
  the host build after it does not.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
