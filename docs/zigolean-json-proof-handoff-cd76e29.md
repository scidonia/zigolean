# Zigolean handoff — close the public JSON parser proof

**7 December 2026 · `dag/zigolean-subset` · Lean 4.35.0**

## North Star

Prove that the public Zig entry `parseBytesNativeTape` terminates and implements the existing JSON model on every permitted resource-sufficient execution at default limits. The model defines `ValidDocument bs v` as `RfcText bs v ∧ Policy v`. The shipped parser must satisfy both directions. [JSON model](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Spec.lean#L486)

- **Soundness.** For every input `bs`, if the entry succeeds, the returned tape carries `bs` and decodes to some `v` satisfying `ValidDocument bs v`.
- **Bounded completeness.** For every `bs` and `v` satisfying `ValidDocument bs v`, if the input length, value depth and token count fit the default limits, the entry succeeds and its returned tape decodes to that same `v`.

Prove the public entry agrees with `parseBytes`, then compose that result with `decodeTape_correct` and `parseRef_complete`. This reuses the existing JSON proofs. The public API additionally promises the reference token order, the exact returned extent of `16 + 8 * count` bytes on success, and the same public `ParseError` on refusal. [Reference soundness](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Correct.lean#L4126) · [Reference completeness](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Correct.lean#L4074) · [Public target](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Target.lean#L44)

The JSON proof North Star is termination, soundness and bounded completeness for the public entry.

## Where the proof stood at `cd76e29`

The modeled walk already had general acceptance equivalence and tape agreement under `CoveredPre` and `BodyOracle`. At that revision the public theorem still assumed facts about staging, status and returned bytes. Two of its universal premises, `clean` and `prefilter`, have kernel-checked counterexamples even with sufficient allocation. The release claim was open at that revision. The measured candidate passed the performance gate. [Walk agreement](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ParserProof/ReferenceFull/Agreement.lean#L44) · [Public proof obligations](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L201)

## Release status

The current guarantee is the all-input theorem `publicTarget_of_realization : NativeObjectRealization → publicTarget` in `Zigolean/ReleaseFast/Public/RealizationWiring.lean`, where `publicTarget := ∀ bs, publicTargetAt bs`. For every input `bs`, a successful native call returns a tape whose input is `bs` and whose ordered tokens and count are the reference `parseBytes` tape's, with extent `16 + 8 * count`; `produced_native_sound` also decodes it to a `ValidDocument bs v`. A refusal returns the reference parser's exact `ParseError` (`produced_native_refuses`), and an over-limit input is covered by the target: both entries refuse it as `.inputTooLong`. Bounded completeness is the corollary `produced_native_complete`: for `ValidDocument bs v` within the default input, depth and token limits (`bs.size ≤ Limits.default.maxInput`, `v.depth ≤ Limits.default.maxDepth`, `v.tokenCount ≤ Limits.default.maxTokens`), the entry succeeds and decodes to that same `v`; it requires `ReleasePremises bs`, which `NativeObjectRealization` supplies at every input, so its realization scope is that same all-input assumption, not an unconditional theorem.

The earlier `ExecutionFacts` audit is historical: `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation` refute its universal `clean` and `prefilter` facts. The bridge route is history as well: `publicTarget_of_bridge` is vacuous, and `noNativeEntryBridge` proves `NativeEntryBridge` is uninhabited.

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. `ReleasePremises` has one field, `image`: `image` is the writer/ABI object layout (`NativeObjectImage`); the scanning arm's reference-to-model direction is the theorem `producedPremises_polRefines`; the repaired walk's soundness is the proposition `WalkSound`, proved by `walkSound`, and `noncharBytes_pinnedWalk_aborted` records the raw U+FDD0 refusal. `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged as theorems at every produced staging, not bundle fields. The bundle is conditional per input: the repaired `pinnedWalk` refuses the raw U+FDD0 document (`noncharBytes_pinnedWalk_aborted`), and the old staged-walk counterexample is historical. The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`: `NativeObjectRealization` supplies the writer/ABI object image at every input, so `image` is the only remaining trust row and the result stays conditional on that assumption. The mathematical rows of the bundle are inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`).

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution. The repaired source walk's termination is the theorem `pinnedWalk_terminates`: at every staged payload of a permitted, resource-sufficient execution the repaired walk either takes the policy-abort exit (`PinnedWalkAborts`) or is the bounded model walk (`PinnedWalkBounded`), and `producedCall_returns` proves the produced source call returns at every input within the default input limit. That model/source termination is not compiled-entry termination: compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem, because `CompilerProgressTransfer` is a hypothesis with no Lean witness and `nativeTapeRun` is opaque. `PublicBoundary.notAborted` is over `stagedWalk`, the model walk, so it does not contradict the separate `pinnedWalk` policy-abort exit.

The trust rows are explicit: `NativeObjectRealization` is the environmental realization, the returned object equals the source image; `SourceWriteLink` is not proved inhabited; compiled-call progress is the assumed `CompilerProgressTransfer`; and `zigCompilerFidelity` carries the stock-compiler obligation. No compiled-entry termination theorem is stated. The benchmark and the executable differential are unaffected.

## Next merge

The open trust rows are `NativeObjectRealization`, `SourceWriteLink`, `CompilerProgressTransfer` and `zigCompilerFidelity`; no compiled-entry termination theorem is stated.

## Remaining proof work

1. **Policy/string refinement.** The direction is now the theorem `producedPremises_polRefines`, not a residual: it derives parser decisions from the source semantics, and differential testing remains evidence for semantic fidelity.
2. **Trust rows.** Discharge or bound `NativeObjectRealization` (the environmental realization that the returned object equals the source image), `SourceWriteLink` (not proved inhabited), the assumed `CompilerProgressTransfer`, and `zigCompilerFidelity`; compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem: `CompilerProgressTransfer` is a hypothesis with no Lean witness, because `nativeTapeRun` is opaque.
3. **Abstract public-boundary premises.** The per-input composition discharges the per-body UTF-8, prefilter, body-branch and bad-UTF-8 refusal rows at every produced staging. The separate public-boundary claim still names its abstract `StagedBodySafe` premise, `AdapterPre` and the adapter replay for arbitrary staged entries.

For each proof merge, identify the universal lemma, the public obligation it discharges or weakens, and the remaining hypotheses. Keep the lone quote and quoted raw U+FDD0 as regressions for the two refuted universal facts from the audit. The existing `true` tape fixture checks a particular layout. All three are useful diagnostics. The proof milestones above quantify over inputs, positions or record indices. [Audit witnesses](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L227)

## Reproduce the audit

At the source revision `cd76e296c3b45c115dda032909c658ef3205b368` (in this tree), build the tracked audit module:

```sh
nix develop --offline -c lake build Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample
```

Lean checked `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. Each reported exactly `[propext, Classical.choice, Quot.sound]`.

## Performance evidence to carry forward

V2 measured candidate `69712c88…`, built from `87e66e1`. Its recorded pre-timing differential was **45/45**, its output equality gate was **28/28**, and its median elapsed-time ratios were **1.003073×** end to end against the C route and **0.948489×** for the Zig walk against the C walk. At `cd76e29` the verifier reproduced the recorded aggregates, rejected all 25 mutations and accepted the no-op. The audit took no fresh timings. If the repair changes the release executable's hash, rerun the differential and timings on that executable before attributing these results to it. [Performance record](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
