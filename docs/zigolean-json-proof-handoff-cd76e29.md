# Zigolean handoff — close the public JSON parser proof

**6 December 2026 · `dag/zigolean-subset` · `cd76e29` · Lean 4.35.0**

## North Star

Prove that the public Zig entry `parseBytesNativeTape` terminates and implements the existing JSON model on every permitted resource-sufficient execution at default limits. The model defines `ValidDocument bs v` as `RfcText bs v ∧ Policy v`. The shipped parser must satisfy both directions. [JSON model](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Spec.lean#L486)

- **Soundness.** For every input `bs`, if the entry succeeds, the returned tape carries `bs` and decodes to some `v` satisfying `ValidDocument bs v`.
- **Bounded completeness.** For every `bs` and `v` satisfying `ValidDocument bs v`, if the input length, value depth and token count fit the default limits, the entry succeeds and its returned tape decodes to that same `v`.

Prove the public entry agrees with `parseBytes`, then compose that result with `decodeTape_correct` and `parseRef_complete`. This reuses the existing JSON proofs. The public API additionally promises the reference token order, the exact returned extent of `16 + 8 * count` bytes on success, and the same public `ParseError` on refusal. [Reference soundness](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Correct.lean#L4126) · [Reference completeness](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Correct.lean#L4074) · [Public target](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Target.lean#L44)

## Where the proof stands at `cd76e29`

The modeled walk already has general acceptance equivalence and tape agreement under `CoveredPre` and `BodyOracle`. The public theorem still assumes facts about staging, status and returned bytes. Two of its universal premises, `clean` and `prefilter`, have kernel-checked counterexamples even with sufficient allocation. The release claim remains open. The measured candidate passed the performance gate. [Walk agreement](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ParserProof/ReferenceFull/Agreement.lean#L44) · [Public proof obligations](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L201)

## Release status

> the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. The five `ReleasePremises` fields are `write`, `utf8`, `term`, `polRefines` and `utf8Refuses`. The bundle is conditional per input and is not universal: `loneQuote_not_term` refutes `term` and `loneQuote_not_releasePremises` refutes the bundle at the lone quote; `term` is false at the lone quote, so there is no all-input theorem, and no `∀ bs` form or unconditional `publicTarget` corollary is stated.

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution, and no compiled-entry termination theorem is proved. `nativeTapeRun` is opaque and its progress is the `ExternalAssumption.zigCompilerFidelity` trust row.

The remaining work is all-input branch derivation (`term`/`utf8`), UTF-8 refusal alignment, policy/string refinement (`polRefines`) and the `write`/ABI trust row.

The audit module `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`, built as `Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`, proves `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. The benchmark and the executable differential are unaffected.

## Next merge

The remaining work is all-input branch derivation (`term`/`utf8`), UTF-8 refusal alignment, policy/string refinement (`polRefines`) and the `write`/ABI trust row.

## Remaining proof work

1. **String scanning.** Derive the input branches for `utf8` and `term` at every input: a delimited scan yields the required span evidence and an unterminated scan the corresponding refusal. `term` is false at the lone quote, so no all-input bundle exists. [Span obligation](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Body/Basic.lean#L46)
2. **Public status and returned bytes.** Per-input status and output are already derived by `producedStatusOutput_of_releasePremises` under `ReleasePremises`. What remains is the `utf8Refuses` alignment with the reference scanner's bad-UTF-8 refusal and the `write`/ABI trust row, where `nativeTapeRun` is opaque and progress rests on `ExternalAssumption.zigCompilerFidelity`.
3. **Policy/string refinement.** Prove `polRefines`, deriving parser decisions from the source semantics, and keep differential testing as evidence for semantic fidelity.

For each proof merge, identify the universal lemma, the public obligation it discharges or weakens, and the remaining hypotheses. Keep the lone quote and quoted raw U+FDD0 as regressions for the two refuted premises. The existing `true` tape fixture checks a particular layout. All three are useful diagnostics. The proof milestones above quantify over inputs, positions or record indices. [Audit witnesses](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L227)

## Reproduce the audit

At the source revision `cd76e296c3b45c115dda032909c658ef3205b368` (in this tree), build the tracked audit module:

```sh
nix develop --offline -c lake build Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample
```

Lean checked `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. Each reported exactly `[propext, Classical.choice, Quot.sound]`.

## Performance evidence to carry forward

V2 measured candidate `69712c88…`, built from `87e66e1`. Its recorded pre-timing differential was **45/45**, its output equality gate was **28/28**, and its median elapsed-time ratios were **1.003073×** end to end against the C route and **0.948489×** for the Zig walk against the C walk. At `cd76e29` the verifier reproduced the recorded aggregates, rejected all 25 mutations and accepted the no-op. The audit took no fresh timings. If the repair changes the release executable's hash, rerun the differential and timings on that executable before attributing these results to it. [Performance record](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
