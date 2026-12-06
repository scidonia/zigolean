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

The audit module `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`, built as `Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`, proves `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. The benchmark and the executable differential are unaffected.

## Next merge

**Derive prefilter skip soundness from the actual staging computation.** For arbitrary input and every reachable staged execution, prove that when its computed flag selects the skip path, the raw noncharacter scan would find nothing requiring refusal. Today `Execution.ofCall` admits a carry supplied by the runtime. Tie that carry to the pinned source computation and show that the resulting execution relation covers every permitted call. Use the lemma to remove `prefilter` from the public theorem's premises. Check the resulting theorem type for an equivalent assumption hidden in a record or reachability predicate. [Execution model](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Execution.lean#L139) · [Prefilter obligation](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Observe.lean#L38)

## Remaining proof work

1. **String scanning.** For every reachable opening position, derive the branch the source takes. A delimited scan yields the required span evidence. An unterminated scan yields the corresponding refusal. Use this branch theorem to replace the universally quantified `clean` premise. [Span obligation](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Body/Basic.lean#L46)
2. **Public status and returned bytes.** Connect staging, dispatch and output to the same execution. Derive acceptance and each refusal, including limits, BOM, invalid UTF-8, malformed syntax and policy refusal. Account for fallback reachability. On success prove a write invariant over arbitrary record indices, then derive the final count, ordered words and extent from the returned allocation. Reuse the packed-token inverse. [Public obligations](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L201) · [Packed-token inverse](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Entry.lean#L421)
3. **Publish the two model-level corollaries for the public entry.** Check termination and coverage for every permitted input and execution. Inspect the final theorem types and transitive axiom reports. State the trusted stock-Zig compiler, ABI and resource assumptions explicitly. Derive parser decisions and output contents from source semantics. Keep differential testing as evidence for semantic fidelity.

For each proof merge, identify the universal lemma, the public obligation it discharges or weakens, and the remaining hypotheses. Keep the lone quote and quoted raw U+FDD0 as regressions for the two refuted premises. The existing `true` tape fixture checks a particular layout. All three are useful diagnostics. The proof milestones above quantify over inputs, positions or record indices. [Audit witnesses](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L227)

## Reproduce the audit

At the source revision `cd76e296c3b45c115dda032909c658ef3205b368` (in this tree), build the tracked audit module:

```sh
nix develop --offline -c lake build Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample
```

Lean checked `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. Each reported exactly `[propext, Classical.choice, Quot.sound]`.

## Performance evidence to carry forward

V2 measured candidate `69712c88…`, built from `87e66e1`. Its recorded pre-timing differential was **45/45**, its output equality gate was **28/28**, and its median elapsed-time ratios were **1.003073×** end to end against the C route and **0.948489×** for the Zig walk against the C walk. At `cd76e29` the verifier reproduced the recorded aggregates, rejected all 25 mutations and accepted the no-op. The audit took no fresh timings. If the repair changes the release executable's hash, rerun the differential and timings on that executable before attributing these results to it. [Performance record](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
