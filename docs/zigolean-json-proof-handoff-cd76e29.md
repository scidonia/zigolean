# Zigolean handoff — close the public JSON parser proof

**6 December 2026 · `dag/zigolean-subset` · `cd76e29` · Lean 4.35.0**

**Release decision.** The performance gate passed. Hold the all-input correctness claim. The allocation repair successfully distinguishes resource-sufficient executions from exhausted ones. The new public theorem, `publicTarget_of_executionFacts`, still requires two universal statements that Lean refutes independently. Both counterexamples use a runtime with sufficient allocation. They establish defects in the proof assumptions and leave the observed behavior of the executable intact. [Public theorem](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L201) · [Allocation repair](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Alloc.lean#L77)

The canonical release decision reads: the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness.

> the three next obligations are the execution relation, the branch distinctions, and the status and output derivation

The refutations are kernel-checked in
`Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`, built as
`Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`:
`noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and
`noUniversalPrefilterEvenWithAllocation`. The conditional theorem is
`publicTarget_of_executionFacts` in
`Zigolean/ReleaseFast/Public/Repaired.lean`, with its allocation form
`allocationSufficientTarget_of_executionFacts` and per-execution form
`publicTargetAt_of_executionFacts`; `repairedTargetStatus` remains the
historical A6 scope string, superseded by the audit; the held-claim sentence in
this record is the release decision, not that constant's value. The earlier
bridge `NativeEntryBridge` is uninhabited (`noNativeEntryBridge`),
so `publicTarget_of_bridge` is vacuous; the failure is in the bridge
specification, not the executable.
The benchmark and the executable differential are unaffected.

## First merge: three calls through the same public entry

| Input | What the audit established | What the next proof must derive |
|---|---|---|
| A lone double quote, byte `22` in hex | Staging succeeds. At the opening quote, `clean` demands a closing position strictly inside the one-byte document. There is none. | Follow the unterminated-string branch to refusal and prove that the public error, including its offset, agrees with the reference. Require a closing position only on the branch that finds one. |
| Quoted raw U+FDD0, bytes `22 EF B7 90 22` | `sufficientRuntime` permits `noncharHi = false` on these bytes. The model skips the policy scan and requires absence of a noncharacter from a body that contains one. | Derive the carry from the pinned staging computation, follow the policy path, and prove that its refusal reaches the public caller. Prove skip-path soundness for every carry that computation can produce. |
| `true`, bytes `74 72 75 65` | The success witness proves agreement for the fixture buffer `adapterOutTrue`. The execution carrying the full `ExecutionFacts` witness is a separate, exhausted empty call. | For one resource-sufficient call on `true`, derive status zero and the returned object's 24-byte extent. Read its one ordered record from that object and prove it decodes to the reference token. |

The first two rows are kernel-checked counterexamples. The third is a missing positive proof. Use the same execution semantics for all three and retain the established allocator split. [Body-span requirement](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Body/Basic.lean#L46) · [Runtime and staging](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Execution.lean#L31) · [Current witnesses](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Repaired.lean#L227)

## Implementation order

1. **Tie staging observations and returned bytes to the same call.** Today `Execution.ofCall bs rt` takes a supplied runtime, computes staging from it, and sets the return value to `nativeObject bs`. Construct the runtime observations from the pinned source execution, or give an execution relation that proves which observations that call can produce. Establish existence and termination for each permitted input and runtime. An existential choice of a favorable trace would leave the other permitted executions uncovered. [Execution definition](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Execution.lean#L139)
2. **Prove the two branch distinctions.** For string scanning, derive either a delimited span or the appropriate refusal. For noncharacter filtering, prove the property of the carry on reachable states, including both scan and skip paths. Keep malformed JSON in the theorem's input domain. The counterexamples above should become regression cases for the new semantics. [Current obligations](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Observe.lean#L38)
3. **Prove status and output from execution.** Generalize the successful `true` call to arbitrary accepted documents. Relate each emitted word and the final count to the actual returned allocation, then reuse the existing packed-token inverse. For refusals, cover the input limit, BOM, invalid UTF-8, malformed syntax, policy and parser limits. Derive fallback unreachability wherever the build relies on it. Carry bounds and memory preservation through the writes. [Packed-token inverse](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Entry.lean#L421)
4. **Apply the public theorem and inspect its hypotheses.** The finish line is termination and reference agreement for every input at default limits on every permitted resource-sufficient execution. Success must give the reference tokens in order, the correct count, and exactly `16 + 8 * count` returned bytes. Refusal must give the same public `ParseError`. Keep compiler fidelity, ABI, runtime allocation and helper contracts explicit. Parser status, policy decisions and tape contents must follow from the source semantics. Publish the theorem type and transitive axiom report together. [Public specification](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Public/Target.lean#L44)

## Reproduce the audit

At the source revision `cd76e296c3b45c115dda032909c658ef3205b368` (in this tree), build the tracked audit module:

```sh
nix develop --offline -c lake build Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample
```

Lean checked `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`. Each reported exactly `[propext, Classical.choice, Quot.sound]`.

## Performance evidence to carry forward

V2 measured candidate `69712c88…`, built from `87e66e1`. Its recorded pre-timing differential was **45/45**, its output equality gate was **28/28**, and its median elapsed-time ratios were **1.003073×** end to end against the C route and **0.948489×** for the Zig walk against the C walk. At `cd76e29` the verifier reproduced the recorded aggregates, rejected all 25 mutations and accepted the no-op. The audit took no fresh timings. If the repair changes the release executable's hash, rerun the differential and timings on that executable before attributing these results to it. [Performance record](https://github.com/scidonia/zigolean/blob/cd76e29/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
