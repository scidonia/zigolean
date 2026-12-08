# Zigolean JSON North Star handoff

**7 December 2026 · main at `4beaa71850adcb46a34fb6428f733cacf2f3308d` · all-input release claim remains open.**

## What changed

Eight commits landed after `67743bd`. The repaired `pinnedWalk` now runs the policy-aware body step. `walkSound : WalkSound` proves that every successful produced walk implies reference acceptance. The quoted raw U+FDD0 regression now reaches refusal. Bad UTF-8 implies reference refusal by a general theorem, so the public caller no longer supplies replay. Reuse these results. [Changes since the last plan](https://github.com/scidonia/zigolean/compare/67743bd...4beaa71) · [Walk soundness](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/WalkEntailment.lean#L74) · [UTF-8 bridge](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/Utf8RefusalBridge.lean)

The public integration already exists. Its two inputs are a global native-object realization and scanning-arm completeness for arbitrary input. The first is a proposed trust boundary for the opaque extern. The second is the remaining mathematical proof. Once supplied, the theorem gives `publicTarget` on all byte arrays. The North Star also requires termination of each permitted resource-sufficient source execution and an explicit account of how that transfers to the executable. [Integration theorem](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/RealizationWiring.lean#L27) · [Termination theorem currently available](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/Composition.lean#L103)

## Assign these four work items now

| Owner | Deliverable | Dependency |
| --- | --- | --- |
| A · reference parser and entry geometry | On every reference-accepted document, identify the strict reference string starting at each guarded staged opening. Cover object keys and string values at arbitrary nesting. | Starts immediately. Shares only the opening byte offset and original input with B. |
| B · string scanner | Given a strict reference string at an opening byte offset, prove the reference body scanner succeeds there. Turn that into exclusion of `StagedBodyStepRefuses` at that entry. | Starts immediately on an arbitrary string. A supplies the string witness at integration. |
| C · adapter and extern | Audit the exact source-to-native equality in `NativeObjectRealization` against the pinned adapter, writer and release ABI. Classify precisely what the compiler/runtime trust covers and what still needs source-level proof. | Independent of A, B and D. No JSON policy lemma is needed. |
| D · execution and termination | Establish that the public termination claim covers the repaired `pinnedWalk`, including policy aborts, and that the source call returns on each reachable adapter exit with sufficient resources. | Independent of A and B. Coordinate the transfer to the compiled call with C. |

The integrator owns the public declarations. A and B can work in separate modules. C and D can review the existing definitions independently. With two workers, prioritize A and B for the mathematical result. With a third, give them C first, since an overly strong realization assumption would change what the release can claim.

## Critical path for A and B

The exact proposition to inhabit on this pin is:

```lean
∀ bs : ByteArray, RealizationPolicyRow bs
```

It expands to reference acceptance implying `ModelAccepts st` for every produced staged execution whose `anyHi` flag is true. The theorem named `ModelAccepts_pinned_ok` starts with `ModelAccepts st`. It can finish the repaired-walk argument after this obligation is proved. [Exact definition and consumer](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/RealizationWiring.lean#L27) · [Existing one-way implication](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/WalkComplete.lean#L1158)

**Reviewer-owned interface.** Use the following proposed type for A, in the public proof namespace with the existing JSON and staging names open. Have Lean elaborate it against the pin before dispatch. The endpoint `j` is the reference string’s end. B only needs the opening offset.

```lean
∀ (bs : ByteArray) (st : Staged) (k : Nat),
  (producedExecution bs).staging = .staged st →
  st.anyHi = true → refOk bs → StagedGuarded st k →
  ∃ (j : Nat) (cs : List Nat),
    StringAt .strict bs (StagedBodyQuote st k) j cs
```

**A** should start from a successful reference parse and its strict document derivation, then relate guarded entries to string occurrences. The quantifier in `ModelAccepts` ranges over every qualifying entry in the array. Proving a fact only for entries visited by an already-successful walk would make the completeness proof circular. Check escaped quotes, keys and padding against the existing entry geometry. [Guard definition](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/WalkRepair.lean#L245) · [Geometry lemmas](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/WalkGeometry.lean) · [Reference string relation](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Spec.lean#L381)

**B** has a short route worth checking before doing any Unicode arithmetic. The *last conjunct* of `StagedBodyStepRefuses st k` already contains a witness that `scanCharsEnd` on the staged document view returns an error at `StagedBodyQuote st k + 1` with initial count zero. Prove from `StringAt .strict bs q j cs` that this scan cannot return an error, then transport across equality of the staged view and the original bytes. This yields `¬ StagedBodyStepRefuses st k` given A’s witness. Check existing reference scanner lemmas before proving another induction. [Refusal definition](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Body/Split.lean#L64)

**Join A and B.** The resulting per-entry no-refusal theorem supplies the second conjunct of `ModelAccepts`. Feed the same theorem to `bodyOracle_of_spanScan`, together with the existing staged span, UTF-8 and prefilter facts. Apply the reference-to-walk direction of `scored_accepts_iff` to obtain the first conjunct. The skip-arm proof already shows this composition with the byte-view rewrites. Neither worker needs to reprove walk soundness, the byte prefilter or tape ordering. [ModelAccepts](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/Entry.lean#L84) · [Body oracle and existing composition](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/TermBranch.lean#L1319)

## What C and D must settle

**C — what does the executable theorem trust?** `NativeObjectRealization` states that for all inputs the bytes returned by the opaque call equal `sourceImage` for some header-remainder and offset functions. This fixes the status byte and ordered records. The existing read-back proofs already give extent and indexed word equality. Trace the source image to the allocation and writes of the *same* pinned call. If the agreed fidelity assumption supplies that final extern equality, publish it explicitly. If a link from actual source writes to `sourceImage` is missing, give it a Lean type and derive it or escalate it. The absence of `parseBytes` from the assumption alone cannot establish source fidelity. [Realization type](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/ImageRealization.lean#L124)

**D — which walk terminates?** The existing step-bound statement mentions `walkM`, `walkRun` and `stagedWalk`. The repaired walk is `walkG` with a policy-aware body and can abort where the historical walk succeeds. Trace both the ordinary and abort cases to termination of the source walk on every permitted input, including a justification of fuel adequacy wherever the model uses fuel. Record separately the source theorem, resource assumptions and transfer of progress through the trusted compiler/extern. Byte equality for a returned object alone does not establish that the call returns. [Existing bound](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/Composition.lean#L103) · [Repaired walk](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/WalkRepair.lean#L477)

## Merge and release

1. **First mathematical merge.** Add a closed proof of `∀ bs, RealizationPolicyRow bs`. Apply `publicTarget_of_realization_statement_of_policy` to it. The resulting theorem has type `NativeObjectRealization → publicTarget`. Publish it immediately with that exact scope. This merge needs A and B and can land while C and D finish.
2. **North Star sign-off.** Use the same proved policy row and realization to discharge the hypotheses of the existing public soundness, bounded completeness and exact-refusal corollaries. Publish their elaborated types and axiom reports alongside the source termination result and the reviewed trust boundary. Keep the public definitions fixed. The release claim covers `ValidDocument`, the default limits, the ordered tape and its exact extent on all permitted resource-sufficient calls. [Public corollaries](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Public/Composition.lean#L173)
3. **Executable evidence.** Match the release executable hash to the frozen V2 record. Candidate `69712c88…` recorded elapsed-time ratios of 1.003073 end to end and 0.948489 for the walk against C. If the hash changes, rerun the frozen differential and timings on the executable being released. [V2 record](https://github.com/scidonia/zigolean/blob/4beaa71/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)

**Escalation.** If an agent suspects an assigned type is false, pause that obligation and send the reviewer the exact statement, pin, suspected witness, checked hypotheses and blocked consumer. A checked refutation should land as evidence. Ordinary tactic failure calls for the smallest remaining goal. The reviewer owns any change to an intermediate type, and the project owner owns changes to the North Star. Independent work continues.

**Review scope.** The status above comes from the pinned declarations and proof bodies. The four assignments and A/B interface are proposed work. No new Lean build, differential run or timing run was performed for this handoff.
