# Zigolean JSON parser — North Star closure plan

**7 December 2026 · main at `77d18b0` · decision: hold the all-input correctness claim.**

The public theorem still takes `ReleasePremises bs`. Lean refutes that premise for a quoted raw U+FDD0. The modeled walk returns success and the policy body refuses. This identifies a defect in the proof model. The two commits since `ddf4d2e` updated documentation and release checks. The Lean theorem is unchanged. [Commit comparison](https://github.com/scidonia/zigolean/compare/ddf4d2e...77d18b0) · [Current theorem](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Composition.lean#L272) · [Counterexample](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Composition.lean#L451)

## Fix the target before assigning work

The reviewer owns the existing Lean proposition `Zigolean.ReleaseFast.Public.publicTarget`, its transitive definitions, the source pin and the agreed environmental assumptions. It expands to `∀ bs : ByteArray, publicTargetAt bs`. It covers acceptance, the returned tape and its exact extent, exact public refusal, and the over-limit case. The finished proof must yield, for the public entry at default limits:

- **Soundness.** Every successful tape carries the original bytes and decodes to a value satisfying `ValidDocument bs v`.
- **Bounded completeness.** Every such document within the input, depth and token limits succeeds and decodes to the same value.
- **Termination.** Every permitted resource-sufficient source execution returns. Tie the staged walk’s existing step bound to the policy-aware walk and the entry’s early exits, adapter, and reachable helpers. State separately how the trusted compiler and runtime transfer source termination to the release executable.

Keep compiler fidelity, ABI representation and sufficient resources explicit. The public extern is opaque in Lean. Give its realization assumption a precise type relating the native call to the pinned source execution. Parser acceptance, policy decisions, emitted records and agreement with the reference must follow from that source execution. A list of assumption names or an axiom report alone cannot express this distinction. [Public target](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Target.lean#L44) · [Current termination and model corollaries](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Composition.lean#L149)

## First merge — repair the walk and remove the false premise

**Escalation decision requested of the reviewer:** authorize a repair to the modeled policy arm. Keep the public target, `ValidDocument`, the raw-noncharacter policy, and the pinned parser fixed. The previous work on the byte prefilter, UTF-8 body slices and unterminated strings is reusable. [Skip-arm agreement](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/TermBranch.lean#L1360) · [Release record](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Release/RELEASE.md)

Trace the policy arm in the pinned source. At each body the walk actually reads, use the policy-aware step at the same point, with the same validation order, refusal propagation and early exit. Route status and tape production through this repaired walk. Reuse the proved skip path. Check which openings the existing `ModelAccepts` quantifies over before reusing it as an invariant. A proof about unreachable entries could recreate the same problem under another name.

**Typed assignment.** Once the reviewer pins the repaired source-walk definition, use the following target shape in the public proof namespace. Here `pinnedWalk` denotes that reviewed definition. The remaining symbols are existing project names. These are proposed obligations.

```lean
def WalkSound : Prop :=
  ∀ (bs : ByteArray) (st : Staged),
    (producedExecution bs).staging = .staged st →
    (pinnedWalk st).res = .ok → refOk bs

def PolicyWalkComplete : Prop :=
  ∀ (bs : ByteArray) (st : Staged),
    (producedExecution bs).staging = .staged st →
    st.anyHi = true → refOk bs → (pinnedWalk st).res = .ok
```

Assign `WalkSound` first. The parent status proof must consume it and drop `walkAccepts`. For the U+FDD0 regression, show that the repaired walk reaches the source refusal. Keep the old counterexample attached to the historical walk. Acceptance for the merge is the general proof plus its use by the parent.

## Close the other three rows

| Row | Work item | Evidence required at the parent |
| --- | --- | --- |
| `polRefines` | Inhabit `PolicyWalkComplete`. From reference acceptance, derive that every reached policy check succeeds. Preserve token order and count through accepted body steps, then combine with the existing skip-arm agreement. | The public status and success-output proofs consume agreement for both dispatch arms. Callers supply no policy-refinement premise. |
| `replay` | Prove for arbitrary `bs, off` that bad-UTF-8 staging implies reference refusal. Follow the actual adapter and public decoder to derive the observable error, including precedence and offset. Staging’s offset equals input size. The public diagnostic can use a different offset. | The refusal proof yields the same `ParseError` on both sides without a caller-supplied `AdapterReplay` witness. [Current replay dependency](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Utf8Refusal.lean#L49) |
| `image` | Relate the adapter allocation and writes in one source call to its returned bytes. Derive the status byte from the selected branch and emitted words from the repaired walk. Reuse the existing little-endian word, indexed read, extent and count lemmas. Connect this source result to the opaque extern through the agreed realization assumption. | For each reached native call the proof derives the image needed by its consumer. Callers supply no `NativeObjectImage bs`. Any new environment contract must still allow the parser itself to be wrong. [Image definition](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Write.lean#L157) · [Indexed read theorem](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Public/Write.lean#L502) |

The replay proof can proceed independently. Work on adapter memory and write invariants can also proceed now. Bind their final status and records to the repaired walk after its definition is pinned.

## Completion, evidence and escalation

1. Build the public agreement theorem under only the reviewed environmental boundary. Compose it with the existing reference proofs to publish public soundness and bounded completeness. Inspect the elaborated theorem types, definitions and transitive axiom reports for each public result. Check that the source execution exists for every permitted input and that the proof covers all permitted executions.
2. Keep the release executable identified by its hash. V2 recorded 28/28 byte-identical gate results and Zig/C elapsed-time ratios of 1.003073 end to end and 0.948489 for the walk on candidate `69712c88…`. If the executable changes, rerun the frozen differential and timings for the new hash. Report the proof pin and measured hash together. [V2 record](https://github.com/scidonia/zigolean/blob/77d18b0/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
3. For each assignment publish the Lean target, fixed definitions, permitted assumptions and consuming parent theorem. Accept a merge when Lean checks the proof at that type and the parent uses it. If blocked, record the smallest open goal. If there is a specific reason to suspect the type is false, pause that obligation and escalate immediately with the pin, witness or source discrepancy and premises checked. A formal refutation is decisive and may follow the initial escalation. Only the reviewer may revise an intermediate target. Changes to the North Star go to the project owner.

**Verification scope.** This plan was checked against the theorem declarations, counterexample and release record at `77d18b0`. No new Lean build, differential run or benchmark was performed for this assessment.
