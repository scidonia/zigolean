# Zigolean handoff — repair the public JSON correctness theorem

**6 December 2026 · `dag/zigolean-subset` · `0d968cd` · Lean 4.35.0**

**Release decision.** The measured Zig executable passed the public-entry performance gate. Hold the claim that the released parser is proved correct on all inputs. Lean checks both `publicTarget_of_bridge : NativeEntryBridge → publicTarget` and `noNativeEntryBridge : ¬ NativeEntryBridge` at this revision. The implication is vacuous. The counterexample concerns the specification of execution and gives no evidence of a wrong answer from the executable. [Public theorem](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Public/Entry.lean#L854) · [Release record](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Release/RELEASE.md)

## Why the bridge fails

For an empty byte array, both the input-length guard and the capacity guard pass. Given those two facts, `StageRun.adapterNoMemory` constructs a permitted allocation-failure outcome. But `NativeEntryBridge.noAlloc` excludes allocation failure for **every** outcome admitted by `StageRun` on those same bytes. Instantiating it with that constructor gives `False`. Even a machine with ample memory has this problem in the model. The bridge's `run` field supplies an existential witness, while `noAlloc` and the other outcome-dependent fields quantify independently over possible runs. [Staging constructors](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Staging/Run.lean#L153) · [Bridge fields](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Public/Entry.lean#L264)

## Implementation order

1. **Make one execution the subject of the theorem.** Model the pinned public call with its input, runtime state, allocator outcomes, staging outcome and returned object. Prove that this execution induces a `StageRun` and that the observed bytes come from the same call. Thread that execution through staging, dispatch, status and layout. An existential that can choose whichever model outcome agrees with the reference would repeat the underlying mistake.
2. **State the allocator contract.** For the existing JSON agreement target, the shortest repair is to state sufficient allocation as a runtime precondition and derive exclusion of both allocation-failure branches for executions satisfying it. Keep allocation failure representable on other executions. If the intended API guarantees a result under exhaustion, specify its observable resource-failure behavior and prove that branch separately. Record the chosen scope in the public theorem and README.
3. **Prove the two observations on the pinned implementation.** For status, derive the over-limit exit, early BOM and UTF-8 refusals, fallback reachability, and agreement on the policy and ordinary walk paths. Cover raw noncharacters and the exact public `ParseError` on replay. For success, derive the returned object's extent of `16 + 8 * count` and its ordered words from the actual writes. Reuse the existing packed-token inverse for decoding. Carry the staging, bounds, termination and memory-frame obligations through this composition. [Current bridge obligations](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Public/Entry.lean#L264) · [Packed-token inverse](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Public/Entry.lean#L421)
4. **Close the public theorem under the agreed trust boundary.** Trust stock Zig compilation relative to the modeled source semantics and retain differential tests for semantic fidelity. State any FFI, allocator, helper and runtime assumptions individually. Derive parser-specific status agreement, policy refinement and output-word equality from the implementation. Construct the repaired bridge, or apply the equivalent execution theorem directly, for every input in the stated runtime domain. Publish the theorem type, its explicit hypotheses and its transitive axiom report.

**First merge criterion.** On empty input, exhibit one resource-sufficient execution and derive its reference refusal. Also exhibit an allocation-failure execution admitted by the staging model. Show in Lean which execution the success-of-allocation premise applies to. Then carry one accepting call through to its returned records. These witnesses check that the new statement is usable. The release gate is the quantified theorem covering all permitted executions, with progress and termination under its stated conditions.

## Evidence to retain

| Evidence at the audited revisions | Result |
|---|---|
| Measured V2 candidate | SHA-256 `69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2`, built from `87e66e1` |
| Pre-timing differential and output equality | 45/45 agreements, then 28/28 byte-identical comparisons |
| Median time relative to the C route | 1.003073× end to end. In-process Zig walk relative to C walk was 0.948489× |
| Verifier controls | 25/25 mutations rejected on the intended field. No-op accepted |
| Zigolean V3 public proof | 14,614 locally authored JSON proof-body lines plus 6,401 reused from Lean-LLVM, totaling 21,015 lines in 1,151 named proofs |
| Lean-LLVM public proof at `8ccd7db` | 27,351 JSON proof-body lines in 1,459 named proofs, 1.30× the current Zigolean total |

The proof count follows declarations actually referenced by each public theorem and counts each named JSON proof body once. V3 now uses parser acceptance and tape-agreement proofs. The earlier 5.27× comparison measured the older conditional wrapper. The benchmark verifier and controls were rerun during the audit. Timings come from the recorded candidate. If the executable hash changes, repeat the differential, output-equality check and timings on the executable intended for release. [Benchmark record](https://github.com/scidonia/zigolean/blob/0d968cd/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md) · [Lean-LLVM comparison theorem](https://github.com/scidonia/lean-llvm/blob/8ccd7db/LeanLLVM/JSON/Refinement/JsonTapeNativeIR.lean#L317)

## Reproduce the blocker

At `0d968cd`, build `Zigolean.ReleaseFast.Public.Entry`, save the following as `NativeEntryBridgeCounterexample.lean`, and run `lake env lean NativeEntryBridgeCounterexample.lean` in the project environment.

```lean
import Zigolean.ReleaseFast.Public.Entry

open Zigolean.ReleaseFast.Public Zigolean.ReleaseFast.Staging

/-- At Zigolean revision 0d968cd, the allocation failure that the staging
relation permits on empty input contradicts the bridge's universal noAlloc field. -/
theorem noNativeEntryBridge : ¬ NativeEntryBridge := by
  intro b
  let bs : ByteArray := ByteArray.empty
  have n0 : (adapterOf bs).n = 0 := by
    simp [adapterOf, AdapterInput.n, bs]
  have guards : adapterCheckPasses (adapterOf bs) := by
    unfold adapterCheckPasses
    rw [n0]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have capacity : capGuardPasses (adapterOf bs) := by
    change (adapterOf bs).n ≤ _
    rw [n0]
    exact Nat.zero_le _
  have run : StageRun (adapterOf bs) .adapterNoMemory := .adapterNoMemory guards capacity
  exact (b.noAlloc bs .adapterNoMemory run).1 rfl

#print axioms noNativeEntryBridge
```

Lean reports `[propext, Quot.sound]` for this theorem. The full audit includes the dependency trace and verifier logs.
