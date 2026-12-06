/-
# The repaired public target under the per-execution trust boundary

For every permitted execution — an execution whose adapter and staging
allocations both succeeded — the public target holds at its input once the
nine per-execution facts of the compiled producer are supplied: the status
word agrees with the reference's decision, a refusal replays the reference's
`ParseError`, the scanning arm refines the model, and a reference success
carries the packed object's `16 + 8 * count` extent and ordered records. The
nine facts are separate hypotheses; the stock-Zig, FFI, ABI and helper trust is
recorded separately by reusing the safety boundary and pin assumption
registers. `publicTarget` and `allocationSufficientTarget` are both proved
conditional on the nine universal hypotheses; neither is proved
unconditionally, and `repairedTargetStatus` records that scope.
-/

import Zigolean.ReleaseFast.Public.Observe
import Zigolean.ReleaseFast.Safety.Boundary

set_option autoImplicit false

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zigolean.ParserProof
open Zigolean.ParserProof.Core
open Zigolean.ParserProof.Agreement
open Zigolean.ParserProof.ReferenceFull
open Zigolean.ParserProof.Provenance
open Zigolean.ParserProof.Stage1
open Zigolean.ParserProof.ModelFull
open Zigolean.ParserProof.StringBytes
open Zigolean.Semantics.Model
open Zigolean.ReleaseFast.Staging
open Zigolean.ReleaseFast.Pin
open Zigolean.ReleaseFast.Body
open Zigolean.ReleaseFast.Boundary
open Zigolean.ReleaseFast.Safety

namespace Zigolean.ReleaseFast.Public

inductive ExecutionFactsField where
  | overLimit
  | bomStatus
  | utf8Status
  | utf8Refuses
  | stagedStatus
  | clean
  | prefilter
  | layout
  | polRefines
deriving Repr, DecidableEq

def ExecutionFactsField.statement : ExecutionFactsField → String
  | .overLimit => "an input above the default limit has a nonzero producer status word"
  | .bomStatus => "the byte-order-mark staging branch has a nonzero producer status word"
  | .utf8Status => "the bad-UTF-8 staging branch has a nonzero producer status word"
  | .utf8Refuses => "the bad-UTF-8 staging branch's reference parse is refused"
  | .stagedStatus => "on a staged outcome the status word is zero exactly when the compiled model accepts"
  | .clean => "the staged walk body is clean"
  | .prefilter => "the staged walk's noncharacter prefilter is sound"
  | .layout => "on a zero status the object is the header plus one record per walk word, in walk order"
  | .polRefines => "on the scanning arm a reference success is a model acceptance"

def ExecutionFactsField.assumption : ExecutionFactsField → ExternalAssumption
  | .overLimit => .abiObjectLayout
  | .bomStatus => .abiObjectLayout
  | .utf8Status => .abiObjectLayout
  | .utf8Refuses => .adapterRefusalReplay
  | .stagedStatus => .nativeDecisionAgreement
  | .clean => .externContracts
  | .prefilter => .externContracts
  | .layout => .abiObjectLayout
  | .polRefines => .nativeDecisionAgreement

def executionFactFields : List ExecutionFactsField :=
  [.overLimit, .bomStatus, .utf8Status, .utf8Refuses, .stagedStatus,
   .clean, .prefilter, .layout, .polRefines]

theorem executionFactFields_complete (f : ExecutionFactsField) :
    f ∈ executionFactFields := by
  cases f <;> decide

set_option maxRecDepth 1000000 in
theorem executionFactFields_named :
    executionFactFields.all (fun f => decide (f.statement ≠ "")) = true := by
  decide

theorem executionFactFields_pinned :
    executionFactFields.all
      (fun f => decide (f.assumption ∈ externalAssumptions)) = true := by
  decide

def trustBoundaryItems : List BoundaryItem :=
  [.externBodyTrust, .cMemoryAbiFidelity, .stockZigTranscription, .noFallback,
   .writerContract]

structure TrustBoundary : Prop where
  items : trustBoundaryItems = boundaryItems
  itemsComplete : ∀ b : BoundaryItem, b ∈ trustBoundaryItems
  itemsNamed : trustBoundaryItems.all
    (fun b => decide (b.statement ≠ "")) = true
  itemsPinned : trustBoundaryItems.all
    (fun b => decide (b.r1Assumption ∈ externalAssumptions)) = true
  factsPinned : executionFactFields.all
    (fun f => decide (f.assumption ∈ externalAssumptions)) = true
  pinAssumptionsNamed : externalAssumptions.all
    (fun a => decide (a.statement ≠ "")) = true

theorem trustBoundary : TrustBoundary := by
  refine ⟨rfl, ?_, ?_, ?_, executionFactFields_pinned, externalAssumptions_named⟩
  · intro b
    cases b <;> decide
  · rw [List.all_eq_true]
    intro b _
    exact decide_eq_true (boundaryItem_explicit b).2
  · rw [List.all_eq_true]
    intro b _
    exact decide_eq_true (boundaryItem_r1 b)

theorem publicTargetAt_of_status_output {bs : ByteArray}
    (hstatus : NativeStatusAgrees bs)
    (houtput : ∀ (rt : Tape), parseBytes Limits.default bs = .ok rt →
      NativeTapeOutput (nativeObject bs) rt) :
    publicTargetAt bs := by
  unfold publicTargetAt
  refine ⟨?_, ?_⟩
  · intro _
    refine ⟨nativeOk_iff_refOk hstatus, ?_,
      fun e => nativeRefuses_iff_refRefuses hstatus⟩
    intro t hok
    have hrok : refOk bs := (nativeOk_iff_refOk hstatus).mp ⟨t, hok⟩
    unfold refOk at hrok
    obtain ⟨rt, href⟩ := hrok
    have hproj := nativeSuccess_of_entry (bs := bs) (t := t) (rt := rt) hok href
      (houtput rt href)
    exact ⟨rt, href, hproj.1, hproj.2.1, hproj.2.2.1, hproj.2.2.2.1,
      hproj.2.2.2.2⟩
  · intro hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    have hs : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
      intro h0
      obtain ⟨rt, hok⟩ := hstatus.mp h0
      rw [he] at hok
      cases hok
    exact ⟨decodeNativeOut_error_of_status hs he, he⟩

theorem publicTargetAt_of_executionFacts (e : Execution)
    (hAlloc : e.AllocationSufficient)
    (overLimit : Limits.default.maxInput < e.input.size → e.status ≠ 0)
    (bomStatus : e.staging = .byteOrderMark → e.status ≠ 0)
    (utf8Status : ∀ off, e.staging = .badUtf8 off → e.status ≠ 0)
    (utf8Refuses : ∀ off, e.staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default e.input = .error err)
    (stagedStatus : ∀ st, e.staging = .staged st →
      (e.status = 0 ↔ ModelAccepts st))
    (clean : ∀ st, e.staging = .staged st → StagedBodyClean st)
    (prefilter : ∀ st, e.staging = .staged st → StagedPrefilterSound st)
    (layout : ∀ st, e.staging = .staged st → e.status = 0 →
      e.extent = 16 + 8 * (stagedWalk st).state.count ∧
        e.records (stagedWalk st).state.count = (stagedWalk st).state.tape)
    (polRefines : ∀ st, e.staging = .staged st → st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default e.input = .ok rt) → ModelAccepts st) :
    publicTargetAt e.input := by
  have F : ExecutionFacts e :=
    ⟨overLimit, bomStatus, utf8Status, utf8Refuses, stagedStatus, clean, prefilter,
      layout, polRefines⟩
  refine publicTargetAt_of_status_output (e.nativeStatusAgrees F hAlloc) ?_
  intro rt href
  have h := e.nativeTapeOutput F hAlloc href
  rw [e.returnedEq] at h
  exact h

theorem allocationSufficientTarget_of_executionFacts
    (overLimit : ∀ e : Execution,
      Limits.default.maxInput < e.input.size → e.status ≠ 0)
    (bomStatus : ∀ e : Execution, e.staging = .byteOrderMark → e.status ≠ 0)
    (utf8Status : ∀ e : Execution, ∀ off,
      e.staging = .badUtf8 off → e.status ≠ 0)
    (utf8Refuses : ∀ e : Execution, ∀ off, e.staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default e.input = .error err)
    (stagedStatus : ∀ e : Execution, ∀ st, e.staging = .staged st →
      (e.status = 0 ↔ ModelAccepts st))
    (clean : ∀ e : Execution, ∀ st, e.staging = .staged st →
      StagedBodyClean st)
    (prefilter : ∀ e : Execution, ∀ st, e.staging = .staged st →
      StagedPrefilterSound st)
    (layout : ∀ e : Execution, ∀ st, e.staging = .staged st → e.status = 0 →
      e.extent = 16 + 8 * (stagedWalk st).state.count ∧
        e.records (stagedWalk st).state.count = (stagedWalk st).state.tape)
    (polRefines : ∀ e : Execution, ∀ st, e.staging = .staged st →
      st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default e.input = .ok rt) → ModelAccepts st) :
    allocationSufficientTarget := by
  intro e hAlloc
  exact publicTargetAt_of_executionFacts e hAlloc
    (overLimit e) (bomStatus e) (utf8Status e) (utf8Refuses e)
    (stagedStatus e) (clean e) (prefilter e) (layout e) (polRefines e)

theorem publicTarget_of_executionFacts
    (overLimit : ∀ e : Execution,
      Limits.default.maxInput < e.input.size → e.status ≠ 0)
    (bomStatus : ∀ e : Execution, e.staging = .byteOrderMark → e.status ≠ 0)
    (utf8Status : ∀ e : Execution, ∀ off,
      e.staging = .badUtf8 off → e.status ≠ 0)
    (utf8Refuses : ∀ e : Execution, ∀ off, e.staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default e.input = .error err)
    (stagedStatus : ∀ e : Execution, ∀ st, e.staging = .staged st →
      (e.status = 0 ↔ ModelAccepts st))
    (clean : ∀ e : Execution, ∀ st, e.staging = .staged st →
      StagedBodyClean st)
    (prefilter : ∀ e : Execution, ∀ st, e.staging = .staged st →
      StagedPrefilterSound st)
    (layout : ∀ e : Execution, ∀ st, e.staging = .staged st → e.status = 0 →
      e.extent = 16 + 8 * (stagedWalk st).state.count ∧
        e.records (stagedWalk st).state.count = (stagedWalk st).state.tape)
    (polRefines : ∀ e : Execution, ∀ st, e.staging = .staged st →
      st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default e.input = .ok rt) → ModelAccepts st) :
    publicTarget := by
  exact allocationSufficientTarget_iff_publicTarget.mp
    (allocationSufficientTarget_of_executionFacts
      overLimit bomStatus utf8Status utf8Refuses stagedStatus clean prefilter layout
      polRefines)

theorem witness_executionFacts :
    ExecutionFacts (Execution.ofCall emptyBytes exhaustedRuntime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    have hsize : emptyBytes.size = 0 := by with_unfolding_all decide
    have hlt' : Limits.default.maxInput < emptyBytes.size := hlt
    rw [hsize] at hlt'
    exact absurd hlt' (by omega)
  · intro h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro off h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro off h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h _
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h _ _
    rw [empty_exhausted_nomem] at h
    cases h

theorem witness_agreement :
    StatusAgreesAt adapterTrueBytes adapterOutTrue ∧
      (∀ (rt : Tape), parseBytes Limits.default adapterTrueBytes = .ok rt →
        NativeTapeOutput adapterOutTrue rt) := by
  refine ⟨statusAgrees_witness, ?_⟩
  intro rt href
  rw [stTrue_ref_true] at href
  cases href
  exact nativeOutput_witness

theorem witness_families :
    ExecutionFacts (Execution.ofCall emptyBytes exhaustedRuntime) ∧
      StatusAgreesAt adapterTrueBytes adapterOutTrue ∧
      NativeTapeOutput adapterOutTrue adapterReferenceTrue ∧
      (Execution.ofCall emptyBytes sufficientRuntime).AllocationSufficient := by
  exact ⟨witness_executionFacts, witness_agreement.1, nativeOutput_witness,
    empty_sufficient_staged_and_sufficient.1⟩

def repairedTargetStatus : String :=
  "publicTarget and allocationSufficientTarget are proved conditional on the nine universal per-execution fact hypotheses; no unconditional correctness is claimed"

#print axioms ExecutionFactsField
#print axioms ExecutionFactsField.statement
#print axioms ExecutionFactsField.assumption
#print axioms executionFactFields
#print axioms executionFactFields_complete
#print axioms executionFactFields_named
#print axioms executionFactFields_pinned
#print axioms trustBoundaryItems
#print axioms TrustBoundary
#print axioms trustBoundary
#print axioms publicTargetAt_of_status_output
#print axioms publicTargetAt_of_executionFacts
#print axioms allocationSufficientTarget_of_executionFacts
#print axioms publicTarget_of_executionFacts
#print axioms witness_executionFacts
#print axioms witness_agreement
#print axioms witness_families
#print axioms repairedTargetStatus

end Zigolean.ReleaseFast.Public
