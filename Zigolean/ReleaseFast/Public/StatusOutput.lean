/-
# Produced-execution status and returned bytes

For the pinned call's produced execution at an input, the public status word is
the producer's status at that same execution: nonzero on the early refusal
branches and on a staged refusal, and zero exactly when the model accepts the
staged payload. A refusal replays the reference parser's `ParseError` verbatim;
on a reference success the returned object carries the `16 + 8 * count` extent
and the ordered packed records. The status, refusal, layout and output facts are
all read at `producedExecution`, derived from `ProducedPremises` and the single
writer/ABI premise `WriteObservation`. The composition of these facts into
`publicTargetAt` is left to the caller.
-/

import Zigolean.ReleaseFast.Public.Observe
import Zigolean.ReleaseFast.Body.ScanBranch

set_option autoImplicit false

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zigolean.ParserProof
open Zigolean.ParserProof.Core
open Zigolean.ParserProof.Agreement
open Zigolean.ParserProof.ReferenceFull
open Zigolean.ParserProof.ModelFull
open Zigolean.ParserProof.StringBytes
open Zigolean.Semantics.Model
open Zigolean.ReleaseFast.Staging
open Zigolean.ReleaseFast.Pin
open Zigolean.ReleaseFast.Body
open Zigolean.ReleaseFast.Boundary

namespace Zigolean.ReleaseFast.Public

noncomputable section

/-- The producer's public status word at an input, read from the same produced
execution the returned object comes from. Every non-success branch is nonzero;
the staged branch is zero exactly on model acceptance. -/
noncomputable def producedStatus (bs : ByteArray) : Nat :=
  match (producedExecution bs).staging with
  | .adapterInputTooLong _ => 2
  | .byteOrderMark => 1
  | .badUtf8 _ => 1
  | .staged st => if h : ModelAccepts st then 0 else 1
  | _ => 1

/-- The record words the produced object carries: the staged walk's tape on model
acceptance, and none otherwise. -/
noncomputable def producedRecords (bs : ByteArray) : List Nat :=
  match (producedExecution bs).staging with
  | .staged st => if h : ModelAccepts st then (stagedWalk st).state.tape else []
  | _ => []

/-- The single remaining writer/ABI trust at `bs`: the object's status word is
`producedStatus`, a zero status sizes the object at one eight-byte record per
`producedRecords` entry, and record `i` is the writer's `UInt64.ofNat` of the
`i`-th entry. This is `BoundaryItem.writerContract` /
`ExternalAssumption.abiObjectLayout`. -/
structure WriteObservation (bs : ByteArray) : Prop where
  status : (readWord (nativeObject bs) 0 &&& 0xFF).toNat = producedStatus bs
  extent : producedStatus bs = 0 →
    (nativeObject bs).size = 16 + 8 * (producedRecords bs).length
  record : ∀ i, i < (producedRecords bs).length →
    readWord (nativeObject bs) (recordOffset i) =
      UInt64.ofNat ((producedRecords bs).getD i 0)

/-- The branch/refinement facts the public-theorem composition still supplies at
the produced execution: per-staged-body UTF-8 and no-unterminated-read (the
inputs to the derived clean fact), the prefilter-soundness slot, the scanning
arm's reference-to-model direction, and the bad-UTF-8 reference replay that no
general lemma proves. -/
structure ProducedPremises (bs : ByteArray) : Prop where
  utf8 : ∀ st, (producedExecution bs).staging = .staged st → StagedBodyUtf8 st
  term : ∀ st, (producedExecution bs).staging = .staged st →
    StagedNoUnterminatedRead st
  prefilter : ∀ st, (producedExecution bs).staging = .staged st →
    StagedPrefilterSound st
  polRefines : ∀ st, (producedExecution bs).staging = .staged st →
    st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default bs = .ok rt) → ModelAccepts st
  utf8Refuses : ∀ off, (producedExecution bs).staging = .badUtf8 off →
    ∃ err : ParseError, parseBytes Limits.default bs = .error err

/-- The produced execution is allocation-sufficient: both produced allocation
sites returned memory. -/
theorem producedExecution_sufficient (bs : ByteArray) :
    (producedExecution bs).AllocationSufficient := by
  change (producedRuntime bs).adapterAlloc = .sufficient ∧
    (producedRuntime bs).stagingAlloc = .sufficient
  exact producedRuntime_sites bs

private theorem not_adapterCheckPasses_of_gt {bs : ByteArray}
    (hlt : Limits.default.maxInput < bs.size) :
    ¬ adapterCheckPasses (adapterOf bs) := by
  intro hc
  have h1 : bs.size ≤ Limits.default.maxInput := by
    simpa [adapterCheckPasses, adapterOf, AdapterInput.n] using hc.1
  exact (Nat.not_le.mpr hlt) h1

private theorem producedStaging_adapterInputTooLong_of_gt {bs : ByteArray}
    (hlt : Limits.default.maxInput < bs.size) :
    (producedExecution bs).staging = .adapterInputTooLong (adapterOf bs).n := by
  rw [producedExecution_staging]
  exact stageOutcomeOf_adapterInputTooLong (rt := producedRuntime bs)
    (not_adapterCheckPasses_of_gt hlt)

private theorem producedStagedRun {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) :
    StageRun (adapterOf bs) (.staged st) := by
  rw [← hst]
  exact (producedExecution bs).stageRun

private theorem adapterPre_of_producedStaged {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) :
    AdapterPre (adapterOf bs) := by
  have hrun := producedStagedRun hst
  cases hrun with
  | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact adapterPre_adapterOf (by
        simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)

theorem producedEarlyStatus_ne {bs : ByteArray} (hW : WriteObservation bs) :
    (Limits.default.maxInput < bs.size →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    ((producedExecution bs).staging = .byteOrderMark →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    (∀ off, (producedExecution bs).staging = .badUtf8 off →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [hW.status]
    unfold producedStatus
    rw [producedStaging_adapterInputTooLong_of_gt hlt]
    simp
  · intro hb
    rw [hW.status]
    unfold producedStatus
    rw [hb]
    simp
  · intro off ho
    rw [hW.status]
    unfold producedStatus
    rw [ho]
    simp

theorem producedStagedStatus_iff {bs : ByteArray} (hW : WriteObservation bs)
    {st : Staged} (hst : (producedExecution bs).staging = .staged st) :
    ((readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 ↔ ModelAccepts st) := by
  rw [hW.status]
  unfold producedStatus
  rw [hst]
  by_cases h : ModelAccepts st <;> simp [h]

theorem producedExecution_outcomes (bs : ByteArray) :
    (producedExecution bs).staging ≠ .adapterCapGuard ∧
    (producedExecution bs).staging ≠ .adapterNoMemory ∧
    (producedExecution bs).staging ≠ .capacityFallback ∧
    (∀ off, (producedExecution bs).staging ≠ .stagingInputTooLong off) ∧
    (producedExecution bs).staging ≠ .allocOverflow ∧
    (producedExecution bs).staging ≠ .allocFail ∧
    (∀ off, (producedExecution bs).staging = .adapterInputTooLong off ↔
      off = (adapterOf bs).n ∧ Limits.default.maxInput < bs.size) := by
  have hsite := producedRuntime_sites bs
  have hrun : StageRun (adapterOf bs) (producedExecution bs).staging :=
    (producedExecution bs).stageRun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact adapter_cap_guard_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    rw [producedExecution_staging] at h
    exact stageOutcomeOf_ne_adapterNoMemory (a := adapterOf bs)
      (rt := producedRuntime bs) (by rw [hsite.1]; decide) h
  · intro h
    by_cases hlt : Limits.default.maxInput < bs.size
    · rw [producedStaging_adapterInputTooLong_of_gt hlt] at h
      cases h
    · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
      exact (staging_fallback_excluded (adapterPre_adapterOf hfit)) (h ▸ hrun)
  · intro off h
    exact staging_input_too_long_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    exact alloc_overflow_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    rw [producedExecution_staging] at h
    exact stageOutcomeOf_ne_allocFail (a := adapterOf bs)
      (rt := producedRuntime bs) (by rw [hsite.2]; decide) h
  · intro off
    constructor
    · intro h
      have hrun' : StageRun (adapterOf bs) (.adapterInputTooLong off) := h ▸ hrun
      cases hrun' with
      | adapterInputTooLong hg =>
          refine ⟨rfl, ?_⟩
          exact Nat.lt_of_not_le (by
            intro hle
            have h2 : (adapterOf bs).n ≤ Limits.default.maxInput := by
              simpa [adapterOf, AdapterInput.n] using hle
            exact hg ⟨h2, Nat.le_trans h2 inputBound_compatible⟩)
    · intro h
      obtain ⟨rfl, hlt⟩ := h
      exact producedStaging_adapterInputTooLong_of_gt hlt

theorem producedExecution_clean {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hutf8 : StagedBodyUtf8 st) (hterm : StagedNoUnterminatedRead st) :
    StagedBodyClean st := by
  exact stagedBodyClean_of_scanBranch (adapterPre_of_producedStaged hst)
    (producedStagedRun hst) hutf8 hterm

theorem producedStatusAgrees {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) : StatusAgreesAt bs (nativeObject bs) := by
  unfold StatusAgreesAt
  by_cases hlt : Limits.default.maxInput < bs.size
  · have hne : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 :=
      (producedEarlyStatus_ne hW).1 hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    constructor
    · intro h0
      exact absurd h0 hne
    · rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    have hacc := producedExecution_sufficient bs
    rcases (producedExecution bs).outcome_trichotomy hpre hacc with
      ⟨st, hst⟩ | hb | ⟨off, hoff⟩
    · have hstat := producedStagedStatus_iff hW hst
      have hrun := producedStagedRun hst
      have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
      constructor
      · intro h0
        have hma : ModelAccepts st := hstat.mp h0
        obtain ⟨rt, hp⟩ :=
          modelAccepts_refOk hpre hrun hclean (hP.prefilter st hst) hma
        refine ⟨rt, ?_⟩
        rw [docBytes_staged_eq hrun, bytesOf_adapterOf] at hp
        exact hp
      · rintro ⟨rt, hp⟩
        apply hstat.mpr
        by_cases hany : st.anyHi = true
        · exact hP.polRefines st hst hany ⟨rt, hp⟩
        · have hfalse : st.anyHi = false := by
            cases h : st.anyHi with
            | false => rfl
            | true => exact absurd h hany
          exact (modelAccepts_iff_refOk_skip hpre hrun hclean (hP.prefilter st hst)
            hfalse).mpr ⟨rt, by
              rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
              exact hp⟩
    · have hne := (producedEarlyStatus_ne hW).2.1 hb
      have hrun : StageRun (adapterOf bs) .byteOrderMark := by
        rw [← hb]
        exact (producedExecution bs).stageRun
      have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
        have h := byteOrderMark_refuses (a := adapterOf bs) hpre hrun
        rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
          simp [AdapterInput.n], bytesOf_adapterOf] at h
        exact h
      constructor
      · intro h0
        exact absurd h0 hne
      · rintro ⟨rt, hok⟩
        rw [hpar] at hok
        cases hok
    · have hne := (producedEarlyStatus_ne hW).2.2 off hoff
      obtain ⟨err, hpar⟩ := hP.utf8Refuses off hoff
      constructor
      · intro h0
        exact absurd h0 hne
      · rintro ⟨rt, hok⟩
        rw [hpar] at hok
        cases hok

theorem producedRefusalReplay {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) :
    ∀ err : ParseError, parseBytes Limits.default bs = .error err →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
        parseBytesNativeTape Limits.default bs = .error err := by
  intro err he
  have hstatus := producedStatusAgrees hW hP
  have hne : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
    intro h0
    exact absurd (hstatus.mp h0) (by
      rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok)
  refine ⟨hne, ?_⟩
  have hdec := decodeNativeOut_error_of_status (l := Limits.default) (input := bs)
    (out := nativeObject bs) (e := err) hne he
  simpa [parseBytesNativeTape, nativeObject] using hdec

theorem producedRefusal_overLimit {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) (hlt : Limits.default.maxInput < bs.size) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error .inputTooLong ∧
        parseBytesNativeTape Limits.default bs = .error .inputTooLong := by
  have he : parseBytes Limits.default bs = .error .inputTooLong :=
    parseRef_inputTooLong Limits.default bs (by simpa using hlt)
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hW hP .inputTooLong he
  exact ⟨hne, he, hnat⟩

theorem producedRefusal_byteOrderMark {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs)
    (hb : (producedExecution bs).staging = .byteOrderMark) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error (.invalid .byteOrderMark) ∧
        parseBytesNativeTape Limits.default bs = .error (.invalid .byteOrderMark) := by
  have hrun : StageRun (adapterOf bs) .byteOrderMark := by
    rw [← hb]
    exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    cases hrun with
    | byteOrderMark h1 h2 h3 h4 h5 =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
    have h := byteOrderMark_refuses (a := adapterOf bs) hpre hrun
    rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
      simp [AdapterInput.n], bytesOf_adapterOf] at h
    exact h
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hW hP (.invalid .byteOrderMark) hpar
  exact ⟨hne, hpar, hnat⟩

theorem producedRefusal_badUtf8 {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {off : Nat}
    (ho : (producedExecution bs).staging = .badUtf8 off) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ err : ParseError,
        parseBytes Limits.default bs = .error err ∧
          parseBytesNativeTape Limits.default bs = .error err := by
  obtain ⟨err, hpar⟩ := hP.utf8Refuses off ho
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hW hP err hpar
  exact ⟨hne, err, hpar, hnat⟩

theorem producedRefusal_staged {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hnacc : ¬ ModelAccepts st) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ err : ParseError,
        parseBytes Limits.default bs = .error err ∧
          parseBytesNativeTape Limits.default bs = .error err := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
  have hstat := producedStagedStatus_iff hW hst
  have hne : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
    intro h0
    exact hnacc (hstat.mp h0)
  have hnr : ¬ ∃ rt : Tape, parseBytes Limits.default bs = .ok rt := by
    rintro ⟨rt, hok⟩
    by_cases hany : st.anyHi = true
    · exact hnacc (hP.polRefines st hst hany ⟨rt, hok⟩)
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      have hok' : ∃ rt : Tape,
          parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt :=
        ⟨rt, by rw [docBytes_staged_eq hrun, bytesOf_adapterOf]; exact hok⟩
      exact hnacc ((modelAccepts_iff_refOk_skip hpre hrun hclean
        (hP.prefilter st hst) hfalse).mpr hok')
  have herr : ∃ err : ParseError, parseBytes Limits.default bs = .error err := by
    cases hp : parseBytes Limits.default bs with
    | ok rt => exact absurd ⟨rt, hp⟩ hnr
    | error e => exact ⟨e, rfl⟩
  obtain ⟨err, he⟩ := herr
  obtain ⟨-, hnat⟩ := producedRefusalReplay hW hP err he
  exact ⟨hne, err, he, hnat⟩

private theorem packedToken_lt_two_pow_64 (t : Token)
    (hb : t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
    packedToken t < 2 ^ 64 := by
  obtain ⟨hs, hp⟩ := hb
  cases t with
  | punct p s =>
      cases p <;> exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | null s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | bool b s => cases b <;> exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | number s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | string s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp

private theorem packedTokens_getD_lt {l : List Token}
    (hb : ∀ t ∈ l, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30)
    {i : Nat} (hi : i < l.length) :
    (packedTokens l).getD i 0 < 2 ^ 64 := by
  have hget : (packedTokens l).getD i 0 = packedToken (l.get ⟨i, hi⟩) := by
    rw [packedTokens, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  rw [hget]
  exact packedToken_lt_two_pow_64 _ (hb _ (List.getElem_mem hi))

private theorem range_getD_map (l : List Nat) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      have hcomp : List.map ((fun i => (a :: t).getD i 0) ∘ Nat.succ)
          (List.range t.length) = List.map (fun i => t.getD i 0) (List.range t.length) := by
        apply List.map_congr_left
        intro i _
        rfl
      rw [hcomp, ih]
      rfl

private theorem producedWalkSuccess {bs : ByteArray} (hP : ProducedPremises bs)
    {st : Staged} (hst : (producedExecution bs).staging = .staged st)
    (hacc : ModelAccepts st) :
    ∃ rt : Tape, parseBytes Limits.default bs = .ok rt ∧
      (stagedWalk st).state.tape = packedTokens rt.tokens ∧
      (stagedWalk st).state.count = rt.tokens.length ∧ PublicSuccess st rt := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) := by
    by_cases hany : st.anyHi = true
    · intro k hk hcarry hquote
      rcases stagedBody_step_split hclean hk hcarry hquote with hag | hrefuse
      · exact hag.2
      · exact absurd hrefuse (hacc.2 k hk hcarry hquote)
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      exact bodyOracle_of_stagedBodySafe
        (stagedBodySafe_of_stagedBodyClean hclean
          (stagedBodyNoNoncharacter_of_skip (hP.prefilter st hst) hfalse))
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hwalk : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .ok := by
    simpa [stagedWalk] using hacc.1
  obtain ⟨tape, hparse, htape, hcount, herror, hrefusal, hframe⟩ :=
    scored_accept_tape hsc hbody hwalk
  have hparse' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .ok tape := by
    simpa [stagedEntryInput, stagedBase] using hparse
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  obtain ⟨rt, hrefDoc⟩ :=
    modelAccepts_refOk hpre hrun hclean (hP.prefilter st hst) hacc
  have hrt : tape = rt := by
    rw [hrefDoc] at hparse'
    injection hparse' with h
    exact h.symm
  have href : parseBytes Limits.default bs = .ok rt := by
    rw [← hdoc]
    exact hrefDoc
  have htapeEq : (stagedWalk st).state.tape =
      (stagedState st).tape ++ packedTokens rt.tokens := by
    simpa [stagedWalk, hrt] using htape
  have hwalkTape : (stagedWalk st).state.tape = packedTokens rt.tokens := by
    rw [htapeEq]
    rfl
  have hwalkCount : (stagedWalk st).state.count = rt.tokens.length := by
    simpa [stagedWalk, hrt] using hcount
  have hpub : PublicSuccess st rt :=
    { tapeEq := htapeEq
      countEq := hwalkCount
      errorEq := by simpa [stagedWalk] using herror
      refusalEq := by simpa [stagedWalk] using hrefusal
      frameEq := by simpa [stagedWalk] using hframe }
  exact ⟨rt, href, hwalkTape, hwalkCount, hpub⟩

theorem producedRefusal_invalid_skip {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hany : st.anyHi = false) (hinv : (stagedWalk st).res = .invalid) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ e : Reject,
        parseBytes Limits.default bs = .error (.invalid e) ∧
          parseBytesNativeTape Limits.default bs = .error (.invalid e) := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) :=
    bodyOracle_of_stagedBodySafe
      (stagedBodySafe_of_stagedBodyClean hclean
        (stagedBodyNoNoncharacter_of_skip (hP.prefilter st hst) hany))
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hinv' : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .invalid := by
    simpa [stagedWalk] using hinv
  obtain ⟨e, he⟩ := (scored_reject_class hsc hbody).1 hinv'
  have he' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .error (.invalid e) := by
    simpa [stagedEntryInput, stagedBase] using he
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  have hbs : parseBytes Limits.default bs = .error (.invalid e) := by
    rw [← hdoc]
    exact he'
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hW hP (.invalid e) hbs
  exact ⟨hne, e, hbs, hnat⟩

theorem producedRefusal_limit_skip {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hany : st.anyHi = false) (hlim : (stagedWalk st).res = .limit) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error .depthExceeded ∧
        parseBytesNativeTape Limits.default bs = .error .depthExceeded := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) :=
    bodyOracle_of_stagedBodySafe
      (stagedBodySafe_of_stagedBodyClean hclean
        (stagedBodyNoNoncharacter_of_skip (hP.prefilter st hst) hany))
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hlim' : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .limit := by
    simpa [stagedWalk] using hlim
  have he := (scored_reject_class hsc hbody).2.1 hlim'
  have he' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .error .depthExceeded := by
    simpa [stagedEntryInput, stagedBase] using he
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  have hbs : parseBytes Limits.default bs = .error .depthExceeded := by
    rw [← hdoc]
    exact he'
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hW hP .depthExceeded hbs
  exact ⟨hne, hbs, hnat⟩

theorem producedSuccess_layout {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hacc : ModelAccepts st) :
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape ∧
      (∀ i, i < (stagedWalk st).state.count →
        (producedExecution bs).record i =
          (stagedWalk st).state.tape.getD i 0) := by
  obtain ⟨rt, href, hwalkTape, hwalkCount, -⟩ := producedWalkSuccess hP hst hacc
  have hstatus : producedStatus bs = 0 := by
    unfold producedStatus
    rw [hst]
    exact dif_pos hacc
  have hrecords : producedRecords bs = (stagedWalk st).state.tape := by
    unfold producedRecords
    rw [hst]
    exact dif_pos hacc
  have hcountTape : (stagedWalk st).state.count =
      (stagedWalk st).state.tape.length := by
    rw [hwalkCount, hwalkTape]
    simp [packedTokens]
  have hextent : (producedExecution bs).extent =
      16 + 8 * (stagedWalk st).state.count := by
    rw [Execution.extent_eq_call]
    change (nativeObject bs).size = 16 + 8 * (stagedWalk st).state.count
    rw [hW.extent hstatus, hrecords, ← hcountTape]
  have hpoint : ∀ i, i < (stagedWalk st).state.count →
      (producedExecution bs).record i = (stagedWalk st).state.tape.getD i 0 := by
    intro i hi
    have hiLen : i < (producedRecords bs).length := by
      rw [hrecords, ← hcountTape]
      exact hi
    have hword := hW.record i hiLen
    have hgetD : (producedRecords bs).getD i 0 =
        (stagedWalk st).state.tape.getD i 0 := by
      rw [hrecords]
    have hlt : (stagedWalk st).state.tape.getD i 0 < 2 ^ 64 := by
      rw [hwalkTape]
      have hiT : i < rt.tokens.length := by
        rw [← hwalkCount]
        exact hi
      exact packedTokens_getD_lt (tape_spans_bounded href) hiT
    rw [Execution.record_eq_call]
    change (readWord (nativeObject bs) (recordOffset i)).toNat =
      (stagedWalk st).state.tape.getD i 0
    rw [hword, hgetD]
    exact UInt64.toNat_ofNat_of_lt' hlt
  have hrecordsEq : (producedExecution bs).records (stagedWalk st).state.count =
      (stagedWalk st).state.tape := by
    rw [Execution.records_eq_call]
    change (List.range (stagedWalk st).state.count).map
        (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
      (stagedWalk st).state.tape
    have hcongr : (List.range (stagedWalk st).state.count).map
          (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
        (List.range (stagedWalk st).state.count).map
          (fun i => (stagedWalk st).state.tape.getD i 0) := by
      apply List.map_congr_left
      intro i hi
      change (producedExecution bs).record i =
        (stagedWalk st).state.tape.getD i 0
      exact hpoint i (List.mem_range.mp hi)
    rw [hcongr, hcountTape]
    exact range_getD_map (stagedWalk st).state.tape
  exact ⟨hextent, hrecordsEq, hpoint⟩

theorem producedNativeTapeOutput {bs : ByteArray} (hW : WriteObservation bs)
    (hP : ProducedPremises bs) {rt : Tape}
    (href : parseBytes Limits.default bs = .ok rt) :
    NativeTapeOutput (nativeObject bs) rt := by
  by_cases hlt : Limits.default.maxInput < bs.size
  · have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    rw [he] at href
    cases href
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    have haccAlloc := producedExecution_sufficient bs
    rcases (producedExecution bs).outcome_trichotomy hpre haccAlloc with
      ⟨st, hst⟩ | hb | ⟨off, hoff⟩
    · have hrun := producedStagedRun hst
      have hclean := producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
      have hacc : ModelAccepts st := by
        by_cases hany : st.anyHi = true
        · exact hP.polRefines st hst hany ⟨rt, href⟩
        · have hfalse : st.anyHi = false := by
            cases h : st.anyHi with
            | false => rfl
            | true => exact absurd h hany
          exact (modelAccepts_iff_refOk_skip hpre hrun hclean
            (hP.prefilter st hst) hfalse).mpr ⟨rt, by
              rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
              exact href⟩
      obtain ⟨rt', href', hwalkTape, hwalkCount, hpub⟩ :=
        producedWalkSuccess hP hst hacc
      have hrt : rt' = rt := by
        rw [href] at href'
        injection href' with h
        exact h.symm
      subst rt'
      have hlay := producedSuccess_layout hW hP hst hacc
      have hext : (nativeObject bs).size =
          16 + 8 * (stagedWalk st).state.count := by
        have h := hlay.1
        rw [Execution.extent_eq_call] at h
        change (nativeObject bs).size = 16 + 8 * (stagedWalk st).state.count at h
        exact h
      have hpack : (List.range (stagedWalk st).state.count).map
          (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
            (stagedWalk st).state.tape := by
        have h := hlay.2.1
        rw [Execution.records_eq_call] at h
        simpa [producedExecution, Execution.ofCall] using h
      have hw : NativeWalkOutput (nativeObject bs) st rt :=
        nativeWalkOutput_of_layout hext hpack hwalkCount hwalkTape
          (tape_spans_bounded href)
      exact nativeTapeOutput_of_walk hpub hw
    · have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
        have h := byteOrderMark_refuses (a := adapterOf bs) hpre
          (by rw [← hb]; exact (producedExecution bs).stageRun)
        rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
          simp [AdapterInput.n], bytesOf_adapterOf] at h
        exact h
      rw [hpar] at href
      cases href
    · obtain ⟨err, hpar⟩ := hP.utf8Refuses off hoff
      rw [hpar] at href
      cases href

structure ProducedStatusOutput (bs : ByteArray) : Prop where
  status : StatusAgreesAt bs (nativeObject bs)
  early : (Limits.default.maxInput < bs.size →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    ((producedExecution bs).staging = .byteOrderMark →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    (∀ off, (producedExecution bs).staging = .badUtf8 off →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0)
  staged : ∀ st, (producedExecution bs).staging = .staged st →
    ((readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 ↔ ModelAccepts st)
  outcomes : (producedExecution bs).staging ≠ .adapterCapGuard ∧
    (producedExecution bs).staging ≠ .adapterNoMemory ∧
    (producedExecution bs).staging ≠ .capacityFallback ∧
    (∀ off, (producedExecution bs).staging ≠ .stagingInputTooLong off) ∧
    (producedExecution bs).staging ≠ .allocOverflow ∧
    (producedExecution bs).staging ≠ .allocFail ∧
    (∀ off, (producedExecution bs).staging = .adapterInputTooLong off ↔
      off = (adapterOf bs).n ∧ Limits.default.maxInput < bs.size)
  replay : ∀ err : ParseError, parseBytes Limits.default bs = .error err →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytesNativeTape Limits.default bs = .error err
  clean : ∀ st, (producedExecution bs).staging = .staged st → StagedBodyClean st
  layout : ∀ st, (producedExecution bs).staging = .staged st →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 →
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape
  write : ∀ st, (producedExecution bs).staging = .staged st → ModelAccepts st →
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape ∧
      (∀ i, i < (stagedWalk st).state.count →
        (producedExecution bs).record i = (stagedWalk st).state.tape.getD i 0)
  output : ∀ rt : Tape, parseBytes Limits.default bs = .ok rt →
    NativeTapeOutput (nativeObject bs) rt

theorem producedStatusOutput (bs : ByteArray) (hW : WriteObservation bs)
    (hP : ProducedPremises bs) : ProducedStatusOutput bs := by
  refine
    { status := producedStatusAgrees hW hP
      early := producedEarlyStatus_ne hW
      staged := fun st hst => producedStagedStatus_iff hW hst
      outcomes := producedExecution_outcomes bs
      replay := fun err he => producedRefusalReplay hW hP err he
      clean := fun st hst =>
        producedExecution_clean hst (hP.utf8 st hst) (hP.term st hst)
      layout := ?_
      write := ?_
      output := fun rt href => producedNativeTapeOutput hW hP href }
  · intro st hst hzero
    have hacc : ModelAccepts st := (producedStagedStatus_iff hW hst).mp hzero
    exact ⟨(producedSuccess_layout hW hP hst hacc).1,
      (producedSuccess_layout hW hP hst hacc).2.1⟩
  · intro st hst hacc
    exact producedSuccess_layout hW hP hst hacc

#check producedStatus
#check producedRecords
#check WriteObservation
#check ProducedPremises
#check producedExecution_sufficient
#check producedEarlyStatus_ne
#check producedStagedStatus_iff
#check producedExecution_outcomes
#check producedExecution_clean
#check producedStatusAgrees
#check producedRefusalReplay
#check producedRefusal_overLimit
#check producedRefusal_byteOrderMark
#check producedRefusal_badUtf8
#check producedRefusal_staged
#check producedRefusal_invalid_skip
#check producedRefusal_limit_skip
#check producedSuccess_layout
#check producedNativeTapeOutput
#check ProducedStatusOutput
#check producedStatusOutput

#print axioms producedExecution_sufficient
#print axioms producedEarlyStatus_ne
#print axioms producedStagedStatus_iff
#print axioms producedExecution_outcomes
#print axioms producedExecution_clean
#print axioms producedStatusAgrees
#print axioms producedRefusalReplay
#print axioms producedRefusal_overLimit
#print axioms producedRefusal_byteOrderMark
#print axioms producedRefusal_badUtf8
#print axioms producedRefusal_staged
#print axioms producedRefusal_invalid_skip
#print axioms producedRefusal_limit_skip
#print axioms producedSuccess_layout
#print axioms producedNativeTapeOutput
#print axioms producedStatusOutput

end

end Zigolean.ReleaseFast.Public
