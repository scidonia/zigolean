/-
# Public JSON entry composition under a reduced premise bundle

For every input `bs`, the produced execution's staging is one of the four
reachable outcomes and, on the staged one, the modeled walk terminates with the
step bound, run existence and fuel adequacy (`producedExecution_terminates`);
soundness and bounded completeness at the default limits are composed from the
produced execution's staging facts and the reference parser's correctness
theorems. The instrumented walk terminates at every produced staged outcome with
no premise
(`producedWalk_terminates`); a native refusal is the reference's own
`ParseError` (`produced_native_refuses`); a native success decodes to a
`ValidDocument` over the caller's bytes (`produced_native_sound`); and every
valid document within the default input, depth and token limits is accepted and
decodes to itself (`produced_native_complete`). Those facts also discharge the
eight per-execution premises of the existing public target theorem
(`producedExecutionFacts_of_releasePremises`); the status and output
derivations yield `publicTargetAt bs` (`publicTargetAt_of_releasePremises`).

Termination of the compiled entry is not a theorem here: `parseBytesNativeTape`
calls the `opaque` `nativeTapeRun`, whose body is the pinned C adapter, so its
progress is the pin's stock-compiler obligation
(`ExternalAssumption.zigCompilerFidelity`), not a kernel-reduced fact. What the
kernel checks is the modeled produced execution (`producedExecution_terminates`).

The hypothesis is the reduced bundle `ReleasePremises bs`. It retains the
writer/ABI observation `write` and four residual mathematical facts: the
per-body UTF-8 form of the staging gate (`utf8`), the absence of an
unterminated read (`term`), the scanning arm's reference-success-to-model-
acceptance direction (`polRefines`), and the bad-UTF-8 refusal replay
(`utf8Refuses`). The staged prefilter-soundness slot is not a premise: it is a
theorem at every produced staging, so `ReleasePremises.toProducedPremises`
fills it from `producedExecution_prefilterSound`.

The trust rows the bundle still consumes are the writer/ABI object layout
(`write`, the `writerContract`/`abiObjectLayout` register row: the producer is
`opaque`, so no equation about its returned bytes is a kernel reduction), the
policy scan's refinement of the model (`polRefines`), and the agreement between
the staging `utf8Ok` gate and the reference scanner's `.badUTF8` refusal
(`utf8Refuses`). The `utf8` and `term` fields are unproved mathematical
obligations, not compiler-trust rows.

The bundle is conditional per input and is not universal. At `loneQuoteBytes`,
the one-byte document holding only an opening quote, the produced staged
payload takes the derived span branch's unterminated arm: `loneQuote_not_term`
refutes `term` there, and `loneQuote_not_releasePremises` therefore refutes
`ReleasePremises loneQuoteBytes`. No `∀ bs, ReleasePremises bs → …` form and no
unconditional `publicTarget` corollary is stated. The mathematical content of
the bundle is nevertheless inhabited at `emptyBytes`
(`releasePremises_residual_holds_at_empty`), the writer row excepted.
-/

import Zigolean.ReleaseFast.Public.Repaired
import Zigolean.ReleaseFast.Public.StatusOutput
import Zigolean.ReleaseFast.Public.Walk
import Zigolean.ReleaseFast.Public.Output
import Zigolean.ReleaseFast.Public.Entry
import Zigolean.ReleaseFast.Public.Execution
import Zigolean.ReleaseFast.Boundary.Defs
import Zigolean.ReleaseFast.Body.Basic
import Zigolean.ReleaseFast.Body.ScanBranch
import Zigolean.ReleaseFast.Staging.Entry
import Zigolean.ReleaseFast.Pin.Entry
import Zigolean.ParserProof.Safety.Entry
import Zigolean.ParserProof.Agreement.ContractEntry
import Zigolean.ParserProof.ReferenceFull.FuelAdequacy
import LeanLLVM.JSON.Correct
import LeanLLVM.JSON.ParseNative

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
open Zigolean.ParserProof.Safety
open Zigolean.Semantics.Model
open Zigolean.ReleaseFast.Staging
open Zigolean.ReleaseFast.Pin
open Zigolean.ReleaseFast.Body
open Zigolean.ReleaseFast.Boundary

namespace Zigolean.ReleaseFast.Public

noncomputable section

/-- The reduced premise bundle at one input: the writer/ABI observation, the
per-body UTF-8 form, the absence of an unterminated read, the scanning arm's
reference-to-model direction, and bad-UTF-8 refusal replay. Staged prefilter
soundness and the status/output, layout and clean facts are derived, not
carried. -/
structure ReleasePremises (bs : ByteArray) : Prop where
  write : WriteObservation bs
  utf8 : ∀ st, (producedExecution bs).staging = .staged st → StagedBodyUtf8 st
  term : ∀ st, (producedExecution bs).staging = .staged st →
    StagedNoUnterminatedRead st
  polRefines : ∀ st, (producedExecution bs).staging = .staged st → st.anyHi = true →
    (∃ rt : Tape, parseBytes Limits.default bs = .ok rt) → ModelAccepts st
  utf8Refuses : ∀ off, (producedExecution bs).staging = .badUtf8 off →
    ∃ err : ParseError, parseBytes Limits.default bs = .error err

/-- The bundle discharges the produced premises, with staged prefilter
soundness derived at every produced staging rather than assumed. -/
theorem ReleasePremises.toProducedPremises {bs : ByteArray}
    (h : ReleasePremises bs) : ProducedPremises bs := by
  exact
    { utf8 := h.utf8
      term := h.term
      prefilter := producedExecution_prefilterSound bs h.utf8
      polRefines := h.polRefines
      utf8Refuses := h.utf8Refuses }

/-- At every produced staged outcome the instrumented walk performs at most
`2 * st.n + 6` steps, its run exists, and the shipped full walk is the
fuel-bounded walk at the pinned fuel and at every larger fuel. -/
theorem producedWalk_terminates (bs : ByteArray) :
    ∀ st, (producedExecution bs).staging = .staged st →
      (walkM (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st)).steps ≤ 2 * st.n + 6 ∧
      (∃ s' r, walkRun (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st) = some (s', r)) ∧
      (∀ m, stagedWalk st =
        walkFuel (2 * (st.n + 9) + 4 + m)
          (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st)) := by
  intro st hst
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]
    exact (producedExecution bs).stageRun
  have hfit : bs.size ≤ Limits.default.maxInput := by
    by_cases hlt : Limits.default.maxInput < bs.size
    · rcases producedExecution_outcomes bs with ⟨_, _, _, _, _, _, hsev⟩
      have hstg := (hsev (adapterOf bs).n).mpr ⟨rfl, hlt⟩
      rw [hstg] at hst
      cases hst
    · exact Nat.le_of_not_gt hlt
  have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
  have hpre' : walkContract.pre
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) :=
    ⟨staged_phasePre hpre hrun, rfl, rfl, rfl, rfl⟩
  obtain ⟨hsteps, hrunex⟩ := walk_terminates hpre'
  refine ⟨?_, hrunex, fun m => walkAdmitted_fuel hrun m⟩
  simpa [stagedEntryInput, stagedBase] using hsteps

/-- The produced execution is total: its staging is one of the four reachable
outcomes, and on the staged outcome the instrumented walk terminates with the
step bound, the run existence and the fuel equation. -/
theorem producedExecution_terminates (bs : ByteArray) :
    (∃ off, (producedExecution bs).staging = .adapterInputTooLong off) ∨
      (producedExecution bs).staging = .byteOrderMark ∨
      (∃ off, (producedExecution bs).staging = .badUtf8 off) ∨
      (∃ st, (producedExecution bs).staging = .staged st ∧
        (walkM (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st)).steps ≤ 2 * st.n + 6 ∧
        (∃ s' r, walkRun (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st) = some (s', r)) ∧
        (∀ m, stagedWalk st =
          walkFuel (2 * (st.n + 9) + 4 + m)
            (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st))) := by
  rcases producedExecution_outcomes bs with
    ⟨hcap, hnomem, hfall, hstaging, hover, hfail, -⟩
  cases h : (producedExecution bs).staging with
  | adapterInputTooLong off => exact Or.inl ⟨off, rfl⟩
  | adapterCapGuard => exact absurd h hcap
  | adapterNoMemory => exact absurd h hnomem
  | capacityFallback => exact absurd h hfall
  | stagingInputTooLong off => exact absurd h (hstaging off)
  | byteOrderMark => exact Or.inr (Or.inl rfl)
  | badUtf8 off => exact Or.inr (Or.inr (Or.inl ⟨off, rfl⟩))
  | allocOverflow => exact absurd h hover
  | allocFail => exact absurd h hfail
  | staged st =>
      obtain ⟨hsteps, hrunex, hfuel⟩ := producedWalk_terminates bs st h
      exact Or.inr (Or.inr (Or.inr ⟨st, rfl, hsteps, hrunex, hfuel⟩))

/-- The bundle derives the whole status/output record at the produced
execution. -/
theorem producedStatusOutput_of_releasePremises (bs : ByteArray)
    (h : ReleasePremises bs) : ProducedStatusOutput bs := by
  exact producedStatusOutput bs h.write h.toProducedPremises

/-- Refusal soundness: a native refusal reports the reference parser's own
`ParseError` for the same bytes. -/
theorem produced_native_refuses {bs : ByteArray} (h : ReleasePremises bs)
    {e : ParseError}
    (hbad : parseBytesNativeTape Limits.default bs = .error e) :
    parseBytes Limits.default bs = .error e := by
  have hP := h.toProducedPremises
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees h.write hP
  have hdec : decodeNativeOut Limits.default bs (nativeObject bs) = .error e := by
    simpa [parseBytesNativeTape, nativeObject] using hbad
  have hreff := (decodeRefuses_iff_refRefuses (bs := bs) (out := nativeObject bs)
    (e := e) hstatus).mp hdec
  simpa [refRefuses] using hreff

/-- Soundness: a successful native tape carries the caller's input and the
produced object, its records are the reference's ordered tokens with the
`16 + 8 * count` extent, and it decodes to a value the accepted language
assigns to the input. -/
theorem produced_native_sound {bs : ByteArray} (h : ReleasePremises bs) {t : NativeTape}
    (hok : parseBytesNativeTape Limits.default bs = .ok t) :
    ∃ rt v, parseBytes Limits.default bs = .ok rt ∧
      t.input = bs ∧ t.buffer = (producedExecution bs).returned ∧
      t.tokens = rt.tokens ∧ t.count = rt.tokens.length ∧
      t.buffer.size = 16 + 8 * t.count ∧
      decodeTape { input := t.input, tokens := t.tokens } = some v ∧
      ValidDocument bs v := by
  have hP := h.toProducedPremises
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees h.write hP
  have hok' : decodeNativeOut Limits.default bs (nativeObject bs) = .ok t := by
    simpa [parseBytesNativeTape, nativeObject] using hok
  obtain ⟨hzero, ht⟩ := decodeNativeOut_ok_decompose hok'
  obtain ⟨rt, href⟩ := hstatus.mp hzero
  have hout : NativeTapeOutput (nativeObject bs) rt :=
    producedNativeTapeOutput h.write hP href
  obtain ⟨hrin, htin, htok, hcnt, hext⟩ := nativeSuccess_of_entry hok href hout
  obtain ⟨v, hdec, -, hvalid⟩ := decodeTape_correct Limits.default bs rt href
  have hbuf : t.buffer = nativeObject bs := by rw [ht]
  have htapes : ({ input := t.input, tokens := t.tokens } : Tape) = rt := by
    have h1 : t.input = rt.input := by rw [htin, hrin]
    have h2 : t.tokens = rt.tokens := htok
    rw [h1, h2]
  refine ⟨rt, v, href, htin, ?_, htok, hcnt, hext, ?_, hvalid⟩
  · rw [hbuf, producedExecution_returned]
  · rw [htapes]
    exact hdec

/-- Bounded completeness: every valid document within the default input, depth
and token limits is accepted and decodes to itself. -/
theorem produced_native_complete {bs : ByteArray} (h : ReleasePremises bs)
    {v : LeanLLVM.JSON.Value} (hvalid : ValidDocument bs v)
    (hinput : bs.size ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : NativeTape, parseBytesNativeTape Limits.default bs = .ok t ∧
      t.input = bs ∧ t.buffer = (producedExecution bs).returned ∧
      decodeTape { input := t.input, tokens := t.tokens } = some v := by
  have hP := h.toProducedPremises
  obtain ⟨rt, href, hrin, hdec⟩ := parseRef_complete Limits.default bs v hvalid
    (by simpa [ByteString.length_eq_size] using hinput) hdepth htokens
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees h.write hP
  have hzero : (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 :=
    hstatus.mpr ⟨rt, href⟩
  have hok : parseBytesNativeTape Limits.default bs =
      .ok { input := bs, buffer := nativeObject bs,
            count := ((nativeObject bs).size - 16) / 8 } := by
    simpa [parseBytesNativeTape, nativeObject] using
      (decodeNativeOut_ok_of_status (l := Limits.default) (input := bs)
        (out := nativeObject bs) hzero)
  have hout : NativeTapeOutput (nativeObject bs) rt :=
    producedNativeTapeOutput h.write hP href
  obtain ⟨-, htin, htok, -, -⟩ := nativeSuccess_of_entry hok href hout
  let nt : NativeTape := { input := bs, buffer := nativeObject bs,
                           count := ((nativeObject bs).size - 16) / 8 }
  have hok' : parseBytesNativeTape Limits.default bs = .ok nt := hok
  refine ⟨nt, hok', rfl, ?_, ?_⟩
  · exact (producedExecution_returned bs).symm
  · have h1 : nt.input = bs := rfl
    have h2 : nt.tokens = rt.tokens := htok
    rw [h1, h2]
    have htapeeq : ({ input := bs, tokens := rt.tokens } : Tape) = rt := by
      rw [← hrin]
    rw [htapeeq]
    exact hdec

/-- The bundle derives the eight per-execution facts the existing public target
theorem takes at the produced execution. -/
theorem producedExecutionFacts_of_releasePremises (bs : ByteArray)
    (h : ReleasePremises bs) :
    (Limits.default.maxInput < (producedExecution bs).input.size →
        (producedExecution bs).status ≠ 0) ∧
      ((producedExecution bs).staging = .byteOrderMark →
        (producedExecution bs).status ≠ 0) ∧
      (∀ off, (producedExecution bs).staging = .badUtf8 off →
        (producedExecution bs).status ≠ 0) ∧
      (∀ off, (producedExecution bs).staging = .badUtf8 off →
        ∃ err : ParseError,
          parseBytes Limits.default (producedExecution bs).input = .error err) ∧
      (∀ st, (producedExecution bs).staging = .staged st →
        ((producedExecution bs).status = 0 ↔ ModelAccepts st)) ∧
      (∀ st, (producedExecution bs).staging = .staged st → StagedBodyClean st) ∧
      (∀ st, (producedExecution bs).staging = .staged st →
        (producedExecution bs).status = 0 →
        (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
          (producedExecution bs).records (stagedWalk st).state.count =
            (stagedWalk st).state.tape) ∧
      (∀ st, (producedExecution bs).staging = .staged st → st.anyHi = true →
        (∃ rt : Tape,
          parseBytes Limits.default (producedExecution bs).input = .ok rt) →
          ModelAccepts st) := by
  have hP := h.toProducedPremises
  have PSO := producedStatusOutput bs h.write hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [Execution.status_eq_call]
    exact PSO.early.1 hlt
  · intro hb
    rw [Execution.status_eq_call]
    exact PSO.early.2.1 hb
  · intro off ho
    rw [Execution.status_eq_call]
    exact PSO.early.2.2 off ho
  · intro off ho
    exact hP.utf8Refuses off ho
  · intro st hst
    rw [Execution.status_eq_call]
    exact PSO.staged st hst
  · intro st hst
    exact PSO.clean st hst
  · intro st hst h0
    rw [Execution.status_eq_call] at h0
    exact PSO.layout st hst h0
  · intro st hst hany href
    exact h.polRefines st hst hany href

/-- The per-input public target under the reduced bundle. -/
theorem publicTargetAt_of_releasePremises (bs : ByteArray) (h : ReleasePremises bs) :
    publicTargetAt bs := by
  exact publicTargetAt_of_status_output
    (producedStatusAgrees h.write h.toProducedPremises)
    (fun _ href => producedNativeTapeOutput h.write h.toProducedPremises href)

/-- The produced staging at the empty input is the empty staged payload. -/
private theorem producedEmpty_staged :
    (producedExecution emptyBytes).staging =
      .staged (stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes)) := by
  change stageOutcomeOf (adapterOf emptyBytes) (producedRuntime emptyBytes) =
    StageOutcome.staged (stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes))
  exact stageOutcomeOf_staged empty_adapterCheck empty_capGuard (by decide)
    empty_fallback empty_stagingCheck empty_bom empty_allocPasses (by decide) empty_utf8

/-- A staged produced outcome at the empty input is that staged payload. -/
private theorem stagedOf_empty_eq {st : Staged}
    (h : (producedExecution emptyBytes).staging = .staged st) :
    st = stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes) := by
  rw [producedEmpty_staged] at h
  cases h
  rfl

/-- The four non-`write` fields of the bundle hold at the empty input. -/
theorem releasePremises_residual_holds_at_empty :
    (∀ st, (producedExecution emptyBytes).staging = .staged st → StagedBodyUtf8 st) ∧
      (∀ st, (producedExecution emptyBytes).staging = .staged st →
        StagedNoUnterminatedRead st) ∧
      (∀ st, (producedExecution emptyBytes).staging = .staged st → st.anyHi = true →
        (∃ rt : Tape, parseBytes Limits.default emptyBytes = .ok rt) → ModelAccepts st) ∧
      (∀ off, (producedExecution emptyBytes).staging = .badUtf8 off →
        ∃ err : ParseError, parseBytes Limits.default emptyBytes = .error err) := by
  have hdocEmpty : (adapterOf emptyBytes).data.take (adapterOf emptyBytes).n = [] := by
    simp [adapterOf, emptyBytes]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hst
    have hstEq : st = stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes) :=
      stagedOf_empty_eq hst
    subst st
    intro k hk hcarry hquote
    exfalso
    simp only [stagedOf] at hquote
    rw [hdocEmpty] at hquote
    simp at hquote
  · intro st hst
    have hstEq : st = stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes) :=
      stagedOf_empty_eq hst
    subst st
    intro k hk hcarry hquote
    exfalso
    simp only [stagedOf] at hquote
    rw [hdocEmpty] at hquote
    simp at hquote
  · intro st hst hany href
    have hstEq : st = stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes) :=
      stagedOf_empty_eq hst
    subst st
    exfalso
    have hany' :
        (stagedOf (adapterOf emptyBytes) (producedRuntime emptyBytes)).anyHi = false := by
      simp [stagedOf, adapterOf, emptyBytes, asciiDocument]
    rw [hany'] at hany
    cases hany
  · intro off hoff
    rw [producedEmpty_staged] at hoff
    cases hoff

/-- The lone-quote input refutes the no-unterminated-read residual. -/
theorem loneQuote_not_term : ¬ StagedNoUnterminatedRead loneQuoteStaged := by
  intro hterm
  have hrun : StageRun (adapterOf loneQuoteBytes) (.staged loneQuoteStaged) := by
    have h := (producedExecution loneQuoteBytes).stageRun
    rwa [loneQuote_staged] at h
  have hpre : AdapterPre (adapterOf loneQuoteBytes) := by
    apply adapterPre_adapterOf
    with_unfolding_all decide
  obtain ⟨-, hep, heplen, -⟩ := stagedBodyFields hpre hrun
  have hs := staged_fields hrun
  have hn : loneQuoteStaged.n = 1 := by
    rw [hs.nEq]
    simp [adapterOf, loneQuoteBytes, AdapterInput.n]
  have hdoc : loneQuoteStaged.doc = [0x22] := by
    rw [hs.docEq]
    simp [adapterOf, loneQuoteBytes, AdapterInput.n]
  obtain ⟨hq0, hc1, -, -⟩ := singleQuote_branch_unterminated hpre hrun hn hdoc
  have hk : 0 < loneQuoteStaged.ep.length := by
    rw [heplen, hn]
    omega
  have hcarry : (Zigolean.ParserProof.Stage1.alignCarry
      (Zigolean.ParserProof.Stage1.docU8 loneQuoteStaged.doc loneQuoteStaged.n)
      (StagedBodyQuote loneQuoteStaged 0)).inside = false := by
    rw [hq0, hdoc, hn]
    with_unfolding_all decide
  have hquote : loneQuoteStaged.doc.getD (StagedBodyQuote loneQuoteStaged 0) 0 = 0x22 := by
    rw [hq0, hdoc]
    rfl
  exact (hterm 0 hk hcarry hquote) hc1

/-- The lone-quote input is outside the bundle: the antecedent of the composed
target theorem is unsatisfiable there. -/
theorem loneQuote_not_releasePremises : ¬ ReleasePremises loneQuoteBytes := by
  intro h
  exact loneQuote_not_term (h.term loneQuoteStaged loneQuote_staged)

#print axioms ReleasePremises
#print axioms ReleasePremises.toProducedPremises
#print axioms producedWalk_terminates
#print axioms producedExecution_terminates
#print axioms producedStatusOutput_of_releasePremises
#print axioms produced_native_refuses
#print axioms produced_native_sound
#print axioms produced_native_complete
#print axioms producedExecutionFacts_of_releasePremises
#print axioms publicTargetAt_of_releasePremises
#print axioms releasePremises_residual_holds_at_empty
#print axioms loneQuote_not_term
#print axioms loneQuote_not_releasePremises

end

end Zigolean.ReleaseFast.Public
