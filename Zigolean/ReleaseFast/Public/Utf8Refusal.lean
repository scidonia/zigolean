import Zigolean.ReleaseFast.Public.Execution
import Zigolean.ReleaseFast.Boundary.Defs
import Zigolean.ReleaseFast.Boundary.Entry
import Zigolean.ReleaseFast.Staging.Branch
import Zigolean.ParserProof.ReferenceFull.Defs

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open Zigolean.ParserProof
open Zigolean.ParserProof.Core
open Zigolean.ParserProof.Agreement
open Zigolean.ParserProof.ReferenceFull
open Zigolean.ReleaseFast.Staging
open Zigolean.ReleaseFast.Boundary

namespace Zigolean.ReleaseFast.Public

noncomputable section

/-! ## The bad-UTF-8 refusal replay

The staging bad-UTF-8 branch reports the adapter's logical length, while the
reference reports an index inside the document. The produced execution induces
a staged run; the registered adapter-replay row then yields the reference
`parseBytes` refusal on the caller's exact bytes and its compiled public image. -/

/-- A staged run whose outcome is `.badUtf8 off` fixes `off` at the adapter's
logical length: the only constructor with that outcome concludes `.badUtf8 a.n`. -/
private theorem stageRun_badUtf8_off {a : AdapterInput} {off : Nat}
    (h : StageRun a (.badUtf8 off)) : off = a.n := by
  cases h
  rfl

/-- The produced bad-UTF-8 staging offset is the input size. -/
theorem badUtf8_offset_eq_inputSize {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    off = bs.size := by
  have hrun : StageRun (adapterOf bs) (.badUtf8 off) := by
    rw [← h]
    exact producedExecution_stageRun bs
  rw [stageRun_badUtf8_off hrun]
  simp [adapterOf, AdapterInput.n, ByteString.toList_length]

/-- The exact public refusal, with the `expose` image. The staging offset is the
input size; the exposed offset is existentially bound and not identified with
it (`AdapterReplay` makes no such identification). -/
theorem badUtf8_reference_refusal {bs : ByteArray}
    (expose : ParseError → Option LoadsError)
    (hreplay : AdapterReplay (adapterOf bs) expose) :
    ∀ off, (producedExecution bs).staging = .badUtf8 off →
      off = bs.size ∧
      ∃ e reason off',
        parseBytes Limits.default bs = .error (.invalid e) ∧
        expose (.invalid e) = some ⟨.invalid, reason, off'⟩ := by
  intro off hst
  have hoff := badUtf8_offset_eq_inputSize hst
  have hrun : StageRun (adapterOf bs) (.badUtf8 off) := by
    rw [← hst]
    exact producedExecution_stageRun bs
  obtain ⟨e, hparse, reason, off', hexp⟩ := hreplay off hrun
  rw [adapterOf_take_n bs, bytesOf_adapterOf bs] at hparse
  exact ⟨hoff, e, reason, off', hparse, hexp⟩

/-- The `utf8Refuses` slot shape, discharged from the adapter-replay row. -/
theorem utf8Refuses_of_adapterReplay {bs : ByteArray}
    (expose : ParseError → Option LoadsError)
    (hreplay : AdapterReplay (adapterOf bs) expose) :
    ∀ off, (producedExecution bs).staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default bs = .error err := by
  intro off hst
  obtain ⟨_, e, _, _, hparse, _⟩ :=
    badUtf8_reference_refusal expose hreplay off hst
  exact ⟨.invalid e, hparse⟩

/-- The malformed fixture: the reference refuses with `.invalid (.badUTF8 1)`,
the public map sends it through its `.invalid _` wildcard row to
`⟨.invalid, .unexpectedByte, 0⟩`, and the reference index `1` is interior to the
three-byte document. -/
theorem badUtf8_fixture_refusal :
    parseBytes Limits.default (bytesOf badUtf8Data) =
        .error (.invalid (.badUTF8 1)) ∧
      pinErrorFull aBadUtf8.data aBadUtf8.n (.invalid (.badUTF8 1)) =
        some ⟨.invalid, .unexpectedByte, 0⟩ ∧
      aBadUtf8.n = 3 ∧ 1 < aBadUtf8.n := by
  refine ⟨badUtf8_refuses, rfl, rfl, ?_⟩
  with_unfolding_all decide

#print axioms badUtf8_offset_eq_inputSize
#print axioms badUtf8_reference_refusal
#print axioms utf8Refuses_of_adapterReplay
#print axioms badUtf8_fixture_refusal

end

end Zigolean.ReleaseFast.Public
