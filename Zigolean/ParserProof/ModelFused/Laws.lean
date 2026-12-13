/-
# L2 target aliases

The fused parser's soundness, completeness, refusal, limit and reference laws.
This file instantiates the shared leaf and core contracts once, declares the 19
target aliases whose names are not already declared by a slice, and re-exports
the 10 targets proved in their slice modules.

The kernel evidence is the `#print axioms` block at the end; every target must
depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/
import Zigolean.ParserProof.ModelFused.Statements
import Zigolean.ParserProof.ModelFused.LeafContracts
import Zigolean.ParserProof.ModelFused.CoreContracts
import Zigolean.ParserProof.ModelFused.Utf8Laws
import Zigolean.ParserProof.ModelFused.Utf8Bridge
import Zigolean.ParserProof.ModelFused.NumberLaws
import Zigolean.ParserProof.ModelFused.StringLaws
import Zigolean.ParserProof.ModelFused.BoundsLaws
import Zigolean.ParserProof.ModelFused.DecodeLaws
import Zigolean.ParserProof.ModelFused.FuelLaws
import Zigolean.ParserProof.ModelFused.SoundLaws
import Zigolean.ParserProof.ModelFused.CompleteLaws
import Zigolean.ParserProof.ModelFused.SiteLaws
import Zigolean.ParserProof.ModelFused.ExactLaws
import Zigolean.ParserProof.ModelFused.TinyLaws
import Zigolean.ParserProof.ModelFused.DepthLaws
import Zigolean.ParserProof.ModelFused.ReferenceLaws

set_option autoImplicit false

namespace Zigolean.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Leaf bundles -/

/-- The three soundness leaves, instantiated at the document. -/
theorem leavesSound (bs : Bytes) : LeavesSound bs :=
  ⟨literalSound_holds bs, numberSound_holds bs, stringSound_holds bs⟩

/-- The three completeness leaves, instantiated at the document. -/
theorem leavesComplete (bs : Bytes) : LeavesComplete bs :=
  ⟨literalComplete_holds bs, numberComplete_holds bs, stringComplete_holds bs⟩

/-! ## Core contracts -/

theorem fusedSound : FusedSound :=
  fun bs => fusedParse_sound_leaves bs (leavesSound bs)

theorem fusedComplete : FusedComplete :=
  fun bs _v htext hdepth =>
    fusedParse_complete_leaves (bs := bs) (leavesComplete bs) htext hdepth

theorem fusedText : FusedText :=
  fun bs v htext =>
    fusedParse_text_of_leaves (bs := bs) (v := v) (leavesComplete bs) htext

theorem referenceBounds : ReferenceBounds :=
  fun bs v h =>
    ⟨validDocument_depth_le_holds bs v h, validDocument_tokenCount_le_holds bs v h⟩

theorem decodeIff : DecodeIff :=
  decode_iff_validDocument_of_bounds referenceBounds

theorem strictUtf8Iff : StrictUtf8Iff := strictUtf8_iff_holds

theorem fusedExact : ExactSound := exactForm_sound_of fusedComplete

theorem fusedTiny : TinySound := tiny_sound_of fusedComplete

theorem fuelAdequate : fuel_adequate := fuel_adequate_holds

/-! ## The 29 targets -/

theorem utf8Step_spec_holds : utf8Step_spec := utf8Step_spec_fixed

theorem decodeBody_spec_holds : decodeBody_spec := decodeBody_spec_fixed

theorem parse_sound_holds : parse_sound := fusedSound

theorem parse_complete_holds : parse_complete := fusedComplete

theorem parse_invalid_no_text_holds : parse_invalid_no_text :=
  parse_invalid_no_text_of fusedText

theorem parse_depth_sound_holds : parse_depth_sound :=
  parse_depth_sound_of fusedComplete

theorem parse_utf8_precedence_holds : parse_utf8_precedence :=
  parse_utf8_precedence_of strictUtf8Iff

theorem exactForm_sound_holds : exactForm_sound := fusedExact

theorem tiny_sound_holds : tiny_sound := fusedTiny

theorem entry_bom_holds : entry_bom := entry_bom_of

theorem entry_eq_fused_holds : entry_eq_fused :=
  entry_eq_fused_of fusedExact fusedTiny

theorem entry_range_holds : entry_range :=
  entry_range_of fuelAdequate

theorem depth_boundary_holds : depth_boundary :=
  depth_boundary_of fusedComplete

theorem decode_iff_validDocument_holds : decode_iff_validDocument := decodeIff

theorem fused_vs_reference_holds : fused_vs_reference :=
  fused_vs_reference_of fusedSound fusedComplete decodeIff

theorem entry_vs_reference_holds : entry_vs_reference :=
  entry_vs_reference_of fusedSound fusedComplete decodeIff fusedExact fusedTiny

theorem entry_not_ok_iff_holds : entry_not_ok_iff :=
  entry_not_ok_iff_of fusedSound fusedComplete decodeIff fusedExact fusedTiny

theorem deep_text_depth_holds : deep_text_depth :=
  deep_text_depth_of fusedSound fusedText decodeIff

/-- The 29th target: the observable-pair refusal classification.  The
relational per-reason sites are not functions of `(bs, r)` and are not claimed
here. -/
theorem refusal_classification_holds : refusal_classification :=
  refusal_classification_of strictUtf8Iff

end Zigolean.ParserProof.ModelFused

#print axioms Zigolean.ParserProof.ModelFused.utf8Step_spec_holds
#print axioms Zigolean.ParserProof.ModelFused.strictUtf8_iff_holds
#print axioms Zigolean.ParserProof.ModelFused.decodeBody_spec_holds
#print axioms Zigolean.ParserProof.ModelFused.bodyNonchar_spec_holds
#print axioms Zigolean.ParserProof.ModelFused.decodeEscaped_spec_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_sound_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_complete_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_invalid_no_text_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_depth_sound_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_refusal_offset_bound_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_depth_offset_site_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_unexpected_end_site_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_utf8_precedence_holds
#print axioms Zigolean.ParserProof.ModelFused.exactForm_sound_holds
#print axioms Zigolean.ParserProof.ModelFused.tiny_sound_holds
#print axioms Zigolean.ParserProof.ModelFused.entry_bom_holds
#print axioms Zigolean.ParserProof.ModelFused.entry_eq_fused_holds
#print axioms Zigolean.ParserProof.ModelFused.entry_range_holds
#print axioms Zigolean.ParserProof.ModelFused.fuel_adequate_holds
#print axioms Zigolean.ParserProof.ModelFused.fused_range_holds
#print axioms Zigolean.ParserProof.ModelFused.depth_boundary_holds
#print axioms Zigolean.ParserProof.ModelFused.decode_iff_validDocument_holds
#print axioms Zigolean.ParserProof.ModelFused.fused_vs_reference_holds
#print axioms Zigolean.ParserProof.ModelFused.entry_vs_reference_holds
#print axioms Zigolean.ParserProof.ModelFused.entry_not_ok_iff_holds
#print axioms Zigolean.ParserProof.ModelFused.deep_text_depth_holds
#print axioms Zigolean.ParserProof.ModelFused.validDocument_depth_le_holds
#print axioms Zigolean.ParserProof.ModelFused.validDocument_tokenCount_le_holds
#print axioms Zigolean.ParserProof.ModelFused.refusal_classification_holds
