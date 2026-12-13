/-
# L2 target list

This file declares nothing.  It records the exact L2 theorem names and types as a
comment block, so the proof work has a stable list and the repository compiles
without an unfinished proof body.  Each theorem is created when its proof lands.

The statements themselves live in `ModelFused/Statements.lean` as `Prop`-valued
definitions; each entry below is the L2 target `theorem <name>_holds : <name>`.
-/
import Zigolean.ParserProof.ModelFused.Statements

/-!
## L2 targets

theorem utf8Step_spec_holds : utf8Step_spec
theorem strictUtf8_iff_holds : strictUtf8_iff
theorem decodeBody_spec_holds : decodeBody_spec
theorem bodyNonchar_spec_holds : bodyNonchar_spec
theorem decodeEscaped_spec_holds : decodeEscaped_spec
theorem parse_sound_holds : parse_sound
theorem parse_complete_holds : parse_complete
theorem parse_invalid_no_text_holds : parse_invalid_no_text
theorem parse_depth_sound_holds : parse_depth_sound
theorem parse_refusal_offset_bound_holds : parse_refusal_offset_bound
theorem parse_depth_offset_site_holds : parse_depth_offset_site
theorem parse_unexpected_end_site_holds : parse_unexpected_end_site
theorem parse_utf8_precedence_holds : parse_utf8_precedence
theorem exactForm_sound_holds : exactForm_sound
theorem tiny_sound_holds : tiny_sound
theorem entry_bom_holds : entry_bom
theorem entry_eq_fused_holds : entry_eq_fused
theorem entry_range_holds : entry_range
theorem fuel_adequate_holds : fuel_adequate
theorem fused_range_holds : fused_range
theorem depth_boundary_holds : depth_boundary
theorem decode_iff_validDocument_holds : decode_iff_validDocument
theorem fused_vs_reference_holds : fused_vs_reference
theorem entry_vs_reference_holds : entry_vs_reference
theorem entry_not_ok_iff_holds : entry_not_ok_iff
theorem deep_text_depth_holds : deep_text_depth
theorem validDocument_depth_le_holds : validDocument_depth_le
theorem validDocument_tokenCount_le_holds : validDocument_tokenCount_le
-/
