/-
# Axiom report for the body modules

Every public theorem in the ReleaseFast body path, with its axiom set, plus the named premise definitions. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed; `sorryAx` is a
rejection.
-/
import Zigolean.ReleaseFast.Body.Basic
import Zigolean.ReleaseFast.Body.Clean
import Zigolean.ReleaseFast.Body.Oracle
import Zigolean.ReleaseFast.Body.Policy
import Zigolean.ReleaseFast.Body.Branches
import Zigolean.ReleaseFast.Body.Fixtures
import Zigolean.ReleaseFast.Body.Split
import Zigolean.ReleaseFast.Body.SplitWitnesses

#print axioms Zigolean.ReleaseFast.Body.stagedBodySafe_of_prefilter
#print axioms Zigolean.ReleaseFast.Body.twScanFrom_surrogate_false_of_utf8Ok
#print axioms Zigolean.ReleaseFast.Body.twBodyScan_surrogate_false_of_utf8Ok
#check Zigolean.ReleaseFast.Body.StagedBodySpan
#check Zigolean.ReleaseFast.Body.StagedBodyUtf8
#check Zigolean.ReleaseFast.Body.StagedBodyNoNoncharacter
#check Zigolean.ReleaseFast.Body.StagedBodySafe
#check Zigolean.ReleaseFast.Body.StagedPrefilterSound
#print axioms Zigolean.ReleaseFast.Body.bodyVerdictAt_of_rawSpanOk_safe
#print axioms Zigolean.ReleaseFast.Body.bodyVerdictAt_of_stagedBodySafe
#print axioms Zigolean.ReleaseFast.Body.bodyOracle_of_stagedBodySafe
#print axioms Zigolean.ReleaseFast.Body.bodyOracle_congr
#print axioms Zigolean.ReleaseFast.Body.policy_noncharacter_refuses
#print axioms Zigolean.ReleaseFast.Body.staging_to_walk_pol
#print axioms Zigolean.ReleaseFast.Body.staging_to_walk_nopol
#print axioms Zigolean.ReleaseFast.Body.aAbc_pre
#print axioms Zigolean.ReleaseFast.Body.stAbc_run
#print axioms Zigolean.ReleaseFast.Body.abc_opening_eq_zero
#print axioms Zigolean.ReleaseFast.Body.stAbc_span
#print axioms Zigolean.ReleaseFast.Body.stAbc_utf8
#print axioms Zigolean.ReleaseFast.Body.stAbc_noNonchar
#print axioms Zigolean.ReleaseFast.Body.stAbc_bodySafe
#print axioms Zigolean.ReleaseFast.Body.stAbc_prefilterSound
#print axioms Zigolean.ReleaseFast.Body.stAbc_ep_length
#print axioms Zigolean.ReleaseFast.Body.abc_ep_zero
#print axioms Zigolean.ReleaseFast.Body.abc_ep_one
#print axioms Zigolean.ReleaseFast.Body.abc_ep_sentinel
#print axioms Zigolean.ReleaseFast.Body.stAbc_witness
#print axioms Zigolean.ReleaseFast.Body.surrogate_witness
#print axioms Zigolean.ReleaseFast.Body.surrogate_input_exists
#print axioms Zigolean.ReleaseFast.Body.ctl_span
#print axioms Zigolean.ReleaseFast.Body.ctl_witness
#print axioms Zigolean.ReleaseFast.Body.aNoncharacter_pre
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterPol_run
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterNopol_run
#print axioms Zigolean.ReleaseFast.Body.policy_flag_nonchar
#print axioms Zigolean.ReleaseFast.Body.noncharacter_not_safe_pol
#print axioms Zigolean.ReleaseFast.Body.noncharacter_pol_witness
#print axioms Zigolean.ReleaseFast.Body.noncharacter_not_prefix_sound
#print axioms Zigolean.ReleaseFast.Body.noncharacter_nopol_witness
#print axioms Zigolean.ReleaseFast.Body.stagedBodySafe_of_stagedBodyClean
#print axioms Zigolean.ReleaseFast.Body.stagedBodyNoNoncharacter_of_skip
#print axioms Zigolean.ReleaseFast.Body.staged_dispatch_skip
#print axioms Zigolean.ReleaseFast.Body.bodyVerdictAt_of_rawSpanOk_reject
#print axioms Zigolean.ReleaseFast.Body.stagedBody_step_split
#print axioms Zigolean.ReleaseFast.Body.stagedBody_pol_step
#print axioms Zigolean.ReleaseFast.Body.stAbc_clean
#print axioms Zigolean.ReleaseFast.Body.stAbc_noNonchar_of_skip
#print axioms Zigolean.ReleaseFast.Body.stAbc_safe_of_clean
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterPol_clean
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterPol_refuses
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterPol_prefilterSound
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterNopol_clean
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterNopol_not_noNonchar
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterNopol_clean_not_safe
#print axioms Zigolean.ReleaseFast.Body.stNoncharacterPol_split
#check Zigolean.ReleaseFast.Body.StagedBodyClean
#check Zigolean.ReleaseFast.Body.StagedBodyQuote
#check Zigolean.ReleaseFast.Body.StagedBodyClose
#check Zigolean.ReleaseFast.Body.StagedBodyStepAgrees
#check Zigolean.ReleaseFast.Body.StagedBodyStepRefuses
