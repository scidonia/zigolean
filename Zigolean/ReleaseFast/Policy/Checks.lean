/-
# Axiom census for the policy-arm modules

Every public theorem in the policy-arm modules with its axiom set. Each public
theorem gets `#print axioms`; only `propext`, `Classical.choice` and
`Quot.sound` are allowed, and `sorryAx` is a rejection.
-/
import Zigolean.ReleaseFast.Policy.Defs
import Zigolean.ReleaseFast.Policy.Refusal
import Zigolean.ReleaseFast.Policy.Adapter
import Zigolean.ReleaseFast.Policy.Divergences

set_option autoImplicit false

namespace Zigolean.ReleaseFast.Policy

#print axioms Zigolean.ReleaseFast.Policy.policyArm_stagedCfgPol
#print axioms Zigolean.ReleaseFast.Policy.policyArm_iff_anyHi
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_of_noncharacter
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_of_invalid
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_of_clean
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_of_unterminated
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_noncharacter_outcome
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_invalid_preserves_refusal
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_ok_of_clean_push
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_offset_separation_witness
#print axioms Zigolean.ReleaseFast.Policy.malformedEscape_precedes_policy
#print axioms Zigolean.ReleaseFast.Policy.publicRefusal_policyBodyFull
#print axioms Zigolean.ReleaseFast.Policy.adapterOut_policyBodyFull
#print axioms Zigolean.ReleaseFast.Policy.policyBodyFull_internal_error_distinct
#print axioms Zigolean.ReleaseFast.Policy.policyArm_exposure
#print axioms Zigolean.ReleaseFast.Policy.policyArm_stAtPos
#print axioms Zigolean.ReleaseFast.Policy.rawNoncharacterFffe_target
#print axioms Zigolean.ReleaseFast.Policy.rawNoncharacterFdd0_target
#print axioms Zigolean.ReleaseFast.Policy.rawNoncharacterKey_target
#print axioms Zigolean.ReleaseFast.Policy.namedDivergences_targeted
#print axioms Zigolean.ReleaseFast.Policy.namedDivergences_length
#check Zigolean.ReleaseFast.Policy.policyScan
#check Zigolean.ReleaseFast.Policy.policyBodyFull
#check Zigolean.ReleaseFast.Policy.policyArmBody
#check Zigolean.ReleaseFast.Policy.atPosData
#check Zigolean.ReleaseFast.Policy.atPosBase
#check Zigolean.ReleaseFast.Policy.atPosState
#check Zigolean.ReleaseFast.Policy.escapeBeforeNoncharData
#check Zigolean.ReleaseFast.Policy.escapeBeforeNoncharBase
#check Zigolean.ReleaseFast.Policy.escapeBeforeNoncharState
#check Zigolean.ReleaseFast.Policy.stAtPos
#check Zigolean.ReleaseFast.Policy.PolicyArm
#check Zigolean.ReleaseFast.Policy.policyArm_stagedCfgPol
#check Zigolean.ReleaseFast.Policy.policyArm_iff_anyHi
#check Zigolean.ReleaseFast.Policy.publicRefusal
#check Zigolean.ReleaseFast.Policy.exposeNoncharacter
#check Zigolean.ReleaseFast.Policy.adapterOut
#check Zigolean.ReleaseFast.Policy.fixtureBase
#check Zigolean.ReleaseFast.Policy.fixtureState
#check Zigolean.ReleaseFast.Policy.DivergenceTarget
#check Zigolean.ReleaseFast.Policy.NamedDivergence
#check Zigolean.ReleaseFast.Policy.NamedDivergence.name
#check Zigolean.ReleaseFast.Policy.NamedDivergence.target
#check Zigolean.ReleaseFast.Policy.namedDivergences

end Zigolean.ReleaseFast.Policy
