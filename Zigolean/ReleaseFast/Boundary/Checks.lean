/-
# Axiom census for the boundary composition

Every public declaration is checked and every public theorem's axiom set is
printed.  No output may list an unapproved axiom: only `propext`,
`Classical.choice`, and `Quot.sound` are permitted.
-/
import Zigolean.ReleaseFast.Boundary.Defs
import Zigolean.ReleaseFast.Boundary.Entry
import Zigolean.ReleaseFast.Boundary.Witnesses
import Zigolean.ReleaseFast.Boundary.Register

set_option autoImplicit false

namespace Zigolean.ReleaseFast.Boundary

#check @stagedWalk
#check @PublicSuccess
#check @PublicBoundary
#check @AdapterReplay
#check @TrustedRow
#check @ExcludedRow
#check @BenchmarkNonClaim
#check @TrustedCore
#check @CrossSurface
#check BenchmarkNonClaim.statement
#check benchmarkNonClaims
#check TrustedRow.statement
#check trustedRows
#check r1Relied
#check ExcludedRow.statement
#check excludedRows
#check stBodyCtl

#print axioms walkFull_staged_cfg_irrel
#print axioms stagedWalk_cfgCovered
#print axioms publicBoundary
#print axioms publicBoundary_selectedArm
#print axioms publicExactRejection
#print axioms earlyRefusal
#print axioms crossSurface
#print axioms publicBoundary_crossSurface
#print axioms stTrue_safe
#print axioms publicBoundary_witness
#print axioms publicBoundary_witness_accepts
#print axioms publicBoundary_witness_success
#print axioms stBodyCtl_tokenAligned
#print axioms publicExactRejection_witness
#print axioms publicExactRejection_witness_values
#print axioms adapterReplay_badUtf8
#print axioms trustedCore
#print axioms trustedRows_complete
#print axioms trustedRows_named
#print axioms r1Relied_subset
#print axioms r1Relied_mem
#print axioms r1Relied_named
#print axioms excludedRows_complete
#print axioms excludedRows_named
#print axioms benchmarkNonClaims_length
#print axioms benchmarkNonClaims_statements
#print axioms publicBoundary_of_trustedCore

end Zigolean.ReleaseFast.Boundary
