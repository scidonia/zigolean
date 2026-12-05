/-
Axiom report for the consumer runner's imported result theorems.

`ModelRunner` imports `ModelFull.GapTrailing`, `Stage1.Defs`, and
`BodyOracle.Producer`. This file asks Lean for the axioms of the root walk's
outcome lemmas, the stage-1 entry-array facts, and the body-oracle producer and
its boundary, so `checks/verify.sh` can require the allowed set (`propext`,
`Classical.choice`, `Quot.sound`) and the absence of `sorryAx`.
-/
import Zigolean.ParserProof.BodyOracle.Producer
import Zigolean.ParserProof.Consumer.BodyOracleCheck
import Zigolean.ParserProof.ModelFull.GapTrailing
import Zigolean.ParserProof.Stage1.Defs

#print axioms Zigolean.ParserProof.Consumer.bodyOracle_object
#print axioms Zigolean.ParserProof.Stage1.entryArray_length
#print axioms Zigolean.ParserProof.Stage1.entryArray_sentinel
#print axioms Zigolean.ParserProof.Stage1.entryArray_stagingLink
#print axioms Zigolean.ParserProof.ModelFull.walk_ok_final
#print axioms Zigolean.ParserProof.ModelFull.walk_invalid_reject
#print axioms Zigolean.ParserProof.ModelFull.walk_limit_reject
#print axioms Zigolean.ParserProof.ModelFull.walk_abort_reject
#print axioms Zigolean.ParserProof.BodyOracle.rawBodySpan_iff_scanCharsEnd
#print axioms Zigolean.ParserProof.BodyOracle.bodyOracle_of_rawBodySpan
#print axioms Zigolean.ParserProof.BodyOracle.not_bodyOracle_of_not_bodyVerdictAt
