/-
# Axiom report for the Hoare/spatial spike baseline (a66f156)

Run inside a built project environment:

    lake env lean docs/planning/hoare-spike-baseline/Axioms.lean

It prints each pinned target's exact type and the axioms Lean records for it.
The repository allows only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Zigolean.Writer.PushRecProof
import Zigolean.ParserProof.Compiled.Entries
import Zigolean.ParserProof.Compiled.Production

set_option pp.universes false
set_option pp.explicit false

#check Zigolean.Writer.pushRec_correct
#check Zigolean.Writer.pushRec_correct_core
#check Zigolean.Writer.pushRec_total_correct
#check Zigolean.ParserProof.Compiled.writeEntries_spec
#check Zigolean.ParserProof.Compiled.writeSentinels_spec
#check Zigolean.ParserProof.Compiled.emitted_producer_consumer

#print axioms Zigolean.Writer.pushRec_correct
#print axioms Zigolean.Writer.pushRec_correct_core
#print axioms Zigolean.Writer.pushRec_total_correct
#print axioms Zigolean.ParserProof.Compiled.writeEntries_spec
#print axioms Zigolean.ParserProof.Compiled.writeSentinels_spec
#print axioms Zigolean.ParserProof.Compiled.emitted_producer_consumer
