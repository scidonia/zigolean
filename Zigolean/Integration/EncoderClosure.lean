/-
# Shipped-encoder closure integration (encoder/Options lane)

This module exposes the already proved shipped-encoder closure at the
integration boundary.  It lives apart from `Zigolean.Integration.Memory` and
`Zigolean.Integration.EndToEnd` because the repository's CPython heavy-API
lane (`Zigolean.CPython.Options`/`ShippedEncoderClosure`) and its
C3/C7/Contract lane (`Zigolean.CPython.Contract` through
`Zigolean.MemoryBridge.Register`) define distinct `CallResult` vocabularies and
are never imported together.  Keeping the two lanes separate preserves that
existing module boundary.

Proved components exposed here:

* `shippedEncoder_source_closure` (`Zigolean.CPython`);
* `snapshotTarget_holds` (`Zigolean.Theory.ZigSubset.Encoder`) as the adapter
  snapshot capture/release capacity target;
* the source option-bit reader refinement `shippedEncoder_option_fromBits_refinement`;
* `guardPush_contract` from the encoder obligation register.

The encoder source walls (`r8Walls`, 22 rows) and float realization gaps
(`floatRealizationGaps`, 6 rows) remain recorded in `Zigolean.Integration.Walls`.
-/
import Zigolean.CPython.ShippedEncoderClosure
import Zigolean.CPython.AdapterRefinement
import Zigolean.Theory.ZigSubset.Encoder.Obligations

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Integration

/-- The shipped-encoder source closure bundle proved at the base, with the
float renderer wall and whole-walk source rows still recorded separately. -/
theorem shippedEncoder_closure_proved :
    Zigolean.CPython.ShippedEncoderSourceClosure :=
  Zigolean.CPython.shippedEncoder_source_closure

/-- The shipped-encoder snapshot capacity obligation is discharged by the M1
snapshot target. -/
theorem encoder_snapshot_capacity :
    Zigolean.Theory.ZigSubset.Encoder.SnapshotTarget
      Zigolean.Theory.ZigSubset.Encoder.snapshotOp :=
  Zigolean.Theory.ZigSubset.Encoder.snapshotTarget_holds

/-- The proved source-option bit reader refinement exposed through the closure
bundle. -/
theorem shippedEncoder_optionBits_refines (bits : Nat) :
    (Zigolean.Theory.ZigSubset.Encoder.SourceOptions.fromBits bits).toModel =
      Zigolean.Python.Dumps.Options.ofBits bits :=
  Zigolean.CPython.shippedEncoder_option_fromBits_refinement bits

/-- The encoder guard push contract proved in the C3 obligations module. -/
theorem encoder_guard_push_contract :
    Zigolean.Theory.ZigSubset.Encoder.GuardPushContract :=
  Zigolean.Theory.ZigSubset.Encoder.guardPush_contract

#print axioms shippedEncoder_closure_proved
#print axioms encoder_snapshot_capacity
#print axioms shippedEncoder_optionBits_refines
#print axioms encoder_guard_push_contract

end Zigolean.Integration
