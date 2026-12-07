/-
# Realization wiring at the public surface

`NativeObjectRealization` is the environmental assumption that the compiled
producer returns the source adapter's allocation-and-write image at every input.
This module derives its per-input consequence `NativeObjectImage bs`, builds the
current `ProducedPremises` and `ReleasePremises` rows from the realization, and
derives the status/output record and the per-input public target without an
image hypothesis. The one row the realization does not supply is the policy row,
stated separately here as `RealizationPolicyRow`; the module also records the
statement that the realization alone implies the public target once that row is
discharged.
-/

import Zigolean.ReleaseFast.Public.ImageRealization
import Zigolean.ReleaseFast.Public.StatusOutput
import Zigolean.ReleaseFast.Public.Composition
import Zigolean.ReleaseFast.Public.Target

set_option autoImplicit false

open LeanLLVM.JSON
open Zigolean.ReleaseFast.Staging

namespace Zigolean.ReleaseFast.Public

def RealizationPolicyRow (bs : ByteArray) : Prop :=
  ∀ st : Staged, (producedExecution bs).staging = .staged st → st.anyHi = true →
    (∃ rt : Tape, parseBytes Limits.default bs = .ok rt) → ModelAccepts st

theorem producedPremises_of_realization (h : NativeObjectRealization) {bs : ByteArray}
    (hpol : RealizationPolicyRow bs) : ProducedPremises bs :=
  { image := NativeObjectImage_of_realization h bs
    polRefines := hpol }

theorem releasePremises_of_realization (h : NativeObjectRealization) {bs : ByteArray}
    (hpol : RealizationPolicyRow bs) : ReleasePremises bs :=
  { image := NativeObjectImage_of_realization h bs
    polRefines := hpol }

theorem producedStatusOutput_of_realization (h : NativeObjectRealization) {bs : ByteArray}
    (hpol : RealizationPolicyRow bs) : ProducedStatusOutput bs :=
  producedStatusOutput bs (producedPremises_of_realization h hpol)

theorem publicTargetAt_of_realization (h : NativeObjectRealization) {bs : ByteArray}
    (hpol : RealizationPolicyRow bs) : publicTargetAt bs :=
  publicTargetAt_of_releasePremises bs (releasePremises_of_realization h hpol)

theorem publicTarget_of_realization (h : NativeObjectRealization)
    (hpol : ∀ bs, RealizationPolicyRow bs) : publicTarget :=
  fun bs => publicTargetAt_of_realization h (hpol bs)

def publicTarget_of_realization_statement : Prop :=
  NativeObjectRealization → publicTarget

theorem publicTarget_of_realization_statement_of_policy
    (hpol : ∀ bs, RealizationPolicyRow bs) : publicTarget_of_realization_statement :=
  fun h => publicTarget_of_realization h hpol

/-! ## Checks -/

#check RealizationPolicyRow
#check producedPremises_of_realization
#check releasePremises_of_realization
#check producedStatusOutput_of_realization
#check publicTargetAt_of_realization
#check publicTarget_of_realization
#check publicTarget_of_realization_statement
#check publicTarget_of_realization_statement_of_policy

example : RealizationPolicyRow emptyBytes := releasePremises_residual_holds_at_empty

#print axioms RealizationPolicyRow
#print axioms producedPremises_of_realization
#print axioms releasePremises_of_realization
#print axioms producedStatusOutput_of_realization
#print axioms publicTargetAt_of_realization
#print axioms publicTarget_of_realization
#print axioms publicTarget_of_realization_statement
#print axioms publicTarget_of_realization_statement_of_policy
