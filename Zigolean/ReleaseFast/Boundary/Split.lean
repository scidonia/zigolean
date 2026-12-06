/-
# The narrowed public boundary surface

`StagedBodyClean` and the named prefilter soundness replace `StagedBodySafe` as
the premise of the public boundary theorem: the scanning path exposes the
per-entry clean-or-refusal split, and the skipping path derives the old
`PublicBoundary`. The surface is stated beside R8's `r8BoundarySurface`, which is
not changed or weakened.
-/
import Zigolean.ReleaseFast.Boundary.Entry
import Zigolean.ReleaseFast.Body.Split

set_option autoImplicit false

namespace Zigolean.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zigolean.ParserProof
open Zigolean.ParserProof.Core
open Zigolean.ParserProof.Stage1
open Zigolean.ParserProof.ModelFull
open Zigolean.ParserProof.StringBody
open Zigolean.ParserProof.StringBytes
open Zigolean.ParserProof.ReferenceFull
open Zigolean.ReleaseFast.Staging
open Zigolean.ReleaseFast.Policy
open Zigolean.ReleaseFast.Pin
open Zigolean.ReleaseFast.Body

/-- The narrowed release surface: `StagedBodyClean` and the named prefilter
soundness replace `StagedBodySafe` as the premise; the scanning path exposes the
per-entry clean-or-refusal split and the skipping path the old boundary. -/
def NarrowedBoundarySurface : Prop :=
  ∀ {a : AdapterInput} {st : Staged}, AdapterPre a → StageRun a (.staged st) →
    StagedBodyClean st → StagedPrefilterSound st →
    (st.anyHi = true →
      ∀ k, k < st.ep.length →
        (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
        st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
        ((policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
            stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
              (stagedState st) ∧
          ReferenceFull.BodyVerdictAt st.doc st.n
            (StagedBodyQuote st k) (StagedBodyClose st k)) ∨
         (StagedBodyStepRefuses st k ∧
          policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
            policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
              (stagedState st)))) ∧
    (st.anyHi = false → PublicBoundary a st)

/-- **The narrowed boundary theorem.** From the adapter precondition, the staged
run, `StagedBodyClean` and `StagedPrefilterSound`, the scanning path satisfies
the per-entry split and the skipping path satisfies `PublicBoundary a st`. -/
theorem publicBoundary_split {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st) :
    (st.anyHi = true →
      ∀ k, k < st.ep.length →
        (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
        st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
        ((policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
            stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
              (stagedState st) ∧
          ReferenceFull.BodyVerdictAt st.doc st.n
            (StagedBodyQuote st k) (StagedBodyClose st k)) ∨
         (StagedBodyStepRefuses st k ∧
          policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
            policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
              (stagedState st)))) ∧
      (st.anyHi = false → PublicBoundary a st) := by
  refine ⟨?_, ?_⟩
  · intro hany k hk hcarry hquote
    rcases stagedBody_step_split hclean hk hcarry hquote with h | h
    · exact Or.inl ⟨(stagedBody_pol_step hany k).trans h.1, h.2⟩
    · exact Or.inr ⟨h, stagedBody_pol_step hany k⟩
  · intro hany
    exact publicBoundary hpre hrun
      (stagedBodySafe_of_stagedBodyClean hclean
        (stagedBodyNoNoncharacter_of_skip hpref hany))

/-- The narrowed surface holds. -/
theorem narrowedBoundarySurface : NarrowedBoundarySurface :=
  fun hpre hrun hclean hpref => publicBoundary_split hpre hrun hclean hpref

end Zigolean.ReleaseFast.Boundary
