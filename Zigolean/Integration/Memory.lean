/-
# C3/C5 memory-safety integration

The M1 memory model, the source-level input boundary and the builder/encoder
memory contracts already prove their own scoped statements.  This module
assembles the parts that are closed and leaves the frame/span/refcount walls
explicit:

* `LoadsBoundaryContract` packages the two source obligations for the shipped
  `fusedLoads` boundary: `InputOps.Admissible` for `docView` and
  `ParserAdmissible` for the parser call.  Given that contract,
  `loadsBoundary_preserves` is `MemoryBridge.fusedBoundary_preserves`: the
  final memory is well formed, the caller input and static empty cells are
  preserved, and the deferred buffer release is accounted for on every path.
* `loadsBoundary_parser_admissible_of_transition` turns the named
  `MaterializeTransitionAdmissible` frame obligation into `ParserAdmissible`.
* `not_all_boundaries_parser_admissible` and `memorySafety_not_frame_property`
  restate the two counterexample walls that prevent reading the boundary or
  the run-level `MemorySafety` record as a whole-parser frame theorem.
The shipped-encoder closure and snapshot target live in the separate
`Zigolean.Integration.EncoderClosure` module to keep the CPython
Options/ShippedEncoderClosure lane disjoint from the CPython Contract lane
imported by the memory-bridge register.

The free C3 span/token walls (`bytesAsStringAndSize_raw_arbitrary`,
`unicodeAsUTF8AndSize_raw_arbitrary`, `byteArrayAsString_raw_arbitrary`,
`objectGetBuffer_raw_len_arbitrary`, `objectGetBuffer_release_can_target_other`,
`inputOps_admissible_wall`) and the raw-payload residual walls are catalogued
in `Zigolean.Integration.Walls`; no C3 contract instance is invented here.
-/
import Zigolean.MemoryBridge.InputBuffer
import Zigolean.MemoryBridge.C3Interface
import Zigolean.MemoryBridge.ParserFrameWall
import Zigolean.ParserProof.FusedRefinement.Consequences

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Integration

open LeanLLVM.JSON
open Zigolean.Theory.ZigSubset.MemoryModel
open Zigolean.MemoryBridge
open Zigolean.ParserProof.FusedRefinement

/-- The two source obligations of the shipped `docView`-plus-parser boundary. -/
def LoadsBoundaryContract (ops : InputOps)
    (run : Mem → Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult × Mem) : Prop :=
  Zigolean.MemoryBridge.InputOps.Admissible ops ∧ ParserAdmissible run

/-- The proved source-boundary preservation theorem, stated at the contract
boundary used by the integration layer. -/
theorem loadsBoundary_preserves
    {ops : InputOps} {run : Mem → Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult × Mem}
    {empty o : Ptr} {m : Mem}
    (hc : LoadsBoundaryContract ops run)
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        m'.cells empty.prov.id = some c) ∧
      (view = none → m' = m) :=
  Zigolean.MemoryBridge.fusedBoundary_preserves hc.1 hc.2 hwf hempty hinput hdist

/-- A parser supplied through the named materialize transition frame is
`ParserAdmissible`. -/
theorem loadsBoundary_parser_admissible_of_transition
    {run : Mem → Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult × Mem}
    (h : MaterializeTransitionAdmissible
      (fun m span res m' => run m span = (res, m'))) :
    ParserAdmissible run :=
  Zigolean.MemoryBridge.parserAdmissible_of_materializeTransition h

/-- The input-buffer contract alone does not force the parser frame. -/
theorem not_all_boundaries_parser_admissible :
    ¬ ∀ (ops : InputOps) (run : Mem → Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult × Mem),
      Zigolean.MemoryBridge.InputOps.Admissible ops → ParserAdmissible run := by
  intro hall
  obtain ⟨ops, run, hops, hnot⟩ :=
    Zigolean.MemoryBridge.inputOps_admissible_not_entail_parserAdmissible
  exact hnot (hall ops run hops)

/-- The run-level `MemorySafety` record is not a frame theorem for cells
outside the input buffer. -/
theorem memorySafety_not_frame_property :
    ∃ (B : BoundaryAssumptions) (d : DocPtr) (m0 m1 : Mem) (bs : Bytes)
      (events : List BoundaryEvent) (kind : RunOutcomeKind)
      (initialError finalError : Bool) (id : Zigolean.Core.AllocId) (c : Cell),
      MemorySafety B d m0 m1 bs events kind initialError finalError ∧
      m0.cells id = some c ∧ m1.cells id = none ∧ id ≠ d.ptr.prov.id :=
  Zigolean.MemoryBridge.memorySafety_allows_nonInputCell_loss

/-- The clause-named C3 interface entails the shipped `InputOps.Admissible`
contract; this is the interface direction only, not a C3 postOk realization. -/
theorem c3_clauses_imply_inputOps {ops : InputOps}
    (h : Zigolean.MemoryBridge.C3StrengthenedPostClauses ops) :
    Zigolean.MemoryBridge.InputOps.Admissible ops :=
  Zigolean.MemoryBridge.inputOps_admissible_of_c3_clauses h

end Zigolean.Integration
