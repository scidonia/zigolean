/-
# C4/C5 end-to-end theorem assembly

This module is the integration layer for the north-star terminal claim.  It
assembles the proved codec (`E1-E4`), parser model (`L1-L2`), encoder model
(`D1-D2`, `N1`) and C5 `PyJson` relation into the strongest kernel-checked
theorems available at the current base, and it separates that proved core from
the still-open source/memory walls.

Two levels are stated:

1. **Model and contract consequences (proved).**  The C5 construction relation
   plus `loads_dumps_value`/`loads_dumps_pyValue`; the compact dumps canonical
   and round-trip theorem `dumps_loads_of_entry`; the refusal, depth-limit and
   UTF-8/noncharacter classification; and the proved source-boundary and
   memory-safety consequences under their explicit interface hypotheses.

2. **Source-refinement interface (not closed).**  `ShippedLoadsRefinement`
   names the remaining `RefinesSource` plus `InputOps.Admissible`/
   `ParserAdmissible` obligations; `LoadsModelImplementation` and
   `DumpsModelImplementation` are the value-carrier interfaces a shipped-source
   refinement must realize.  Their direct instances are not claimed here.
   `RemainingWallPackage` records the exact wall manifests and counts that
   block the unconditional terminal theorem.

The external boundary X3-X5 is recorded separately in
`terminalExternalBoundary`, using the existing `MemoryBridge.externalAssumptions`
and `CPython.externalBoundary` lists.  The model theorems below are
independent of those external assumptions; the source-refinement theorems are
conditional on the source/memory interface package and, through that package's
compiler/interpreter boundary, on X3-X5.  No theorem in this module asserts the
shipped Zig/CPython source refines the model.
-/
import Zigolean.Integration.ModelEndToEnd
import Zigolean.Integration.Memory
import Zigolean.Integration.Walls
import Zigolean.Integration.Performance
import Zigolean.ParserProof.FusedRefinement.Consequences

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Integration

open LeanLLVM.JSON
open Zigolean.ParserProof.ModelFused

/-! ## External X3-X5 boundary -/

/-- The external trust record exposed by the memory bridge and CPython private
boundary.  It is a list of assumptions, not a proof of any external system. -/
structure TerminalExternalBoundaryRecord where
  systems : List Zigolean.MemoryBridge.ExternalAssumption
  cpythonEntries : List Zigolean.CPython.BoundaryEntry
deriving Repr

def terminalExternalBoundary : TerminalExternalBoundaryRecord :=
  { systems := Zigolean.MemoryBridge.externalAssumptions
    cpythonEntries := Zigolean.CPython.externalBoundary }

theorem terminalExternalBoundary_shape :
    terminalExternalBoundary.systems.length = 5 ∧
    terminalExternalBoundary.systems.all
        (fun a => decide (a.statement ≠ "")) = true ∧
    terminalExternalBoundary.cpythonEntries.any
        (fun e => decide (e.status = .open)) = true ∧
    terminalExternalBoundary.cpythonEntries.any
        (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · exact Zigolean.MemoryBridge.external_statements_nonempty
  · exact Zigolean.CPython.boundary_has_open_external
  · exact Zigolean.CPython.boundary_hash_refuted

theorem terminalExternalBoundary_covers_systems
    (x : Zigolean.MemoryBridge.ExternalSystem) :
    terminalExternalBoundary.systems.any
      (fun a => decide (a.system = x)) = true :=
  Zigolean.MemoryBridge.externalSystems_cover x

/-! ## Source/memory interfaces left by the walls -/

/-- The source-refinement and memory-boundary obligations a future source
closure must supply for the shipped `loads` path.  Every field is an existing
interface already defined by its lane; this structure adds no new proof
assumption beyond naming them together. -/
structure ShippedLoadsRefinement
    (p : Zigolean.Theory.ZigSubset.Program)
    (oracle : Zigolean.Theory.ZigSubset.ExternOracle)
    (model : Zigolean.ParserProof.FusedRefinement.FusedSourceModel)
    (ops : Zigolean.MemoryBridge.InputOps)
    (run : Zigolean.Theory.ZigSubset.MemoryModel.Mem →
      Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult ×
        Zigolean.Theory.ZigSubset.MemoryModel.Mem) : Prop where
  parser_refines :
    Zigolean.ParserProof.FusedRefinement.RefinesSource p oracle model
  input_boundary : Zigolean.MemoryBridge.InputOps.Admissible ops
  parser_frame : Zigolean.MemoryBridge.ParserAdmissible run

/-- The source refinement supplies the memory-boundary contract used by
`loadsBoundary_preserves`. -/
theorem ShippedLoadsRefinement.boundaryContract
    {p : Zigolean.Theory.ZigSubset.Program}
    {oracle : Zigolean.Theory.ZigSubset.ExternOracle}
    {model : Zigolean.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zigolean.MemoryBridge.InputOps}
    {run : Zigolean.Theory.ZigSubset.MemoryModel.Mem →
      Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult ×
        Zigolean.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run) :
    LoadsBoundaryContract ops run :=
  ⟨h.input_boundary, h.parser_frame⟩

/-- A completing source observation under `RefinesSource` carries the run-level
memory-safety record. -/
theorem ShippedLoadsRefinement.source_memory_safety
    {p : Zigolean.Theory.ZigSubset.Program}
    {oracle : Zigolean.Theory.ZigSubset.ExternOracle}
    {model : Zigolean.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zigolean.MemoryBridge.InputOps}
    {run : Zigolean.Theory.ZigSubset.MemoryModel.Mem →
      Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult ×
        Zigolean.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : Zigolean.ParserProof.FusedRefinement.DocPtr}
    {m : Zigolean.Theory.ZigSubset.MemoryModel.Mem}
    {bs : Bytes} {fuel : Nat}
    {args : List Zigolean.Theory.ZigSubset.Val}
    {r : Zigolean.Theory.ZigSubset.RunRes}
    {obs : Zigolean.ParserProof.FusedRefinement.SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Zigolean.ParserProof.FusedRefinement.Z0RunFrom
      p oracle m fuel args model d bs (obs := obs) = .done r obs) :
    Zigolean.ParserProof.FusedRefinement.MemorySafety model.boundary d m
      obs.finalMem bs obs.events obs.verdict.kind obs.initialError
      obs.finalError :=
  Zigolean.ParserProof.FusedRefinement.refines_memory_safety
    h.parser_refines hadm hdone

/-- A completing source observation's document verdict agrees with the pure
parser entry. -/
theorem ShippedLoadsRefinement.source_document_agreement
    {p : Zigolean.Theory.ZigSubset.Program}
    {oracle : Zigolean.Theory.ZigSubset.ExternOracle}
    {model : Zigolean.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zigolean.MemoryBridge.InputOps}
    {run : Zigolean.Theory.ZigSubset.MemoryModel.Mem →
      Zigolean.MemoryBridge.Span →
      Zigolean.MemoryBridge.ParseResult ×
        Zigolean.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : Zigolean.ParserProof.FusedRefinement.DocPtr}
    {m : Zigolean.Theory.ZigSubset.MemoryModel.Mem}
    {bs : Bytes} {fuel : Nat}
    {args : List Zigolean.Theory.ZigSubset.Val}
    {r : Zigolean.Theory.ZigSubset.RunRes}
    {obs : Zigolean.ParserProof.FusedRefinement.SourceObservation}
    {out : Zigolean.ParserProof.ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Zigolean.ParserProof.FusedRefinement.Z0RunFrom
      p oracle m fuel args model d bs (obs := obs) = .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    out = Zigolean.ParserProof.ModelFused.entry bs :=
  Zigolean.ParserProof.FusedRefinement.refines_entry_agreement
    h.parser_refines hadm hdone hout

/-- A value-carrier interface for a shipped parser implementation: it must
agree with the pure parser entry on every byte document.  No instance is
claimed here; this is the remaining parser-source refinement boundary. -/
structure LoadsModelImplementation
    (loads : Bytes → Zigolean.ParserProof.ModelFused.Outcome) : Prop where
  agrees_entry : ∀ bs : Bytes,
    loads bs = Zigolean.ParserProof.ModelFused.entry bs

/-- A value-carrier interface for a shipped compact dumps implementation.  It
is parameterized by the C5 float-text interface and the materializer's
`Python.PyValue`; no instance is claimed here. -/
structure DumpsModelImplementation
    (dumps : Zigolean.CPython.FloatText → Zigolean.Python.PyValue →
      Except Zigolean.Python.Dumps.DumpsError Bytes) : Prop where
  compact_agrees :
    ∀ (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue),
      dumps ft pv =
        Zigolean.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zigolean.Python.Dumps.Options.compact pv

/-! ## Conditional shipped implementation theorems -/

/-- If a parser implementation agrees with the proved parser entry, the
shipped-policy load of a constructed C4 graph's value is that value when the
value fits the depth limit. -/
theorem implemented_loads_dumps_value
    {loads : Bytes → Zigolean.ParserProof.ModelFused.Outcome}
    (hl : LoadsModelImplementation loads)
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {v : Value} (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zigolean.ParserProof.ModelFused.maxDepth) :
    loads (Zigolean.Python.Dumps.encodeShipped v) = .ok v := by
  rw [hl.agrees_entry]
  exact loads_dumps_value hc hdepth

/-- If a parser implementation agrees with `entry` and a compact dumps
implementation agrees with the pure encoder, then dumps-then-loads returns the
lifted value and the emitted bytes are the shipped canonical bytes. -/
theorem implemented_loads_dumps_roundtrip
    {loads : Bytes → Zigolean.ParserProof.ModelFused.Outcome}
    (hl : LoadsModelImplementation loads)
    {dumps : Zigolean.CPython.FloatText → Zigolean.Python.PyValue →
      Except Zigolean.Python.Dumps.DumpsError Bytes}
    (hd : DumpsModelImplementation dumps)
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zigolean.ParserProof.ModelFused.maxDepth) :
    loads bs = .ok (pyValueValue ft pv) ∧
      bs = Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv) := by
  have hmodel : Zigolean.Python.Dumps.encodePyValue (floatRenderersOfText ft)
      Zigolean.Python.Dumps.Options.compact pv = .ok bs := by
    rw [← hd.compact_agrees ft pv]
    exact hok
  have hdec : Zigolean.JsonCodec.decode bs = some (pyValueValue ft pv) :=
    pyValue_dumps_roundtrip ft pv hr bs hmodel
  have hbs : bs = Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
    pyValue_encodePyValue_eq_encodeShipped ft pv bs hmodel
  constructor
  · rw [hl.agrees_entry]
    exact (Zigolean.ParserProof.ModelFused.entry_vs_reference_holds
        bs (pyValueValue ft pv)).mpr ⟨hdec, hdepth⟩
  · exact hbs

/-- The same conditional dumps-loads result in the `dumps_loads`
canonicalisation form over a decoded input document. -/
theorem implemented_dumps_loads_canonical
    {dumps : Zigolean.CPython.FloatText → Zigolean.Python.PyValue →
      Except Zigolean.Python.Dumps.DumpsError Bytes}
    (hd : DumpsModelImplementation dumps)
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hload : Zigolean.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zigolean.Python.Dumps.canonicalShipped b := by
  have hmodel : Zigolean.Python.Dumps.encodePyValue (floatRenderersOfText ft)
      Zigolean.Python.Dumps.Options.compact pv = .ok bs := by
    rw [← hd.compact_agrees ft pv]
    exact hok
  exact (dumps_loads_roundtrip ft pv hr bs b hmodel hload).1

/-! ## Wall status: the unconditional terminal theorem is not claimed -/

/-- The remaining source-refinement and memory walls are nonempty and the
memory bridge register does not claim complete. -/
theorem endToEnd_walls_nonempty :
    0 < wallCounts.parserSource ∧ 0 < wallCounts.z0Source ∧
    0 < wallCounts.builderInput ∧ 0 < wallCounts.encoderSource ∧
    0 < wallCounts.rawPayload ∧ 0 < wallCounts.floatGaps ∧
    (Zigolean.MemoryBridge.obligations.any
      (fun o => o.status != .proved)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallCounts_positive.1
  · exact wallCounts_positive.2.1
  · exact wallCounts_positive.2.2.1
  · exact wallCounts_positive.2.2.2.1
  · exact wallCounts_positive.2.2.2.2.1
  · exact wallCounts_positive.2.2.2.2.2
  · exact memoryBridge_has_unproved_obligation

/-- The performance gate record remains explicitly open while the runtime source
pins agree with the C6c-measured sources. -/
theorem endToEnd_performance_boundary :
    performanceGateStatus = .open ∧
    runtimeSourcePins.all (fun p => decide (p.sha256.length = 64)) = true ∧
    c6cMeasuredRuntimeDigests.all (fun d =>
      runtimeSourcePins.any
        (fun p => decide (p.path = d.1 ∧ p.sha256 = d.2))) = true :=
  ⟨rfl, runtimeSourcePins_sha_shape, runtimeSourcePins_match_c6c⟩

/-- The C5 construction relation transports decoded/encoded values through the
codec round-trip laws without claiming a shipped source builder. -/
theorem endToEnd_pyJson_codec_subcomponent
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    (Zigolean.JsonCodec.decode (Zigolean.JsonCodec.encode v) = some v) ∧
    (Zigolean.JsonCodec.decode
        (Zigolean.Python.Dumps.encodeShipped v) = some v) ∧
    (Zigolean.ParserProof.ModelFused.entry
        (Zigolean.Python.Dumps.encodeShipped v) = .ok v ↔
      Zigolean.JsonCodec.decode
          (Zigolean.Python.Dumps.encodeShipped v) = some v ∧
        Value.depth v ≤ Zigolean.ParserProof.ModelFused.maxDepth) := by
  refine ⟨h.codecRoundTrip, h.decode_encodeShipped, ?_⟩
  exact Zigolean.ParserProof.ModelFused.entry_vs_reference_holds
    (Zigolean.Python.Dumps.encodeShipped v) v

end Zigolean.Integration
