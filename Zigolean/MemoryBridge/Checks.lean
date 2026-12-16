/-
Concrete witnesses and the axiom census for the memory bridge.

The witnesses instantiate the input-buffer boundary, the converter's empty
scratch state, the private bytes resize success/failure, the presized dict
creation, the sink release/take, and the compact-Unicode extent contract.  The
`#print axioms` block is the evidence census: every listed declaration must
report only `propext`, `Classical.choice` and `Quot.sound` (or no axioms).
-/
import Zigolean.MemoryBridge.Register
import Zigolean.MemoryBridge.RefcountLane
import Zigolean.MemoryBridge.ShippedFaultFreedom
import Zigolean.MemoryBridge.GrowthWitness
import Zigolean.CPython.MultiplicityChecks
import Zigolean.CPython.PrivateChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython
open Zigolean.Core (AllocId)
open Zigolean.Theory.ZigSubset.MemoryModel
open Zigolean.ParserProof.FusedRefinement

/-! ## Input-buffer witness -/

theorem witness_inputBoundary_result :
    ∃ res m' view,
      fusedBoundary (sampleOps .memoryView) witnessParser
        witnessEmptyPtr witnessMem witnessInputPtr = some (res, m', view) ∧
      m'.WF := by
  obtain ⟨res, m', view, hrun, hwf, hin⟩ :=
    witness_fusedBoundary_memoryView
  exact ⟨res, m', view, hrun, hwf⟩

/-! ## Empty scratch witness -/

theorem witness_scratch_empty_wf :
    (ScratchState.empty).WF Mem.empty := by
  unfold ScratchState.WF ScratchState.empty
  rfl

/-! ## Bytes sink witnesses -/

theorem witness_bytesSink_resize_ok :
    Invocation.Safe sampleSingletons
      { resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } ∧
    ({ resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } :
        Invocation).owned = resizeInvocation.owned ∧
    ({ resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } :
        Invocation).borrowed = resizeInvocation.borrowed := by
  have h := bytesSink_resize_ok_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := { resizeInvocation with
             heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) })
    (o := 9) (n := 4) witness_resizeInvocation_safe (witness_privateBytesPre 4 (by decide))
    witness_bytesResize_ok_post
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem witness_bytesSink_resize_fail :
    Invocation.Safe sampleSingletons
      ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩) ∧
    (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
      ⟨.memory, "resize", none, none⟩).owned := by
  have h := bytesSink_resize_fail_forgets (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := (resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩)
    (o := 9) (n := 16) (e := ⟨.memory, "resize", none, none⟩)
    witness_resizeInvocation_safe (witness_privateBytesPre 16 (by decide))
    (by intro x hx; simp at hx) (by simp) witness_bytesResize_error_post.2
  exact ⟨h.1, h.2.1⟩

theorem witness_sinkRelease_none :
    Invocation.Safe sampleSingletons (sinkRelease apiInvocation ⟨none⟩).1 ∧
      (sinkRelease apiInvocation ⟨none⟩).2.obj = none := by
  have h := sinkRelease_safe (S := sampleSingletons) (s := apiInvocation)
    (sink := ⟨none⟩) witness_apiInvocation_safe (by simp [BytesSink.Releaseable])
  exact ⟨h.1, h.2.1⟩

theorem witness_sinkTake_none :
    Invocation.Safe sampleSingletons (sinkTake apiInvocation ⟨none⟩).1 ∧
      (sinkTake apiInvocation ⟨none⟩).2.obj = none := by
  have h := sinkTake_safe (S := sampleSingletons) (s := apiInvocation)
    (sink := ⟨none⟩) witness_apiInvocation_safe (by simp [BytesSink.Releaseable])
  exact ⟨h.1, h.2⟩

/-! ## Dict-creation witness -/

theorem witness_dictSource_create :
    ∃ d : ObjId, (.newRef 9 : ApiResult) = .newRef d ∧
      CellIs (apiInvocation.alloc 9 (.dict [])) d (.dict []) ∧
      (apiInvocation.alloc 9 (.dict [])).owned = d :: apiInvocation.owned ∧
      Invocation.Safe sampleSingletons (apiInvocation.alloc 9 (.dict [])) := by
  obtain ⟨d, hr, hcell, hown, hbor, hsafe⟩ :=
    dictSource_create_safe (S := sampleSingletons) (E := pinnedEnv)
      (s := apiInvocation) witness_apiInvocation_safe witness_dictNewPresized_post
  exact ⟨d, hr, hcell, hown, hsafe⟩

/-! ## Compact-Unicode extent witness -/

def unicodeWitnessLen : Nat := 3

def unicodeWitnessMem : Mem :=
  (Mem.empty.alloc (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen)
    .cpython).2

def unicodeWitnessPtr : Ptr :=
  (Mem.empty.alloc (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen)
    .cpython).1

theorem witness_unicodeStorageAt :
    UnicodeStorageAt CpythonLayout.pinned.unicode unicodeWitnessMem unicodeWitnessPtr
      CpythonLayout.pinned.unicode.asciiHeaderSize 1 unicodeWitnessLen := by
  unfold UnicodeStorageAt
  refine ⟨Cell.fresh 0
      (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen) .cpython,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [unicodeWitnessMem, unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · rfl
  · simp [Cell.fresh]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [Cell.fresh]

theorem witness_unicodeAscii_stores :
    ∀ k, k < unicodeWitnessLen →
      ∃ m' : Mem,
        unicodeWitnessPtr.store?
          unicodeWitnessMem (CpythonLayout.pinned.unicode.asciiHeaderSize + k) 0 = .ok m' :=
  newAsciiString_stores_succeed
    (CpythonLayout.Assumptions.unicode witness_pinnedLayout) witness_unicodeStorageAt

/-! ## Growth, Unicode, dict and wall witnesses -/

theorem witness_newUnicodeFromCodes_stores :
    ∀ o, o < unicodeWitnessLen →
      ∀ j, j < (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize →
        ∃ m' : Mem, unicodeWitnessPtr.store? unicodeWitnessMem
          ((newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).dataOffset +
            o * (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize + j)
          0 = .ok m' := by
  have hplan : newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41 =
      { dataOffset := CpythonLayout.pinned.unicode.asciiHeaderSize,
        unitSize := 1, delegatedAscii := false } := by
    unfold newUnicodeFromCodesPlan unicodeWidthDataOffset unicodeWidthUnitSize unicodeWidthC
    decide
  have hs : UnicodeStorageAt CpythonLayout.pinned.unicode unicodeWitnessMem
      unicodeWitnessPtr
      (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).dataOffset
      (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize
      unicodeWitnessLen := by
    rw [hplan]
    exact witness_unicodeStorageAt
  exact newUnicodeFromCodes_stores_succeed hs

theorem witness_newUnicodeKnown_ascii :
    (newUnicodeKnownPlan CpythonLayout.pinned.unicode 0x41).delegatedAscii = true ∧
      ∀ k, k < unicodeWitnessLen →
        BytesWritable unicodeWitnessMem unicodeWitnessPtr
          (CpythonLayout.pinned.unicode.asciiHeaderSize + k) 1 := by
  obtain ⟨hdel, -, -, hb⟩ :=
    newUnicodeKnown_ascii_delegation (L := CpythonLayout.pinned.unicode)
      (m := unicodeWitnessMem) (p := unicodeWitnessPtr)
      (byte_len := unicodeWitnessLen) (maxchar := 0x41)
      (CpythonLayout.Assumptions.unicode witness_pinnedLayout) (by decide)
      witness_unicodeStorageAt
  exact ⟨hdel, hb⟩

theorem witness_sink_empty_wf :
    SinkState.WF 16 ⟨none, none, 0, 0⟩ Mem.empty := by
  unfold SinkState.WF
  exact ⟨by decide, rfl, rfl⟩

theorem witness_buffer_fits :
    NoOwnerEnsure m1Alloc Mem.empty
      { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 }
      0 (.ok { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 }
        Mem.empty) :=
  NoOwnerEnsure.fits Mem.empty
    { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 } 0
    (by decide) (by decide)

theorem witness_dictLoop_nil :
    DictLoopOk sampleSingletons 0 apiInvocation [] apiInvocation :=
  DictLoopOk.nil apiInvocation

/-! ## R4 closure witnesses -/

theorem witness_inputOps_not_entail_parserAdmissible :
    ∃ (ops : InputOps) (run : Mem → Span → ParseResult × Mem),
      ops.Admissible ∧ ¬ ParserAdmissible run :=
  inputOps_admissible_not_entail_parserAdmissible

theorem witness_memorySafety_nonInputCell_loss :
    ∃ (B : BoundaryAssumptions) (d : DocPtr) (m0 m1 : Mem) (bs : Bytes)
      (events : List BoundaryEvent) (kind : RunOutcomeKind)
      (initialError finalError : Bool) (id : AllocId) (c : Cell),
      MemorySafety B d m0 m1 bs events kind initialError finalError ∧
      m0.cells id = some c ∧ m1.cells id = none ∧ id ≠ d.ptr.prov.id :=
  memorySafety_allows_nonInputCell_loss

theorem witness_c3_strengthened_memoryView :
    C3StrengthenedPostClauses (sampleOps .memoryView) :=
  sampleOps_c3_clauses .memoryView

/-! ## Axiom census -/

#print axioms Zigolean.MemoryBridge.fusedBoundary_preserves
#print axioms Zigolean.MemoryBridge.docView_success_view
#print axioms Zigolean.MemoryBridge.docView_fail_preserves_input
#print axioms Zigolean.MemoryBridge.witness_fusedBoundary_memoryView
#print axioms Zigolean.MemoryBridge.m1Alloc_admissible
#print axioms Zigolean.MemoryBridge.sliceAlloc_ok_spec
#print axioms Zigolean.MemoryBridge.copyLoop_spec
#print axioms Zigolean.MemoryBridge.scratchEnsure_ok_spec
#print axioms Zigolean.MemoryBridge.scratchDeinit_spec
#print axioms Zigolean.MemoryBridge.bytesSink_resize_ok_bytes
#print axioms Zigolean.MemoryBridge.bytesSink_resize_ok_safe
#print axioms Zigolean.MemoryBridge.bytesSink_resize_fail_forgets
#print axioms Zigolean.MemoryBridge.sinkRelease_safe
#print axioms Zigolean.MemoryBridge.sinkTake_safe
#print axioms Zigolean.MemoryBridge.bytesSink_copy_return_safe
#print axioms Zigolean.MemoryBridge.newAsciiString_write_bounds
#print axioms Zigolean.MemoryBridge.newUnicodeKnown_write_bounds
#print axioms Zigolean.MemoryBridge.unicodeNew_failure_no_write
#print axioms Zigolean.MemoryBridge.dictSource_create_safe
#print axioms Zigolean.MemoryBridge.dictSource_pair_success
#print axioms Zigolean.MemoryBridge.dictSource_pair_failure
#print axioms Zigolean.MemoryBridge.acquire_duplicate_not_safe
#print axioms Zigolean.MemoryBridge.bytesAsString_raw_not_tied
#print axioms Zigolean.MemoryBridge.bufferRelease_token_not_functional
#print axioms Zigolean.MemoryBridge.privateBytesPre_has_contract
#print axioms Zigolean.MemoryBridge.sourceAnchors_sha256_shaped
#print axioms Zigolean.MemoryBridge.obligations_cover_areas
#print axioms Zigolean.MemoryBridge.externalSystems_cover
#print axioms Zigolean.MemoryBridge.northStar_not_complete
#print axioms Zigolean.MemoryBridge.witness_unicodeStorageAt
#print axioms Zigolean.MemoryBridge.unicodeWidthC_le_max
#print axioms Zigolean.MemoryBridge.unicodeWidthC_ascii_iff
#print axioms Zigolean.MemoryBridge.unicodeWrite_bounds
#print axioms Zigolean.MemoryBridge.unicodeKind_width_geometry
#print axioms Zigolean.MemoryBridge.newUnicodeKnown_ascii_delegation
#print axioms Zigolean.MemoryBridge.newUnicodeKnown_compact_write_bounds
#print axioms Zigolean.MemoryBridge.newUnicodeKnown_plan_matches_layout
#print axioms Zigolean.MemoryBridge.newUnicodeFromCodes_write_bounds
#print axioms Zigolean.MemoryBridge.newUnicodeFromCodes_stores_succeed
#print axioms Zigolean.MemoryBridge.newUnicodeFromCodes_plan_matches_layout
#print axioms Zigolean.MemoryBridge.dictSource_hash_success_known_pre
#print axioms Zigolean.MemoryBridge.dictSource_hash_failure
#print axioms Zigolean.MemoryBridge.dictSource_pair_replace
#print axioms Zigolean.MemoryBridge.dictPairSuccess_of_frame
#print axioms Zigolean.MemoryBridge.dictSourceLoop_ok
#print axioms Zigolean.MemoryBridge.dictSourceLoop_fail
#print axioms Zigolean.MemoryBridge.Ptr.store_preserves_readable_of_ne
#print axioms Zigolean.MemoryBridge.writeRange_spec
#print axioms Zigolean.MemoryBridge.copyRange_spec
#print axioms Zigolean.MemoryBridge.sinkGrow_fail_spec
#print axioms Zigolean.MemoryBridge.noOwnerEnsure_fail_spec
#print axioms Zigolean.MemoryBridge.noOwnerEnsure_ok_spec
#print axioms Zigolean.MemoryBridge.ownerEnsure_fail_spec
#print axioms Zigolean.MemoryBridge.ownerEnsure_ok_spec
#print axioms Zigolean.MemoryBridge.parserAdmissible_not_automatic
#print axioms Zigolean.MemoryBridge.bytesAsStringAndSize_raw_arbitrary
#print axioms Zigolean.MemoryBridge.unicodeAsUTF8AndSize_raw_arbitrary
#print axioms Zigolean.MemoryBridge.inputOps_admissible_wall
#print axioms Zigolean.MemoryBridge.inputOps_admissible_not_entail_parserAdmissible
#print axioms Zigolean.MemoryBridge.MaterializeTransitionAdmissible
#print axioms Zigolean.MemoryBridge.parserAdmissible_of_materializeTransition
#print axioms Zigolean.MemoryBridge.memorySafety_allows_nonInputCell_loss
#print axioms Zigolean.MemoryBridge.byteArrayAsString_raw_arbitrary
#print axioms Zigolean.MemoryBridge.objectGetBuffer_raw_len_arbitrary
#print axioms Zigolean.MemoryBridge.objectGetBuffer_release_can_target_other
#print axioms Zigolean.MemoryBridge.C3StrengthenedPostClauses
#print axioms Zigolean.MemoryBridge.inputOps_admissible_of_c3_clauses
#print axioms Zigolean.MemoryBridge.c3_clauses_of_inputOps_admissible
#print axioms Zigolean.MemoryBridge.sampleOps_c3_clauses
#print axioms Zigolean.MemoryBridge.sinkGrow_ok_spec
#print axioms Zigolean.MemoryBridge.witness_sinkGrow_ok_empty
#print axioms Zigolean.MemoryBridge.witness_inputOps_not_entail_parserAdmissible
#print axioms Zigolean.MemoryBridge.witness_memorySafety_nonInputCell_loss
#print axioms Zigolean.MemoryBridge.witness_c3_strengthened_memoryView
#print axioms Zigolean.CPython.Invocation.acquire_multiSafe
#print axioms Zigolean.CPython.Invocation.acquire_duplicate_multiSafe
#print axioms Zigolean.CPython.Invocation.releaseOne_multiSafe
#print axioms Zigolean.CPython.Invocation.Safe.toMultiSafe
#print axioms Zigolean.CPython.witness_duplicate_singleton_multiSafe
#print axioms Zigolean.MemoryBridge.sourceSlices_anchored
#print axioms Zigolean.MemoryBridge.sourceSlices_nonempty
#print axioms Zigolean.MemoryBridge.sourceSlices_anchor_check
#print axioms Zigolean.MemoryBridge.witness_newUnicodeFromCodes_stores
#print axioms Zigolean.MemoryBridge.witness_newUnicodeKnown_ascii
#print axioms Zigolean.MemoryBridge.witness_sink_empty_wf
#print axioms Zigolean.MemoryBridge.witness_buffer_fits
#print axioms Zigolean.MemoryBridge.witness_dictLoop_nil
#print axioms Zigolean.MemoryBridge.dictPairSuccess_of_insert
#print axioms Zigolean.MemoryBridge.dictPairSuccess_of_replace
#print axioms Zigolean.MemoryBridge.dictPairFailure_of_hash
#print axioms Zigolean.MemoryBridge.dictPairFailure_of_set
#print axioms Zigolean.MemoryBridge.mem_pairIds_fst
#print axioms Zigolean.MemoryBridge.mem_pairIds_snd
#print axioms Zigolean.MemoryBridge.pairIds_cons
#print axioms Zigolean.MemoryBridge.Ptr.Readable.cells_congr
#print axioms Zigolean.MemoryBridge.Ptr.Readable.same_cells
#print axioms Zigolean.MemoryBridge.Ptr.inBounds_of_cell
#print axioms Zigolean.MemoryBridge.Ptr.store?_meta
#print axioms Zigolean.MemoryBridge.Ptr.storeByte?_exists
#print axioms Zigolean.MemoryBridge.SinkState.WF_cells_congr
#print axioms Zigolean.MemoryBridge.growCap4Aux_some
#print axioms Zigolean.MemoryBridge.maxUsize_div4
#print axioms Zigolean.MemoryBridge.bufGrowCap_some
#print axioms Zigolean.MemoryBridge.writeRangeAux_spec
#print axioms Zigolean.MemoryBridge.copyRangeAux_spec
#print axioms Zigolean.MemoryBridge.copyRange_zero
#print axioms Zigolean.MemoryBridge.copyRangeAux_preserves_readable_before
#print axioms Zigolean.MemoryBridge.copyRange_preserves_readable_before
#print axioms Zigolean.MemoryBridge.sliceAlloc_ok_fields
#print axioms Zigolean.MemoryBridge.sliceAlloc_ok_fresh
#print axioms Zigolean.MemoryBridge.rawFree_alloc_cells
#print axioms Zigolean.MemoryBridge.newAsciiString_stores_succeed
#print axioms Zigolean.MemoryBridge.unicodeKind_layout

#check Zigolean.MemoryBridge.fusedBoundary_preserves
#check Zigolean.MemoryBridge.scratchEnsure_ok_spec
#check Zigolean.MemoryBridge.bytesSink_resize_fail_forgets
#check Zigolean.MemoryBridge.dictSource_pair_success
#check Zigolean.MemoryBridge.acquire_duplicate_not_safe
#check Zigolean.MemoryBridge.MaterializeTransitionAdmissible

end Zigolean.MemoryBridge
