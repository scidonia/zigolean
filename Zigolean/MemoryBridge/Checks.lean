/-
Concrete witnesses and the axiom census for the memory bridge.

The witnesses instantiate the input-buffer boundary, the converter's empty
scratch state, the private bytes resize success/failure, the presized dict
creation, the sink release/take, and the compact-Unicode extent contract.  The
`#print axioms` block is the evidence census: every listed declaration must
report only `propext`, `Classical.choice` and `Quot.sound` (or no axioms).
-/
import Zigolean.MemoryBridge.Register
import Zigolean.CPython.PrivateChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython
open Zigolean.Theory.ZigSubset.MemoryModel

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

#check Zigolean.MemoryBridge.fusedBoundary_preserves
#check Zigolean.MemoryBridge.scratchEnsure_ok_spec
#check Zigolean.MemoryBridge.bytesSink_resize_fail_forgets
#check Zigolean.MemoryBridge.dictSource_pair_success
#check Zigolean.MemoryBridge.acquire_duplicate_not_safe

end Zigolean.MemoryBridge
