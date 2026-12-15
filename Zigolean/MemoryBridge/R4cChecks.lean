/-
R4c obligation ledger, witnesses and axiom census.

The item reduces the builder/input/parser source wall manifest by
source-encoding and denoting three builder scalar slices, corrects the six
adapter-parity-shifted `zigolean_json_ext.zig` wall ranges, and advances the
multiplicity-aware dict and raw-payload/release bridge.  Residual walls are
recorded explicitly in the ledger below.
-/
import Zigolean.MemoryBridge.R4bChecks
import Zigolean.MemoryBridge.DictMultiplicity
import Zigolean.MemoryBridge.RawPayloadBridge
import Zigolean.Theory.ZigSubset.SourceClosure.BuilderScalars
import Zigolean.Theory.ZigSubset.SourceClosure.Checks

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.MemoryBridge
open Zigolean.CPython

def r4cObligations : List R4bObligation :=
  [ ⟨"R4c-SRC-1", "sourceClosure", "proved",
      "SourceClosure.BuilderScalars: utf8SeqLen, utf8SeqCp, unicodeWidth pinned, encoded, guarded, wf and denoted"⟩
  , ⟨"R4c-SRC-2", "sourceWalls", "proved",
      "BuilderSourceWalls.builderInputWalls 50 -> 47 rows; six json_ext ranges corrected to current source"⟩
  , ⟨"R4c-DICT-1", "dictOwnership", "proved",
      "DictMultiplicity.dictInsert_multiSafe / knownHashSetItem_contract_multiSafe / knownHash_err_multiSafe"⟩
  , ⟨"R4c-DICT-2", "refcounts", "proved",
      "DictMultiplicity.dictSource_pair_success_multiSafe / dictSource_pair_failure_multiSafe use decRefOne/releaseOne occurrence counts"⟩
  , ⟨"R4c-PAYLOAD-1", "inputBuffer", "proved",
      "RawPayloadBridge: PayloadSource, Mem.ofRawPayload, WF, bytearray query contracts, getBuffer acquisition, one-borrow release"⟩
  , ⟨"R4c-WALL-1", "dictOwnership", "wall",
      "Heap.dictReplace under multiplicity ownership remains unproved; duplicate-key replace and pair loop stay under DictRefs Safe"⟩
  , ⟨"R4c-WALL-2", "inputBuffer", "external",
      "RawPayloadBridge.rawPayloadResidualWalls (5): PyObject has no bytearray/memoryview payload constructor, BufferLength exactness is not extended, last-reference release still erases the cell (C3Model.releaseOne_erases_cell_wall), C3 raw-pointer posts and arbitrary owned-token posts remain open; rawPayload_release_contract is a parallel conjunction with no image-to-invocation heap correspondence"⟩
  , ⟨"R4c-WALL-3", "sourceWalls", "wall",
      "BuilderSourceWalls.builderInputWalls 47 residual rows: 39 zigolean_dom.zig builder/utf8/aggregate/KeyCache rows, 7 zigolean_json_ext.zig input/parser helper/extern rows and 1 zigolean_fused_ext.zig extern boundary row remain anchored"⟩ ]

theorem r4cObligation_ids_distinct :
    (r4cObligations.map (fun o => o.id)).Nodup := by decide

theorem witness_source_wall_count_47 :
    builderInputWalls.length = 47 ∧
      builderInputWalls.all (fun w => w.startLine ≤ w.endLine) = true := by
  refine ⟨builderInputWalls_count, ?_⟩
  decide

theorem witness_dict_insert_duplicate :
    let s : Invocation := (sampleInvocation.acquire 1).acquire 1
    Invocation.MultiSafe sampleSingletons s ∧
      Invocation.MultiSafe sampleSingletons (s.dictInsert 7 3 6) :=
  witness_dictInsert_multiSafe_duplicate

theorem witness_raw_payload_bridge :
    rawPayloadResidualWalls.length = 5 ∧
      (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1).WF ∧
      sampleSpanRead (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
        (rawPayloadPtr 9) = some (rawPayloadPtr 9, 4) ∧
      sampleReleaseBuffer (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
        (rawPayloadPtr 9) =
        some (Mem.ofRawPayload 9 witnessRawPayloadSource 1 0) := by
  refine ⟨by decide, ?_⟩
  have h := witness_rawPayload_four
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

#print axioms r4cObligations
#print axioms r4cObligation_ids_distinct
#print axioms witness_source_wall_count_47
#print axioms witness_dict_insert_duplicate
#print axioms witness_raw_payload_bridge

#print axioms Invocation.safeOfMultiSafeDedup
#print axioms dictInsert_multiSafe
#print axioms knownHashSetItem_contract_multiSafe
#print axioms knownHash_err_multiSafe
#print axioms dictSource_pair_success_multiSafe
#print axioms dictSource_pair_failure_multiSafe
#print axioms witness_dictInsert_multiSafe_duplicate
#print axioms PayloadSource
#print axioms rawPayloadCell
#print axioms rawPayloadPtr
#print axioms Mem.ofRawPayload
#print axioms ofRawPayload_WF
#print axioms ofRawPayload_cells_some
#print axioms allInitB_rawPayloadCell
#print axioms sampleSpanRead_rawPayload
#print axioms sampleGetBuffer_rawPayload
#print axioms rawPayload_byteArray_realization
#print axioms rawPayload_getBuffer_realization
#print axioms rawPayload_release_step
#print axioms rawPayload_release_contract
#print axioms rawPayloadResidualWalls
#print axioms rawPayloadResidualWalls_nonempty
#print axioms witness_rawPayload_four

end Zigolean.MemoryBridge
