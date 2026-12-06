/-
# Checks for the frozen public entry and the stated target

Commands only: every frozen declaration is `#check`ed, the frozen `rfl`/`decide`
theorems and R8's `releaseClaim`/`trustedCore` are footprint-printed, and the
frozen geometry, dispatch and reference-side controls are `#guard`ed. No
declarations, no `sorry`, no `native_decide`.
-/
import Zigolean.ReleaseFast.Public.Freeze
import Zigolean.ReleaseFast.Public.Target
import Zigolean.ReleaseFast.Public.NativeBridgeCounterexample
import Zigolean.ParserProof.Agreement.ContractEntry
import Zigolean.ParserProof.Agreement.ContractLoops

namespace Zigolean.ReleaseFast.Public

/-! ## Frozen record -/

#check EntryChain
#check frozenEntryChain
#check frozenEntryChain_walks
#check frozenEntryChain_symbols
#check frozenEntryChain_eq

#check emptyGuard
#check polGuard
#check nopolGuard
#check dispatchArm_empty_iff
#check dispatchArm_pol_iff
#check dispatchArm_nopol_iff
#check dispatchArm_total

#check DispatchFreeze
#check frozenDispatch
#check frozenDispatch_eq

#check padBefore_eq
#check padAfter_eq
#check sentinelCount
#check sentinelCount_eq
#check entry_array_slots
#check staged_ep_slots
#check compiledEpSlots
#check compiledXpSlots
#check compiledEntSlots
#check compiledScratchBytes
#check compiledWindowBytes
#check compiledSlots_eq
#check window_length
#check window_zero_pad
#check window_document_copy
#check stageBytes_shape

#check BuildFreeze
#check frozenBuild
#check frozenBuild_eq
#check frozenBuild_defines
#check limitsDefault_eq
#check limitsMaxInput
#check limitsMaxDepth
#check limitsMaxTokens
#check limitsCapacity
#check adapterCap_eq
#check abiSelection
#check abiSelection_eq
#check noRuntimeFallback
#check callTraceSteps
#check callTraceSteps_eq

#check helperSymbols
#check helperSymbols_eq
#check helperSignatureTable
#check helperSignatureTable_length

#check R7Objects
#check r7Fast
#check r7Fast_eq
#check r1WalkObject_not_r7
#check r1Archive_not_r7
#check ArchiveComposition
#check frozenArchiveComposition
#check frozenArchiveComposition_eq

#check nopolPolicyArgument
#check nopolPolicyArgument_eq
#check polPolicyArgument
#check polPolicyArgument_eq

#check r8BoundarySurface
#check r8BoundarySurface_holds
#check r8ScoredInterface
#check r8ReleaseClaim
#check r8TrustedCore

/-! ## Target and obligation map -/

#check nativeOk
#check refOk
#check nativeRefuses
#check refRefuses
#check publicTargetAt
#check publicTarget
#check publicTargetAssumptions
#check publicTargetAssumptions_subset
#check publicTargetStatus
#check publicTargetStatus_eq
#check refAccepts
#check sampleAccept
#check sampleRefuse
#check PublicObligation
#check ObligationOwner
#check ObligationOwner.file
#check ObligationStatus
#check ObligationRow
#check obligationRows
#check obligationMap_complete
#check obligationMap_ids_distinct
#check obligationMap_anchors_nonempty
#check obligationMap_open_owners
#check obligationMap_open_count
#check obligationMap_assumed_count
#check obligationMap_owners_eq
#check obligationMap_owner_files_eq

/-! ## The target at a concrete input, and the anchors it consumes -/

#check Zigolean.ReleaseFast.Public.publicTarget
#check (Zigolean.ReleaseFast.Public.publicTargetAt
  Zigolean.ReleaseFast.Public.sampleAccept)
#check Zigolean.ParserProof.Agreement.Entry.walk_contract
#check Zigolean.ParserProof.Agreement.Entry.walkNopol_contract
#check Zigolean.ParserProof.Agreement.Entry.walkPol_contract
#check Zigolean.ParserProof.Agreement.Body.walkBody_contract
#check Zigolean.ReleaseFast.Body.StagedBodySafe
#check Zigolean.ReleaseFast.Body.StagedPrefilterSound
#check Zigolean.ParserProof.ReferenceFull.TokenAligned
#check Zigolean.ParserProof.ReferenceFull.pinErrorFull
#check Zigolean.ReleaseFast.Staging.staged_scoredPre
#check Zigolean.ReleaseFast.Boundary.PublicSuccess
#check Zigolean.ReleaseFast.Boundary.publicExactRejection
#check Zigolean.ReleaseFast.Release.measuredFast

/-! ## Public native entry -/

#check LeanLLVM.JSON.parseBytesNativeTape
#check LeanLLVM.JSON.nativeTapeRun
#check LeanLLVM.JSON.decodeNativeOut
#check LeanLLVM.JSON.producerRefusal
#check LeanLLVM.JSON.recordToken
#check LeanLLVM.JSON.readWord
#check LeanLLVM.JSON.recordOffset
#check noNativeEntryBridge

/- The producer's status word maps to `ParseError` as `producerRefusal` states:
1 invalid (with the reason word), 2 inputTooLong, 3 depthExceeded, and every
other status outOfCapacity. -/
#guard (LeanLLVM.JSON.producerRefusal 1 2 0 0x41 0 ==
  .invalid (.unexpectedByte 0 0x41))
#guard (LeanLLVM.JSON.producerRefusal 2 0 0 0 0 == .inputTooLong)
#guard (LeanLLVM.JSON.producerRefusal 3 0 0 0 0 == .depthExceeded)
#guard (LeanLLVM.JSON.producerRefusal 4 0 0 0 0 == .outOfCapacity)

/- The literal selector carries the keyword: 1 `true`, 2 `false`, and every
other selector `null`. -/
#guard (LeanLLVM.JSON.producerRefusal 1 3 0 0 1 ==
  .invalid (.badLiteral 0 (LeanLLVM.JSON.ByteString.literal
    [0x74, 0x72, 0x75, 0x65])))
#guard (LeanLLVM.JSON.producerRefusal 1 3 0 0 2 ==
  .invalid (.badLiteral 0 (LeanLLVM.JSON.ByteString.literal
    [0x66, 0x61, 0x6c, 0x73, 0x65])))
#guard (LeanLLVM.JSON.producerRefusal 1 3 0 0 0 ==
  .invalid (.badLiteral 0 (LeanLLVM.JSON.ByteString.literal
    [0x6e, 0x75, 0x6c, 0x6c])))

/-! ## Axiom footprints -/

#print axioms Zigolean.ReleaseFast.Public.dispatchArm_total
#print axioms Zigolean.ReleaseFast.Public.window_length
#print axioms Zigolean.ReleaseFast.Public.stageBytes_shape
#print axioms Zigolean.ReleaseFast.Public.frozenEntryChain_walks
#print axioms Zigolean.ReleaseFast.Public.frozenEntryChain_symbols
#print axioms Zigolean.ReleaseFast.Public.frozenBuild_eq
#print axioms Zigolean.ReleaseFast.Public.r1WalkObject_not_r7
#print axioms Zigolean.ReleaseFast.Public.r1Archive_not_r7
#print axioms Zigolean.ReleaseFast.Public.obligationMap_complete
#print axioms Zigolean.ReleaseFast.Boundary.trustedCore
#print axioms Zigolean.ReleaseFast.Release.releaseClaim
#print axioms noNativeEntryBridge

/-! ## Computed facts -/

#guard Zigolean.ReleaseFast.Staging.padBefore == 3
#guard Zigolean.ReleaseFast.Staging.padAfter == 128
#guard Zigolean.ReleaseFast.Pin.dispatchArm 0 false == .empty
#guard Zigolean.ReleaseFast.Pin.dispatchArm 0 true == .pol
#guard Zigolean.ReleaseFast.Pin.dispatchArm 3 false == .nopol
#guard Zigolean.ReleaseFast.Staging.stageBytes 4 == 1139
#guard (Zigolean.ReleaseFast.Staging.paddedWindow [0x74] 1).length == 129
#guard (Zigolean.ReleaseFast.Public.refAccepts
  Zigolean.ReleaseFast.Public.sampleAccept) == true
#guard (Zigolean.ReleaseFast.Public.refAccepts
  Zigolean.ReleaseFast.Public.sampleRefuse) == false
#guard decide (Zigolean.ReleaseFast.Public.sampleAccept.size ≤
  LeanLLVM.JSON.Limits.default.maxInput)

end Zigolean.ReleaseFast.Public
