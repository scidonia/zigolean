/-
The N4 boundary register: exact source anchors, the obligation areas this
bridge formalizes, the external CPython/compiler/libc assumptions, and the
statement walls found while connecting M1/C1-C7 to the shipped sources.

This is a register, not a completeness theorem for M2-M4.  Every item whose
proof lives in a sibling module carries that theorem's name; items that remain
caller or external obligations stay `conditional`, `open`, `wall`, or
`external`.  In particular the C2 ownership set is a single-owner identity set,
while the shipped fused builder can hold two independent owned references to a
cached key or singleton; the counterexample below is kernel-checked.  C3's
borrowed-span and buffer-release contracts also return no extent/provenance or
token identity, so their source-level strengthening is explicit in
`InputBuffer`/`BytesSink` rather than silently assumed.
-/
import Zigolean.CPython.Private
import Zigolean.MemoryBridge.InputBuffer
import Zigolean.MemoryBridge.LocalAlloc
import Zigolean.MemoryBridge.BytesSink
import Zigolean.MemoryBridge.UnicodeStorage
import Zigolean.MemoryBridge.DictRefs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython

/-! ## Source anchors -/

/-- One shipped source anchor: path, symbol, and the sha256 of the pinned file
as this bridge read it. -/
structure SourceAnchor where
  path : String
  symbol : String
  sha256 : String
deriving Repr, DecidableEq

def sourceAnchors : List SourceAnchor :=
  [ ⟨"python/src/zigolean_dom.zig", "allocSlice/Scratch/Fused",
      "465b4a97e16828ffa53bd9b8695ebe493914060ff46a6466a633c941989ea345"⟩
  , ⟨"python/src/zigolean_json_ext.zig", "docView/BytesSink/pyDumps",
      "c8bf059934f203500cacde914dfc981a98b91210015a569611a6dd923254bdab"⟩
  , ⟨"python/src/zigolean_fused_ext.zig", "materialize/validUtf8",
      "ff1be71d42af04018fdac3669c117f67583fee0ebbbb60d93472477c5f719ac1"⟩
  , ⟨"python/src/zigolean_dumps.zig", "Buffer.ensure/Buffer.deinit",
      "113ba1698843616d5ba54f739a83f26ca2895cd036c8a448fcd90a2ed9fee4b4"⟩
  , ⟨"python/src/zigolean_sink.zig", "Fused/Sink events",
      "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a"⟩ ]

/-- The pinned file hashes are sha256-shaped (64 lowercase hex characters).
This is a textual pin, not a compiler-faithfulness claim. -/
theorem sourceAnchors_sha256_shaped :
    sourceAnchors.all (fun a => a.sha256.length == 64) = true := by decide

theorem sourceAnchors_paths_distinct :
    (sourceAnchors.map (fun a => a.path)).Nodup := by decide

/-! ## Obligation areas and status -/

inductive ObligationArea where
  | inputBuffer | localAlloc | privateResize | unicodeStorage | dictOwnership
  | refcounts | exceptions | ffiBoundary | compilerBoundary
deriving DecidableEq, Repr

inductive Status where
  | proved | conditional | open | wall | external
deriving DecidableEq, Repr

structure Obligation where
  id : String
  area : ObligationArea
  status : Status
  evidence : String
deriving Repr, DecidableEq

def obligations : List Obligation :=
  [ ⟨"N4-IB1", .inputBuffer, .conditional,
      "InputBuffer.fusedBoundary_preserves (ParserAdmissible premise)"⟩
  , ⟨"N4-IB2", .inputBuffer, .conditional,
      "InputBuffer.docView_fail_preserves_input (InputOps.Admissible premise)"⟩
  , ⟨"N4-IB3", .inputBuffer, .open,
      "ParserAdmissible for the shipped fused materialize is not proved"⟩
  , ⟨"N4-LA6", .localAlloc, .open,
      "Sink.grow two-allocation rollback and dumps.Buffer.ensure are not modelled"⟩
  , ⟨"N4-LA1", .localAlloc, .proved, "LocalAlloc.m1Alloc_admissible"⟩
  , ⟨"N4-LA2", .localAlloc, .proved, "LocalAlloc.sliceAlloc_ok_spec"⟩
  , ⟨"N4-LA3", .localAlloc, .proved, "LocalAlloc.copyLoop_spec"⟩
  , ⟨"N4-LA4", .localAlloc, .proved, "LocalAlloc.scratchEnsure_ok_spec"⟩
  , ⟨"N4-LA5", .localAlloc, .proved, "LocalAlloc.scratchDeinit_spec"⟩
  , ⟨"N4-PR1", .privateResize, .conditional,
      "BytesSink.bytesSink_resize_ok_safe (PrivateBytesPre)"⟩
  , ⟨"N4-PR2", .privateResize, .conditional,
      "BytesSink.bytesSink_resize_fail_forgets (PrivateBytesPre)"⟩
  , ⟨"N4-US1", .unicodeStorage, .conditional,
      "UnicodeStorage.newAsciiString_write_bounds (UnicodeStorageAt)"⟩
  , ⟨"N4-US2", .unicodeStorage, .conditional,
      "UnicodeStorage.newUnicodeKnown_write_bounds (UnicodeStorageAt)"⟩
  , ⟨"N4-US3", .unicodeStorage, .proved,
      "UnicodeStorage.unicodeNew_failure_no_write"⟩
  , ⟨"N4-DO1", .dictOwnership, .conditional,
      "DictRefs.dictSource_pair_success (fresh unique key)"⟩
  , ⟨"N4-DO2", .dictOwnership, .conditional,
      "DictRefs.dictSource_pair_failure (private dict error)"⟩
  , ⟨"N4-RC1", .refcounts, .wall,
      "Register.acquire_duplicate_not_safe (C2 set has no multiplicity)"⟩
  , ⟨"N4-RC2", .refcounts, .proved,
      "BytesSink.sinkRelease_safe / sinkTake_safe"⟩
  , ⟨"N4-EX1", .exceptions, .proved,
      "BytesSink.sinkRelease_safe (errRefs exclusion)"⟩
  , ⟨"N4-EX2", .exceptions, .conditional,
      "DictRefs.dictSource_pair_failure (error-slot hypothesis)"⟩
  , ⟨"N4-FF1", .ffiBoundary, .conditional,
      "InputBuffer.InputOps.Admissible external CPython calls"⟩
  , ⟨"N4-FF2", .ffiBoundary, .wall,
      "Register.bytesAsString_raw_not_tied"⟩
  , ⟨"N4-FF3", .ffiBoundary, .wall,
      "Register.bufferRelease_token_not_functional"⟩
  , ⟨"N4-CB1", .compilerBoundary, .external,
      "X3 stock Zig compiler / LLVM not formalized"⟩ ]

theorem obligations_cover_areas (a : ObligationArea) :
    obligations.any (fun o => o.area == a) = true := by
  cases a <;> decide

theorem obligation_ids_distinct :
    (obligations.map (fun o => o.id)).Nodup := by decide

theorem obligations_not_all_unproved :
    obligations.all (fun o => o.status != .proved) == false := by decide

/-! ## External assumptions -/

inductive ExternalSystem where
  | zigCompilerLLVM | cpythonInterpreter | platformAllocatorLibc | machine
  | stockZigTranscription
deriving DecidableEq, Repr

structure ExternalAssumption where
  system : ExternalSystem
  statement : String
deriving Repr, DecidableEq

def externalAssumptions : List ExternalAssumption :=
  [ ⟨.zigCompilerLLVM,
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"⟩
  , ⟨.cpythonInterpreter,
      "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline"⟩
  , ⟨.platformAllocatorLibc,
      "malloc/free and the platform allocator satisfy the M1 local allocation and free contract"⟩
  , ⟨.machine,
      "the x86-64 SysV calling convention, pointer encoding and little-endian integer representation hold"⟩
  , ⟨.stockZigTranscription,
      "the audited source text is the pinned stock Zig text with the recorded sha256"⟩ ]

theorem externalSystems_cover (x : ExternalSystem) :
    externalAssumptions.any (fun a => a.system == x) = true := by
  cases x <;> decide

theorem external_statements_nonempty :
    externalAssumptions.all (fun a => decide (a.statement ≠ "")) = true := by decide

/-! ## Statement walls with kernel-checked counterexamples -/

/-- C2's owned set is a set of identities.  Two `Py_INCREF`s of the same id
therefore produce a duplicate `owned` list and leave `Invocation.Safe`; the
shipped fused builder does exactly that for a cached key or an immortal
singleton pushed twice.  This is a genuine model limitation, not a source bug,
and is why the refcount bridge treats `sinkTake`/slot ownership one reference at
a time. -/
theorem acquire_duplicate_not_safe {S : Singletons} {s : Invocation} {o : ObjId} :
    ¬ Invocation.Safe S ((s.acquire o).acquire o) := by
  intro hsafe
  have hown : ((s.acquire o).acquire o).owned = o :: o :: s.owned := by
    simp [Invocation.acquire]
  have hnd := hsafe.1.2.2.1
  rw [hown] at hnd
  exact (List.nodup_cons.mp hnd).1 (by simp)

/-- C3's `PyBytes_AsString` success post returns any raw `Nat` as the borrowed
pointer; it does not tie that value to the source cell, its extent, or a
readable M1 location.  The source bridge therefore states `SpanGood` and
`Readable` itself rather than reading them out of C3. -/
theorem bytesAsString_raw_not_tied {E : Env} {s : Invocation} {o : ObjId} {p : Nat}
    (hpre : ∃ bt : Bytes, CellIs s o (.bytes bt)) :
    (bytesAsString E).postOk s [.obj (some o)] (.raw p) [] s := by
  unfold bytesAsString
  exact ⟨p, rfl, rfl⟩

/-- C3's `PyBuffer_Release` success post names *some* owned, non-exception
object; it does not require the released object to be the one the view token
acquired.  The same view argument can therefore justify two different release
states.  `InputBuffer`'s `releaseBuffer` contract strengthens this with token
provenance and generation. -/
theorem bufferRelease_token_not_functional {E : Env} {s : Invocation}
    {o₁ o₂ : ObjId} (h₁ : o₁ ∈ s.owned) (h₁e : o₁ ∉ s.errRefs)
    (h₂ : o₂ ∈ s.owned) (h₂e : o₂ ∉ s.errRefs) :
    (bufferRelease E).postOk s [.num 0] .null [] (s.release o₁) ∧
      (bufferRelease E).postOk s [.num 0] .null [] (s.release o₂) := by
  constructor
  · unfold bufferRelease
    exact ⟨o₁, h₁, h₁e, rfl, rfl⟩
  · unfold bufferRelease
    exact ⟨o₂, h₂, h₂e, rfl, rfl⟩

/-- C4's private resize post is only available under the caller-side
`PrivateBytesPre`: the interface also carries `Invocation.Unshared` and
`Invocation.KeyFree`.  `BytesSink` makes those caller obligations explicit. -/
theorem privateBytesPre_has_contract {E : Env} {s : Invocation} {o : ObjId} {n : Int}
    (h : PrivateBytesPre E s o n) :
    (bytesResize E).pre s [.obj (some o), .num n] ∧
      Invocation.Unshared s o ∧ Invocation.KeyFree s o :=
  ⟨h.contract, h.unshared, h.keyFree⟩

/-! ## North-star gap status -/

inductive NorthStarMemoryItem where
  | M2 | M3 | M4
deriving DecidableEq, Repr

inductive NorthStarStatus where
  | allClosed | sourcePartial | sourceBlocked
deriving DecidableEq, Repr

/-- M2-M4 are deliberately not claimed complete: M2 needs the parser/encoder
source refinements, M3 the allocator/CPython buffer/private-layout contracts,
and M4 the FFI/ABI non-vacuity over the external systems. -/
def northStarStatus : NorthStarMemoryItem → NorthStarStatus
  | .M2 => .sourcePartial
  | .M3 => .sourcePartial
  | .M4 => .sourceBlocked

theorem northStar_not_complete (x : NorthStarMemoryItem) :
    northStarStatus x ≠ .allClosed := by
  cases x <;> decide

end Zigolean.MemoryBridge
