# JSON memory safety: the proved fragment and its boundary

**Base revision:** `c44aac616f612c9cb75b151ad554e92cfebeb746`.

This record states what the Lean development proves about memory safety in the
JSON path, what the native harness observes, and what remains opaque. It does
not claim memory safety for a whole JSON document, a whole walk, a whole
parser, C staging, or a compiled program. The writer result is scoped to the
modelled body and its reachable configurations, not a caller's own accesses.
It gathers three companion records: the pointer inventory
[`json-memory-safety.md`](json-memory-safety.md), its audit
[`json-surface-memory-audit.md`](json-surface-memory-audit.md), and the native
evidence note
[`zigolean-json-native-memory-evidence.md`](zigolean-json-native-memory-evidence.md).

## What is proved

The interface in `Zigolean/Semantics/Exec/MemSafe.lean` is parametric over a
reachability relation. `MemSafe reach memBad c` says that every configuration
reachable from `c` under `reach` is not a `memBad` terminal. `MemFaultTerminal`,
`Reachable` and `NoMemFault` instantiate it at the executable core machine, and
`memSafe_of_reach` carries the predicate across one relation step when the
relation composes. `noMemFault_of_reachable` is the reachability closure, and
`noMemFault_of_reachesNormal` turns a finite run to a normal terminal into
`NoMemFault`. `CheckedPtrWrite` and `CheckedPtrRead` are the fault-query forms
of a pointer write and read; `checkedPtrWrite_iff` and `checkedPtrRead_iff` say
each is equivalent to the existence of a successful pointer write or read.

`Zigolean/Writer/MemSafe.lean` instantiates the interface at the extended
machine. `EReachable` is finite extended reachability; `EMemFaultTerminal`
identifies a memory-fault control; `ENormalTerminal` is a done or returned
control; `ENoMemFault` is `MemSafe EReachable EMemFaultTerminal`. `esteps_trans`,
`ereachable_refl` and `ereachable_trans` supply bounded-run composition,
zero-step reachability and reachability composition; `enoMemFault_of_reachable`
propagates a safe start; `EReachesNormal` and `enoMemFault_of_reachesNormal`
turn a run to a normal terminal into the universal statement.

The proved writer result is `pushRec_noMemFault`: from any `PushRecPre` state,
the initial configuration built from the environment and heap arguments and the
statement expression `toEStmt pushRecBody` has `ENoMemFault`. The proof obtains
a normal-terminating run from `pushRec_total_correct` and applies
`enoMemFault_of_reachesNormal`; `pushRec_fixture_noMemFault` is the same
statement at the writer fixture. The scope is that initial configuration: not
the caller's argument evaluation, not the call instruction, not the enclosing
frames, and not the callers' own `ep`/`xp`/`win`/`doc` accesses.

`Zigolean/Writer/Callers/MemSafe.lean` carries the statement to the two object
call sites. `openObject_noMemFault` and `objectLoop_noMemFault` start from a
caller state with `pu < n`, `n < 2 ^ 30` and room for the record (the emitter
also requires the close, colon or comma tag), obtain a normal-terminating run
from the recorded caller contract, and conclude `ENoMemFault` at the writer's
initial configuration. `openObject_fixture_noMemFault` and
`objectLoop_fixture_noMemFault` are the fixture instances. This is still only
the writer body's reachable set, not the callers' own accesses.

## Tape extent and offset bounds

`Zigolean/ReleaseFast/Public/TapeArithmetic.lean` proves the Lean tape model's
`Nat` arithmetic, with `PushRecPre` from `Zigolean/Writer/PushRecDefs.lean`.
`objectExtent count` is the packed extent `16 + 8 * count`; `publicCapacity` is
the reference token limit; `fitsU64 n` says `n` is at most the 64-bit size
maximum. The image identities
`objectImage_extent` and `objectImage_size_sourceCount` give the extent of a
written object, and `publicCapacity_fitsU64` and `objectExtent_fitsU64` keep
both within 64-bit representable arithmetic.

The record-offset facts bound each record: `recordOffset_add_eight_le_objectExtent`
puts a record's eight bytes inside the object extent,
`recordOffset_add_eight_fitsU64` keeps that end representable under the capacity
bound, and
`objectImage_recordOffset_in_bounds` and `objectImage_fitsU64` transfer the
in-bounds and representability facts to the written image, the latter under the
same bound. For the public writer preconditions,
`pushRecPre_slot_range` bounds the slot at the cursor,
`pushRecPre_slot_writeFault_none` and `pushRecPre_slot_writeFault_none_shift`
show the cursor write reports no fault, `pushRecPre_prefix_checked` gives every
prefix read as checked, and `pushRecPre_capacity_fitsU64` combines the extent,
offset and allocation facts under the caller's capacity and extent hypotheses.

The module's boundary is part of its statement. It proves `Nat` arithmetic of
the Lean tape model only: not the compiled C adapter's size_t expression
(`tape_abi.c:143-147`), not an extent derived from a native object. The
hypotheses `capacity ≤ publicCapacity` and `fitsU64 a.extent` are caller
obligations rather than `PushRecPre` fields.

## Per-model coverage

The JSON code is modelled four separate ways, and the facts below hold in each
model separately.

**Tape model.** `PushRecPre.checkedPtrWrite` and `PushRecPre.checkedPtrRead`
(`Zigolean/JsonSurface/Memory.lean`) are `PtrDesc`/`Ptr` facts over `Heap`: a
`PushRecPre` state gives a checked write at the writer's cursor and a checked
read of the count cell, which `checkedPtrWrite_iff` and `checkedPtrRead_iff`
turn into successful pointer operations.

**List-index model.** `PhasePre.doc_lt`, `PhasePre.win_lt`,
`PhasePre.getD_agree`, `PhasePre.xp_slot_lt`, `PhasePre.ep_slot_lt` and
`PhasePre.epAt_of_slot` are list-length bounds for the total-index reads of the
document, the padded window, `xp` and `ep`; `PhasePre.getD_agree` ties the
document and window bytes at the same position.

**Snapshot model.** `Region.within_trans`, `Region.within_byte`,
`Region.within_word32` and `Region.within_word64` give region arithmetic;
`Layout.readable_mono` and `Layout.writable_mono` give permission
monotonicity; `World.doc_readable_byte`, `World.win_readable_byte`,
`World.xp_readable_word32`, `World.ep_readable_word32` and
`World.scratch_writable` give the `Mem` permissions on the named subregions. The
extern preconditions' containment is `StringBodyPre.xp_word_within`,
`StringBodyPre.body_within`, `ValidateBodyPre.xp_word_within` and
`ValidateBodyPre.body_within`; containment only, since `Mem` permissions have no
monotonicity of their own.

**`Slice` and `loadByte` model.** `evalE_loadByte_of_read` and
`evalE_loadByte_of_checked` state that a successful or checked slice read is the
`loadByte` result.

No correspondence is proved between these models, and the snapshot-to-compiled
correspondence remains the assumption in
`Zigolean/ParserProof/SourceModel/Layout.lean`. A fact from one model therefore
does not transfer to another, and none of them is a `NoMemFault` statement.

## Opaque boundary

Outside the proved fragment stand:

- the five `llzig_*` externs — `llzig_string_body`, `llzig_gap_recover`,
  `llzig_body_scan`, `llzig_source_offset` and `llzig_validate_body` — whose
  bodies are trusted C;
- C staging (`tape_flat.c`), which is not in this repository;
- the raw native walk and the five exported entry symbols of the compiled Zig
  build (`walk_parity.zig:13-14`, `walk_matched.zig:26-28`);
- the compiled executable and every source-to-native correspondence.

`Zigolean/ReleaseFast/Safety/Boundary.lean:39-43` registers the five
source-to-native obstacles (extern bodies, C memory and ABI fidelity, stock Zig
transcription, the compile-time-only entry selection with no runtime fallback,
and the writer contract at the staged capacity).
No cross-model, whole-walk, whole-parser or compiled-executable `NoMemFault` is
claimed here, and `Zigolean/ReleaseFast/Release/RELEASE.md` is unchanged by this
record and is not strengthened by it.

## Native evidence

The runtime evidence lives in
`Zigolean/ReleaseFast/Release/checks/native-memory-harness.c` and its driver
`native-memory-evidence.sh`. It calls the public C entry
`leanllvm_json_tape_flat` with a caller-owned tape and canary.

- **Corpus.** The 42-row corpus produced byte-identical observation streams in
  all four lanes, sha256
  `7ea4cd8f69e17b4c5db9bc89ad65c61db729722d758e9e9d08fbef9203d83003`, with no
  ASan report.
- **Mutation.** 4096 mutants at seed `1315423911` gave `accepted=64`; the
  supplementary 5000-mutant run gave `accepted=81`, with the canary and record
  spans holding in both.
- **Padcut control.** Removing the staging pad makes the sanitized lane report
  an ASan read at `tape_flat.c:420`, so the detector fires on a real
  out-of-document access.
- **Strict UB.** The `--strict-ub` lane exits red at the known `ctz` site,
  confirming the residual below is reachable.

This is runtime evidence, not a proof. The evidence limits are those of the
sanitized C translation units only (the Zig arm runs at `ReleaseSafe`, without
shadow memory); ASan sees allocator redzones only, since the one-byte-short
control stayed green and a sub-redzone overread would be invisible; the inputs
are finite and deterministic; the evidence comes from one host and CPU; only
the `tape_flat` fast path at `cap = n` is exercised; there is no
MemorySanitizer or ThreadSanitizer coverage and no libFuzzer.

## Residual risk

`ctz(0)` remains a compiler-contract risk. `__builtin_ctzll(0)` is undefined
behaviour at `entry.c:117` (`s1f_ke_b3`) and `escape.c:78` (`xl_batch`), and the
mutation lane also reaches `escape.c:76-77`. The code relies on the x86
`tzcnt(0) = 64` result, which is not guaranteed by the C contract; the UBSan
diagnostic is observed in instrumented builds only. It is not fixed because
changing the mask would change pinned release semantics. The risk therefore
stands in the shipped `-O3` build, and this record makes no all-input statement
about it.
