# JSON access coverage: the selected Zig entry

Base revision `bee482abce3811e20a1d8850fae645bd4c2957ee`.

This page is the coverage matrix for the selected all-Zig entry
(`Zigolean/ReleaseFast/Differential/public-build-zig-entry.sh`). It inventories
every reachable parser access, extern and linker-provided fallback, classifies
each row, and names the checked partial result in
`Zigolean/ParserProof/Compiled/Coverage.lean`. It is an inventory plus
dispositions, not a proof of the selected entry's behavior. No row is called
safe unless a cited theorem closes it under stated premises, and no whole-entry
or whole-JSON claim is made.

The candidate archive replaces the pinned adapter, entry, staging, escape-list,
classifier, UTF-8 and helper objects with Zig objects and keeps two pinned C
members, `tape_native.o` and `escape_candidate.o`. The reachable set and the
residual table below are the build record's, not an assumption:
`Zigolean/ReleaseFast/Differential/checks/verify-zig-entry.sh:289` rejects any
other residual non-Zig closure.

## 1. The selected entry's reachable objects

| Object | Source | Role |
| --- | --- | --- |
| `zig_entry.o` | `Zigolean/ReleaseFast/Export/tape_native.zig` | `leanllvm_json_tape_native` public adapter |
| `entry_zig.o` | `Zigolean/ReleaseFast/Export/tape_entry.zig` | the five `leanllvm_json_entry_*` emitters |
| `staging_zig.o` | `Zigolean/ReleaseFast/Export/tape_flat.zig` | `leanllvm_json_tape_flat_zig` staging |
| `escape_zig.o` | `Zigolean/ReleaseFast/Export/tape_escape.zig` | `leanllvm_json_escape_list` |
| `s1_zig.o` | `Zigolean/ReleaseFast/Export/tape_s1.zig` | `leanllvm_json_s1_masks` classifier |
| `utf8_zig.o` | `Zigolean/ReleaseFast/Export/tape_utf8.zig` | `leanllvm_json_utf8` verdict |
| `helpers_zig.o` | `Zigolean/ReleaseFast/Export/tape_helpers.zig` | `llzig_body_scan`, `llzig_gap_recover`, `llzig_validate_body` |
| `walk_fast.o` | `json-surface/checks/kernel/json/zig/walk_matched.zig` (`walk.zig`) | the three validate-only walk exports |
| `escape_candidate.o` | `kernel/json/escape.c` (list entry renamed) | `leanllvm_json_escape_expand` |
| `tape_native.o` | `kernel/json/tape_native.c` (includes `tape_walk.c`) | `leanllvm_json_tape` fallback and the C walk |

The scored walk is the `validate_only = true` instance of `walk.zig`
(`walk_matched.zig:8-24`). Its only non-libc undefined symbols are the three
`llzig_*` helpers (`helpers_zig.o`); it does not reference `llzig_string_body` or
`llzig_source_offset`. `staging_zig.o` references `leanllvm_json_tape` on the
fallback branch and `leanllvm_json_escape_list`; `tape_native.o` references
`leanllvm_json_escape_expand`, which pulls `escape_candidate.o` into the
closure.

## 2. Dispositions

"Site" is the source, the created object, or the model declaration. "Lean
statement" is the theorem or definition that covers the row, with its premises
in parentheses.

| Disposition | Meaning |
| --- | --- |
| **proved** | A cited theorem is unconditional given the row's own named premises and is checked in this repository. |
| **conditionally proved** | A cited theorem establishes the row only under a named premise that this record does not discharge. |
| **modeled-only** | A Lean model exists and is not related to the compiled bytes, pointer or object. |
| **opaque native** | No Lean term denotes the unit; at most a contract and a trust label exist. |
| **untested** | No statement exists and none is claimed. |

A row may carry two dispositions when its value is modeled but its store is
not; both are written out rather than folded into "safe". H10 is a note rather
than a disposition: it records a theorem proved for a disjoint configuration and
is excluded from the census buckets.

For the staged rows, the ambient premises are `AdapterPre a`,
`StageRun a (.staged st)`, and the `PhasePre (stagedBase st) (stagedState st)`
that `staged_phasePre` (`Staging/Entry.lean:142`) derives; the initialized-byte
rows also use `InitLink h c (stagedState st)`. A "proved (model)" cell means
proved at that model under those premises, not for the compiled unit.

## 3. Coverage matrix

### (a) `ep` producer and consumer

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| A1 | `Export/tape_flat.zig:393` — padded-window read, four mask words out of `leanllvm_json_s1_masks` | `MaskWords` hypothesis (`Compiled/Production.lean:111`); nearest evidence `s1_masks_refines` (`vendor/…/JsonS1MasksSteps.lean:3891`) is about an IR fixture, not `s1_block.o` | opaque native (hypothesis) |
| A2 | `tape_flat.zig:395-401` — `s`, `e`, `lim64` clamp, `ent[i] = e` | `emittedWord` (`Production.lean:127`); `emittedWord_eq_stage1Word` (`:155`, premises `MaskWords`, `i < blocksOf bs.length`) | conditionally proved (`MaskWords`) |
| A3 | `tape_flat.zig:423` — `leanllvm_json_entry_auto(ent, 0, nblk, ep, 0)` publishes the stream | `emittedPositions` (`:135`); `emittedPositions_eq_stage1Positions` (`:163`, premise `MaskWords`) | conditionally proved (`MaskWords`) |
| A4 | `tape_flat.zig:443` — eight `n` sentinels written from the returned cursor `k` | `emittedPositions_length_eq_cursor` (`:179`, no premise); `EntriesRep.sentinel` through `emitted_entriesRep` (`:234`, premises `EntriesBase`, `MaskWords`) | conditionally proved (`MaskWords`); the model count identity is proved |
| A5 | `Export/tape_entry.zig:58-70` (`emitPos8Block`, `out += popCount`), `:74-97`, `:99-126`, `:128-183` (`emitAuto`'s `k`), `:166-183` (`@popCount m >= auto_pos8_min` at `:173`, `auto_pos8_min = 13` at `:25`) — physical stores | none in Lean for `entry_zig.o`; the vendored refinements (`JsonEntrySteps.lean:3105`, `JsonB3Steps.lean:2019`, `JsonB8Steps.lean:4573`) speak about `Mem`-modelled bodies and are cited, not checked, by I1's published-stream decision | modeled-only (published stream modelled; stores not) |
| A6 | `walk.zig:412,472,481,504,520,531,539,545,559,579,593,599,759` — `ep[k]` reads; body is the pinned inventory, not the vendored file (Q1) | `PhasePre.ep_slot_lt` (`JsonSurface/Memory.lean:236`), `PhasePre.epAt_of_slot` (`:241`), `covered_mem_safe` (`Provenance/Safety.lean:32`) | proved (model); compiled body opaque |
| A7 | consumer `ep[k]` through `Ptr.read?` / `CheckedPtrRead` | `emitted_read_entry` (`Production.lean:260`), `emitted_read_sentinel` (`:269`) — premises `EntriesRep` | proved (model) |
| A8 | consumer guard `flatEpLoad` (`Compiled/Entries.lean:132`) — `v < n` | `emitted_flatGuard_entry` (`Production.lean:290`), `emitted_flatGuard_sentinel` (`:308`) | proved (model) |

### (b) escape list (`xp`/`nxp`)

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| B1 | `tape_flat.zig:406-418` — per-block call to `leanllvm_json_escape_list` when `backslash|ctl ≠ 0`; writes `xp`, advances `nxp` | only `st.nxp ≤ st.xp.length` (`Staging/Run.lean:208` `StagedFields.xpLen`, `Staging/Entry.lean:65` `StagedReadable.xpLength`); the `StageRun` docstring (`Run.lean:150-157`) says the escape-list build is explicitly not modelled | modeled-only (length bound only) |
| B2 | `Export/tape_escape.zig:21-48` (`lanes`), `:50-61` (`emit`, `o[j] = base | ctz`, `k += pc`), `:63-77` (`escapeList` and `@export`) — position values and count | none | modeled-only (no source correspondence) |
| B3 | `tape_escape.zig:14-17` — the C emitter's eight-slot reserve past `*xn` is deliberately not written by the Zig unit | none | modeled-only |
| B4 | `walk.zig:302-303,343-344` — `xp[xj] < pos0(+len)` | `PhasePre.xp_slot_lt` (`Memory.lean:231`); `World.xp_readable_word32` (`:172`, premise `WorldWF`); `StringBodyPre.xp_word_within` (`:85`), `ValidateBodyPre.xp_word_within` (`:106`), `Region.within_word32` (`:60`) | proved (model bounds); extern body opaque |

### (c) staging (allocation geometry, padding, sentinels, capacity/offset, `StageRun`)

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| C1 | `tape_flat.zig:341-347` — `nblk`, `ep_words = nblk*64+8`, `xp_words`, `ent_words`, `scratch_bytes = n+64`, `window_bytes = 3+n+128`, total `bytes` with `+32` slop; constants at `:125-128` | `EntriesBase.capacity` (`Production.lean:74`); `staged_allocPasses` (`Safety/Alloc.lean:45`, premise `AdapterPre`); `blockCount`/`blocksOf` | modeled-only (model arithmetic checked; physical allocation not) |
| C2 | `tape_flat.zig:349-357` — `bytes > maxInt(usize)` overflow, `malloc` failure | `allocPasses`/`StageRun .allocOverflow`/`.allocFail` (`Staging/Run.lean:174-181`); `staged_allocPasses` | proved (model relation) |
| C3 | `tape_flat.zig:361-372` — one allocation, `ent`/`ep`/`xp`/`scratch`/`window` carved at 16-byte alignment, `win = window + 3` | `EntriesBase.aligned4/aligned16/extent` (`Production.lean:74`); no statement relates `@intFromPtr` to the model heap | modeled-only |
| C4 | `tape_flat.zig:375-377` — `pad_before`/`pad_after` zeroed, `data[0..n]` copied to `win+3` | `staged_readable` (`Staging/Entry.lean:93`) `winPad`/`winAgree`/`surface`/`winLength`; `staged_readable_bytes` (`Safety/Access.lean:43`); `paddedWindow_length` | proved (model) |
| C5 | `Staging/Run.lean:188-201` — the `staged` constructor's equalities | `staged_fields` (`Run.lean:216`); `staged_readable` | proved (model relation) |

### (d) tape and count

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| D1 | `walk.zig:144,152,161-168,424` — record write at the writer cursor; body is the pinned inventory | `PushRecPre.checkedPtrWrite` (`Memory.lean:259`, premise `PushRecPre`) | modeled-only (`PtrDesc` model; compiled pointer opaque) |
| D2 | `walk.zig:425,473-478` — count cell read and `count` write | `PushRecPre.checkedPtrRead` (`:275`), `PushRecPre.countWritable` | modeled-only |
| D3 | push forms: container/scalar/literal/string records onto the tape | `Emitted` (`Provenance/Tape.lean:46`), `TokenWithin`/`WordWithin`/`TapeWithin` (`:34,39,43`), `emitted_tokenWithin`, `tapeWithin_push`, `tapeWithin_pushWord` | proved (model) |
| D4 | the `count = capacity` sink abort | `sink_abort_channel` (`Safety/Alloc.lean:68`); `staged_abort_free` (`:57`, premises `AdapterPre`, `StageRun`, config); `TrustedRow.sourceAbortChannel` is a not-crossed row | proved (model channel); compiled abort exposure not crossed |

### (e) input spans

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| E1 | document bytes: `data[0..n]` staging copy and every walk document read | `staged_readable_bytes`; `InitLink.byte_initialized` (`Provenance/HeapLink.lean:76`); `PhasePre.doc_lt` (`Memory.lean:213`); `PhasePre.getD_agree` (`:223`); `World.doc_readable_byte` (`:153`, premise `WorldWF`) | proved (List + heap link models); helper bodies opaque |
| E2 | padded-window reads, including `j < n + 31` and the `n+128` tail | `PhasePre.win_lt` (`:218`); `World.win_readable_byte` (`:162`, premise `WorldWF`); `staged_readable` `winLength`/`winPad`; `StringBodyPre.body_within` (`:94`), `ValidateBodyPre.body_within` (`:115`) | proved (model) |
| E3 | helper `b[...]` reads inside the five `llzig_*` bodies | `StringBodyPre`/`ValidateBodyPre` containment only (`Memory.lean:85-122`) | opaque native |
| E4 | `walk.zig:345,364,383,389` — `c.scratch` read and written | `World.scratch_writable` (`Memory.lean:190`, premises `WorldWF`, length bound) | modeled-only (snapshot permission) |
| E5 | `DenoteExt/Core.lean:619` — `EExpr.loadByte` | `evalE_loadByte_of_read` (`Memory.lean:292`), `evalE_loadByte_of_checked` (`:301`) | modeled-only (`Slice` model) |
| E6 | total-index reads `getD`/`epAt` at real lengths | `PhasePre.doc_lt`/`win_lt`/`xp_slot_lt`/`ep_slot_lt`/`epAt_of_slot` | proved (model) |

### (f) fallback units (the two residual C objects)

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| F1 | `tape_flat.zig:326-327` — `cap < n or max_tokens < n` delegates to `leanllvm_json_tape`; the branch is `StageRun .capacityFallback` when `¬ fallbackPasses` (`Run.lean:165-166`) | branch: `staging_fallback_excluded` (`Run.lean:247`, premise `AdapterPre`); body: none | opaque native (branch modelled, body not) |
| F2 | `tape_native.o` (C, `kernel/json/tape_native.c`) defines `leanllvm_json_tape`; remains in the candidate archive and is reached by `staging_zig.o`'s fallback | none | opaque native |
| F3 | `escape_candidate.o` (C `escape.c`, list entry renamed `…_c_expand_only`) defines `leanllvm_json_escape_expand`; reached by the general walk's decoder, not the validate-only path (`public-build-zig-entry.sh:232-239`) | none | opaque native |
| F4 | `Differential/checks/verify-zig-entry.sh:289` — residual non-Zig closure asserted to be exactly `escape_candidate.o,tape_native.o` | none (a check script, not a kernel term) | opaque native (identity check only) |

### (g) early exits

| ID | Site and direction | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| G1 | `tape_flat.zig:329` — `n > max_input or n > input_bound` | `StageRun .stagingInputTooLong` (`Run.lean:167`); `staging_input_too_long_uninhabited` (`:262`); `AdapterPre.fits` | proved (model) |
| G2 | `tape_flat.zig:335` — UTF-8 BOM at bytes 0-2 | `StageRun .byteOrderMark` (`Run.lean:170`); `TrustedCore.early` (`Boundary/Register.lean:174-182`) | proved (model); reference replay a premise |
| G3 | `tape_flat.zig:353,355` — `malloc` failure / size overflow | `StageRun .allocFail`/`.allocOverflow` (`Run.lean:174-181`); C2 | proved (model) |
| G4 | `tape_flat.zig:431` — non-ASCII document failing `leanllvm_json_utf8` / tail completion | `StageRun .badUtf8` (`Run.lean:182`); `AdapterReplay` (`Boundary/Defs.lean:76`); `TrustedCore.early` | conditionally proved (`AdapterReplay`); the model refusal is proved |
| G5 | `tape_flat.zig:463-471` — dispatch: `nxp = 0 && !any_hi` → empty; `any_hi` → pol; else nopol | `walkArm_empty`/`walkArm_nopol`/`walkArm_pol` (`Public/Walk.lean:202,210,218`); `WalkEntryOutcome.armTotal` (`:156`) | proved (model) |
| G6 | `tape_flat.zig:473-490` — `r` mapped to `status_ok`/`limit`/invalid | `PublicBoundary` (`Boundary/Defs.lean:42`), `PublicSuccess` (`:31`); `TrustedCore.early` | modeled-only (the compiled adapter's exposure is `sourceAbortChannel`, a not-crossed row) |
| G7 | `TAPE_ABI_ZIG` compile-time selection, no runtime fallback | `BoundaryItem.noFallback` (`Safety/Boundary.lean:38,47`), `TrustedRow.safety .noFallback` | opaque native (compile-time) |

### (h) classifier row, Q8, Q2, and the native/compile boundary

| ID | Sites / statement | Lean statement (premises) | Disposition |
| --- | --- | --- | --- |
| H1 | `s1_block.o`'s published mask words = the specification's four masks | `MaskWords` (`Production.lean:111`) — hypothesis only; the module constructor `stage1Word` is `Stage1/Defs.lean:49-51` | opaque native |
| H2 | Q8(b): emitted list = `stage1Positions` | `emittedPositions_eq_stage1Positions` (`Production.lean:163`, premise `MaskWords`) | conditionally proved (`MaskWords`) |
| H3 | Q8(a): the compiled cursor `K_c` = `K_m` | none. `emittedPositions_length_eq_cursor` (`:179`) is the *model's* count identity over the same words; the emitter's returned `k` (`tape_entry.zig:128-183`) is a separate value with no Lean term | untested |
| H4 | Q2: the exact consumer read/cursor bound | none. I1's read facts are per-index on `[0, K_m+8)`; no cursor invariant is proved (`Production.lean` header, "no cursor bound for the consumer walk") | untested |
| H5 | the five `llzig_*` extern bodies | `TrustedExterns` (`Consume/Assumptions.lean:44`), `CForeignABI` (`:70`), `CallSiteCoverage` (`:87`) — trust labels, not contract satisfaction | opaque native |
| H6 | C memory/ABI fidelity and stock-Zig transcription | `BoundaryItem.cMemoryAbiFidelity`/`.stockZigTranscription`; `ExternPins` (`Consume/Assumptions.lean:58`); `Memory.lean:20-26` records the residual snapshot-to-compiled assumption | opaque native |
| H7 | compiler and link refinement (source → linked object) | none | untested |
| H8 | cross-layer entry-array identity: `st.ep = entryArray st.doc st.n` | existing `staged_ep_spec` (`Staging/Entry.lean:78`; `Spec doc n ep := ep = entryArray doc n`, `Stage1/StageContract.lean:36`); the module's `staged_ep_entryArray` is its `Spec`-unfolded form, not a new fact | proved (existing; unconditional given `StageRun`) |
| H9 | the whole-entry *walk* access conjunction at one staged state | `WalkHeapSafe` (`Public/Walk.lean:114`); `walkAdmitted_memSafe` (`:322`; premises `AdapterPre`, `StageRun`, `InitLink`, `st.n = c.n`) | proved (existing) |
| H10 | the covered-class facts `Reachable.lean` proves | `covered_bounds` (`:74`), `covered_realCount` (`:103`), `stateRel_stage` (`:174`) are under `CoveredPre` (`Agreement/Defs.lean:124`), whose `i.cfg.paddedBase = false` is disjoint from every staged arm (`stagedCfgNopol/Pol/Empty.paddedBase = true`, `Staging/Entry.lean:34-52`); not a row of the selected entry | note: proved for a disjoint configuration; not applicable here |
| H11 | whole-entry access coverage: all rows at one document for the compiled program | none | untested (not claimed here) |

## 4. Census

Disposition census over the 49 matrix rows (8 + 4 + 5 + 4 + 6 + 4 + 7 + 11):
**proved 18** (A6, A7, A8, B4, C2, C4, C5, D3, D4, E1, E2, E6, G1, G2, G3, G5,
H8, H9), **conditionally proved 5** (A2, A3, A4-value, H2 under `MaskWords`; G4
under `AdapterReplay`), **modeled-only 11** (A5, B1-B3, C1, C3, D1, D2, E4, E5,
G6), **opaque native 10** (A1, E3, F1-F4, G7, H1, H5, H6), **untested 4**
(H3, H4, H7, H11), plus one row proved for a disjoint configuration (H10).
A2-A4 and H2 share the `MaskWords` premise; H1 is that premise. The tables and
this line are authoritative.

Anchor corrections found while verifying earlier notes: `Production.lean`'s
`EntriesBase` and `MaskWords` are at `:74` and `:111` (the structures at `:65`
and `:82` are `Compiled/Entries.lean`'s `EntriesGeom`/`EntriesPre`).
`Reachable.lean`'s theorems are under `CoveredPre`, which requires
`paddedBase = false` and therefore does not cover the selected entry's staged
arms; the rows that do cover them are the `StagedReadable` facts and
`WalkHeapSafe`.

## 5. The checked partial result

`Zigolean/ParserProof/Compiled/Coverage.lean` defines one predicate over the rows
that do have a Lean statement, and proves it from the premises the cited modules
already require. It does not restate the walk conjunction: `WalkHeapSafe`
(`Public/Walk.lean:114`) is that declaration, and `JSONAccessSafe` carries it as
its first conjunct. The producer half is I1's `emitted_producer_consumer`
(`Production.lean:335`) at `doc := st.doc`, `n := st.n`.

| Declaration | Statement |
| --- | --- |
| `staged_ep_entryArray` | under `StageRun a (.staged st)`, `st.ep = entryArray st.doc st.n`; the `Spec`-unfolded form of the existing `staged_ep_spec` (`Staging/Entry.lean:78`), not a new theorem |
| `staged_ep_getD_eq_entryArray` | the two spellings agree at every slot below `K_m + 8` |
| `JSONAccessSafe st h c p cap h'` | `WalkHeapSafe` at the dispatched arm, the entry-array identity, the `xp` length bound, the producer run and `EntriesRep`, and the `Ptr.read?`/`CheckedPtrRead`/`flatEpLoad` facts on `[0, K_m)` and `[K_m, K_m+8)` |
| `jsonAccessSafe_of_premises` | from `AdapterPre a`, `StageRun a (.staged st)`, `InitLink h c (stagedState st)`, `st.n = c.n`, `EntriesBase h p cap st.n` and `MaskWords (docU8 st.doc st.n)`, there is `h'` with `JSONAccessSafe st h c p cap h'` |
| `jsonAccessSafe_entryBuffer` | the predicate's entry-buffer half is exactly I1's four conjuncts at the staged document |
| `jsonAccessSafe_sentinelWindow` | the sentinel window `[K_m, K_m+8)` reads and guards, and nothing past it |
| `CoverageObligation`, `coverageObligations`, `coverageObligations_complete`, `coverageObligations_named`, `coverageObligation_rows` | the six missing obligations are named once, the list is checked complete and named, and each mapped row is checked to lie in the existing `walkEntryRows` |
| `WholeEntryObligations`, `wholeEntryObligations_mask_only` | the gap structure and the checked fact that `masks` is the only typed obligation about a compiled unit's behavior this tree cannot discharge; the extern/ABI/pin fields are register facts the structure inhabits |
| `covInitLink`, `covEntriesBase`, `covMaskWords`, `jsonAccessSafe_witness` | the staged `stAbc` fixture instantiates every premise of `jsonAccessSafe_of_premises`, so the predicate is non-vacuous |

The separation result is checked, not asserted. `modeledRows_stream_undetermined`
reuses `emitted_mask_row_load_bearing` (`Production.lean:445`): zero masks give a
different stream, so the compiled stream is not the model's without `MaskWords`.
`modeledRows_cutoff` reuses `emitted_cutoff_tight` (`:352`): a read at
`K_m + 8` faults, so the read row cannot be extended. `jsonAccessSafe_separation`
conjoins the two. A universal "the modeled rows do not imply a whole-entry
theorem" is a statement about derivability, not a Lean proposition over these
definitions; it is not claimed.

`CoverageObligation` names the six rows a whole-entry claim would still need,
and `WholeEntryObligations`/`wholeEntryObligations_mask_only` record that only
the mask row is a typed proposition this tree can state: for a unit with no Lean
term, a typed correspondence proposition would be vacuous or a new axiom
(`Consume/Assumptions.lean:12-18`).

## 6. Blockers and non-claims

Nothing below is closed by this record. Each row names what must close before
any whole-JSON claim.

| Obligation | What it must close | Where it is recorded |
| --- | --- | --- |
| `MaskWords` (H1, A1) | a semantics for the linked classifier, or a proved compiler correspondence from the pinned `s1MasksFunction` fixture to it. The nearest evidence, `s1_masks_refines`, is about an IR fixture (`JsonS1MasksSteps.lean:3891`; `JsonS1MasksIR.lean:5`) | `Production.lean:111`; `two-stream-contract.md` Q8/§12 |
| Q8(b) (H2) | **closed under `MaskWords`** by `emittedPositions_eq_stage1Positions`; nothing further | `Production.lean:163` |
| Q8(a) (H3) | the compiled emitter's returned cursor `k` (`tape_entry.zig:128-183`, `entry_auto`) equals `K_m`; no Lean term denotes `entry_auto`, and I1's count lemma is about the model's words, not the returned value | `two-stream-contract.md:505` (Q8); `Production.lean` header |
| Q2 (H4) | the exact 89250da consumer read/cursor bound; the repository has per-index facts on `[0, K_m+8)` and the conservative two-slot interface, not an invariant | `two-stream-contract.md:499` (Q2); `Production.lean` header |
| `fallbackSemantics` (F1, F2) | B3's S3 stage (the all-Zig link, not yet attempted) must remove the residual `tape_native.o`, or a semantics for `leanllvm_json_tape` must be given and related to the `cap < n ∨ max_tokens < n` branch | `verify-zig-entry.sh:289`; `public-build-zig-entry.sh:229-238` |
| `escapeExpandSemantics` (F3) | the same S3 stage must remove `escape_candidate.o` (or prove `leanllvm_json_escape_expand` refines the model's string-body step). The validate-only walk does not call it; the general walk's decoder does | `public-build-zig-entry.sh:232-239` |
| `externBodies` (H5) | the five `llzig_*` bodies' contracts (`TrustedExterns` is a trust label, not a proof) | `Consume/Assumptions.lean:44-55` |
| `compiledNativeCorrespondence` (H6) | the model's extents/bytes/scalars against the compiled state; the snapshot-to-compiled assumption is already recorded as residual | `Memory.lean:20-26`; `Boundary/Register.lean:174` |
| `compilerRefinement` (H7) | a source-to-object refinement for the pinned Zig/C units; nothing exists | `Coverage.lean` `CoverageObligation.compilerRefinement` |
| whole-entry access coverage (H11) | all of the above, simultaneously, at one document | this page; not claimed |

Ordering, stated because it decides what a successor item may advertise:

1. **S3 and `MaskWords` first.** Without S3 the fallback and expander rows are
   opaque C, so no statement about the selected archive's behavior on the
   fallback branch or any escape-expanding path can be whole-entry. Without
   `MaskWords` the producer half is about a stream no linked unit is known to
   publish.
2. **Q8(a) then Q2.** Q8(a) is the sentinel-start identity the producer's eight
   writes rest on; Q2 is the consumer's cursor bound. Both are producer/consumer
   obligations, not access-safety ones, and neither is implied by the access
   rows.
3. Only then can a whole-entry access theorem be stated, and it must still carry
   the ABI and compiler rows.

The module and this page make no whole-entry or whole-JSON claim. They claim no
`MemSafe`/`NoMemFault`/`ReachesNormal` for the compiled program; no Q8(a), no Q2,
no escape-list representation beyond `st.nxp ≤ st.xp.length`; no statement about
`tape_native.o` or `escape_candidate.o`; no physical-store fidelity for
`entry_zig.o`; no `Ptr.read?`/`CheckedPtrRead`/`flatEpLoad` fact over
`[K_m+8, cap)` — the walk half's `st.n + 8` bound and `EntriesRep.writable`'s
`cap`-wide write-fault-freedom are separate modeled facts, not read or guard
facts past the cutoff; and no compiled/native, ABI or compiler-refinement claim.

## 7. Limits

- **Three models, no proved correspondence.** The tape/count rows are `PtrDesc`
  over a `Heap`; the walk buffers are `List Nat` read by total-index functions;
  `loadByte` is a `Slice` read. No theorem relates them, and
  `SourceModel/Layout.lean` records the snapshot-to-compiled residual.
- **Q1.** The vendored `walk.zig` is `beb66c7`; the scored Zig is `89250da`.
  The walk rows are read from the pinned inventory, not from the vendored file;
  a hash match is identity of bytes, never a semantics.
- **`CoveredPre` is disjoint from the staged arms.** `Reachable.lean`'s
  `covered_bounds`/`stateRel_stage` require `i.cfg.paddedBase = false`, while
  every staged arm sets `paddedBase = true`. Those theorems are proved for a
  different configuration and are not used as premises here (H10).
- **Runtime evidence is not a proof.** The sanitized and unsanitized lanes in
  `zigolean-json-native-memory-evidence.md` are observation; the `ctz(0)`
  compiler-contract risk recorded there is unchanged.

## 8. Evidence

The module is built remotely with its imports:

```
lake build Zigolean.ParserProof.Compiled.Coverage
lake build
```

Each theorem carries a `#print axioms` line; the allowed set is `propext`,
`Classical.choice`, `Quot.sound`, and `sorryAx` must not appear. The concrete
witnesses instantiate every premise at the staged `stAbc` fixture, so the
predicate is non-vacuous.
