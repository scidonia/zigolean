# Proof-layer migration plan

**Status:** complete — delivered at base `8cb0e46`. Phases 0–5 are done: the union is deduplicated to 50 canonical theorem instances, the five target statements are byte-identical to the base, and the cutover adds no Lean source edit and no compatibility layer. See §10 for the final state.

## 1. Goal

Adopt the three layers the spike evaluated, in an order that keeps the public theorems unchanged:

1. **Ordinary extraction** of generic heap/store/read/frame laws.
2. **Spatial core** for points-to/range, disjointness, and the same-allocation frame.
3. **Hoare triples** as a statement-composition layer over the existing operational semantics.

All three are wanted. They are not one change: extraction is the proven size win, spatial is the proven obligation win, and triples are general infrastructure whose client saving is small. The migration must preserve proof strength and avoid combining H1 and H3 numbers until their 33 shared names / 29 identical bodies are deduplicated.

## 2. Non-goals

- No replacement of `SourceTotalCorrect`, `Steps`, or the fault model.
- No new heap/ownership type system or Iris-style framework.
- No whole-JSON theorem change or new parser path.
- No counting general laws against a single client; report client and framework ledgers separately.
- No dual code paths or compatibility shims after a phase is accepted.

## 3. Naming policy

Generic laws move under `Zigolean/Semantics/Model/StoreFacts.lean` and the
`Zigolean.Semantics.Model` namespace, next to `Heap.lean` and `Slice.lean`.
Declarations are named by the object they act on:

- `Heap.setByte_lookup_self`, `Heap.setByte_byte?_of_alloc_ne`,
  `Heap.setByte_initialized_of_off_ne`.
- `Ptr.storeLoop_byte?_outside`, `Ptr.storeLoop_byte?_in_range`,
  `Ptr.storeBytes_byte?_outside`.
- `Ptr.storeBytes_lookup_some`, `Ptr.storeBytes_lookup_none`,
  `Ptr.storeBytes_lookup_other_alloc`.
- `Ptr.readFault?_eq_none_iff`, `Ptr.read?_eq_of_heapFrame`,
  `Ptr.read?_storeBytes_disjoint`.
- `HeapFrame.trans`.

Rules: action before observation; `_self` for the same address/allocation;
`_of_alloc_ne`/`_of_off_ne` for disjointness; `_outside`/`_in_range` for a
store loop; `_other_alloc` for a lookup frame. Keep `_aux` helpers private.
Do not keep public aliases or old `Zigolean.Writer` names. JSON-specific
`u32`/entry/tape names stay in `Writer`/`Entries`; `TapePrefix` and
`PrefixDisjoint` are defined once in `Zigolean/Writer/PushRecDefs.lean`.

## 4. Target invariants

Every phase must keep these exact:

- `pushRec_correct`
- `pushRec_correct_core`
- `pushRec_total_correct`
- `writeEntries_spec`
- `writeSentinels_spec`
- all existing public corollaries, including `ENoMemFault`/no-fault results

A phase fails if any target statement, axiom set, or normal-completion result weakens.

## 5. Migration order

### Phase 0 — Rebase and canonical interface

- Re-apply H1/H3 patches to current `main`; H2 can be re-created from its module.
- Re-run the H0 baseline harness on the rebased target files.
- Freeze module names and namespaces:
  - `Zigolean/Semantics/Model/StoreFacts.lean` — generic byte/store/read/frame laws.
  - `Zigolean/Theory/Hoare/Spatial.lean` — generic points-to/range/frame core.
  - `Zigolean/Theory/Hoare/Triple.lean` — statement triples and rules.
  - `Zigolean/Writer/PushRecDefs.lean` — writer-specific `TapePrefix`, `PrefixDisjoint`, and `tapePrefix_storeBytes_disjoint` (delivered here; no separate `TapePrefix` module was created).
- Record exact target hashes and the line/token baseline.

**Acceptance:** clean build; target types unchanged; module graph acyclic; no new axioms.

### Phase 1 — Extract `StoreFacts`

- Move the 46 generic declarations out of `Zigolean/Writer/StoreFacts.lean` (the pre-migration path, removed in Phase 1) into the generic heap module.
- Keep JSON-specific specializations (`u32` entry reads, tape writer helpers) in `Writer`/`Entries`.
- Update imports; remove duplicate private copies from `PushRecProof.lean` and `Entries.lean`.
- Do not change target bodies beyond call-site substitutions and the known `pushRec_correct` +1 token.
- Audit qualified-name changes; no in-repo callers outside the two clients.

**Acceptance:** H1 client ledger; general-law module separate; targets exact; focused + whole builds; H0-reproduced counts.

### Phase 2 — Spatial core

- Move H3's generic core into `Theory/Hoare/Spatial.lean`.
- Keep `tapePrefix_storeBytes_disjoint` out of the general module; it is writer-specific and does not transfer to `writeSentinels_spec`.
- Deduplicate H3's 32 relocated helpers against Phase 1's StoreFacts before adding any new law.
- Apply the core to `pushRec_correct`, `writeEntries_spec`, and the held-out `writeSentinels_spec`.
- Keep client-specific adapters (`recK_disjoint_prefix`, `countStore_disjoint_prefix`, `elemDisjoint_below`) in client modules.
- Add the overlap counterexample as a checked sanity case.
- Remove the old frame-transitivity presentation rather than keeping both.

**Acceptance:** H4 held-out result reproduced; targets exact; no `tapePrefix` in the held-out proof; focused + whole builds; two-ledger accounting.

### Phase 3 — Triples

- Keep `Triple.lean` as a general statement layer: `SSpec`/`STriple`, sequence, branch, loop, consequence, and the spatial frame adapter.
- Do not re-prove `pushRec_correct` through triples until Phases 1 and 2 are stable.
- Then re-prove `pushRec_correct` using triples + spatial core, preserving the exact statement, two-store footprint, count-cell disjointness, extended-prefix preservation, and no-fault corollary.
- Do not use the old target proof or a downstream copy as a shortcut.
- If the triple layer does not reduce the client obligation count or proof size, keep it as infrastructure for future clients but do not force the writer through it; record the decision.

**Acceptance:** exact writer theorem; framework ledger separate; no step-chain duplication; no old-proof import.

### Phase 4 — Deduplicate and integrate

- Union H1 and H3 declarations before adding totals:
  - 33 shared names, 29 identical bodies at the spike baseline.
  - 52-name union still contains semantic duplication.
- Choose one copy per law; remove aliases and duplicate private helpers.
- Re-run client proofs against the single module.
- Only then publish a combined ledger. Do not add H1 + H3 savings.

**Acceptance:** one canonical module per law; no duplicate declaration names; all clients import the canonical path; targets exact.

### Phase 5 — Clean cutover and review

- Remove obsolete proof bodies and imports; no compatibility layer.
- Update `docs/planning/hoare-separation-plan.md`, the spike decision, and the README proof section.
- Run the split review: ordinary correctness + contract completeness.
- Re-run `#print axioms` for every target; allowed axioms only.
- Keep the legacy proof files only if they serve a different consumer; otherwise delete them.

**Delivered.** The cutover is complete: no obsolete proof body, import, alias, shim, transient module, or duplicate law remains, and the pinned checks are green. The final record is §10.

## 6. Parallel work

After Phase 0:

| Lane | Work | Depends on |
|---|---|---|
| `mig-extract` | Phase 1 StoreFacts canonicalization | Phase 0 |
| `mig-spatial` | Phase 2 core + clients | Phase 1 interface (can start after module shape freezes) |
| `mig-triples` | Phase 3 `Triple` rules + adapter | Phase 1/2 semantics; client application gated |
| `mig-dedup` | Phase 4 union audit | Phases 1-3 |

Do not let lanes edit the same client files concurrently. Each lane owns its module set; integration is a separate branch/worktree. The client application of triples waits for Phase 2, even if `Triple.lean` is ready earlier.

## 7. Validation gates

For each phase:

- Exact target statement comparison against the frozen baseline.
- Focused target builds and whole-library build.
- Zero `sorryAx`; `#print axioms` only `propext`, `Classical.choice`, `Quot.sound`.
- H0 line/token harness for target bodies and client adapters.
- General-law/module ledger separately; actual-use counts.
- No imports of the old target proof or downstream theorem.
- No duplicate law names or dual paths.
- H1/H3 combined totals only after Phase 4 deduplication.

## 8. Risks and controls

| Risk | Control |
|---|---|
| Namespace move breaks external imports | In-repo callers audited; no public name move without review |
| H1/H3 semantic duplication | Dedup before integration; no additive ledger |
| Triples move cost | Framework ledger separate; client obligation count and proof size required |
| `tapePrefix` overgeneralized | Keep writer-specific; held-out sentinel is the falsification test |
| Proof statements drift | Exact statement hash check each phase |
| Old and new proof paths coexist | Clean cutover after acceptance; no shims |
| Whole-suite claims from source counts | H0 harness + dependency manifest; no untracked percentage |

## 9. Decision

Proceed with the migration in this order: **extraction → spatial core → triples → deduplication → clean cutover**. The first merge candidate is Phase 1 alone. Do not merge H1/H2/H3 as one branch, and do not publish a combined saving until the deduplicated union is measured.

## 10. Final state (delivered)

Status: complete at base `8cb0e46`. No Lean source edit is part of the cutover.

### 10.1 Module ownership

| Module | Namespace | Owns | Declarations | Body lines / tokens |
|---|---|---|---|---:|
| `Zigolean/Semantics/Model/StoreFacts.lean` | `Zigolean.Semantics.Model` | generic byte, store-loop, allocation-lookup, pointer-read and `HeapFrame` laws, including `HeapFrame.trans`; the private helpers remain private, including the adjudicated `storeLoop_lookup_frame_aux` | 46 (38 public, 8 private) | 389 / 3542 |
| `Zigolean/Theory/Hoare/Spatial.lean` | `Zigolean.Semantics.Model` (`HeapFrame.mono`), `Zigolean.Spatial` (witnesses) | `HeapFrame.mono`; `overlap_not_elemDisjoint`; `overlap_store_read_changes`; the three witness definitions | 3 theorems + 3 definitions | 20 / 150 (theorems); 0 / 0 (definitions are not body-counted by the H0 theorem rule) |
| `Zigolean/Theory/Hoare/Triple.lean` | `Zigolean.Theory.Hoare` | continuation-indexed `SSpec`/`STriple`; sequence, block, branch, pointer/dereference store, consequence, loop and spatial-frame adapters | 13 theorems | 107 / 1274 |
| `Zigolean/Writer/PushRecDefs.lean` | `Zigolean.Writer` | writer entry vocabulary; `PrefixDisjoint`; `TapePrefix`; `tapePrefix_storeBytes_disjoint` | 1 theorem | 3 / 22 |
| `Zigolean/Writer/PushRecProof.lean` | `Zigolean.Writer` | `pushRec_correct`, `pushRec_correct_core`, `pushRec_total_correct`; private u64 adapter `read?_storeBytes_disjoint` | 3 targets + 1 private adapter | 147 / 1554; 9 / 92; 4 / 49 |
| `Zigolean/ParserProof/Compiled/Entries.lean` | `Zigolean.ParserProof.Compiled` | u32/entry laws; `writeEntries_spec`; `writeSentinels_spec`; `EntriesRep` consumer of `TapePrefix` | the two frozen targets plus the u32/entry support laws | 83 / 685; 80 / 707 |

`PrefixDisjoint` and `TapePrefix` are defined once in
`Zigolean/Writer/PushRecDefs.lean` (`:14` and `:19`). `TapePrefix` is reused by
the entry, consumer, caller, and writer proofs, and `EntriesRep` carries
`«prefix» : TapePrefix h p xs` at
`Zigolean/ParserProof/Compiled/Entries.lean:93`. `PrefixDisjoint` is reused by
the writer and by the release-safety proof at
`Zigolean/ReleaseFast/Safety/Alloc.lean:121`; the release tape-arithmetic record
also names `TapePrefix`. Only `tapePrefix_storeBytes_disjoint`
(`PushRecDefs.lean:24`) is writer-specific: no second client uses the law and
the held-out sentinel proof does not. No separate
`Zigolean/Writer/TapePrefix.lean` module exists or is needed, and the
`Entries.lean:47` import is live.

### 10.2 Deduplicated union

| Measure | Value |
|---|---:|
| H1 declarations | 46 |
| H3 declarations | 39 |
| Union names | 52 |
| Shared names | 33 |
| Identical bodies | 29 |
| Canonical theorem instances | 50 |

The 52-name union collapses by two: `read?_fault_none_aux` is absorbed into
the canonical `read?_fault_none`, and `heapFrame_trans` and `trans` are one
law. The 50 canonical instances are 46 in `StoreFacts`, 3 in `Spatial`, and 1
in `PushRecDefs`. The four differing-body shared names are `read?_fault_none`,
`read?_value`, `read_after_disjoint_store` (canonicalized as
`read?_storeBytes_disjoint`), and `storeBytes_frame`; each has one canonical
copy. After deduplication there are zero identical-body pairs, zero material
differing-name identical-body pairs, zero alias/export declarations, and zero
old public names.

The two adjudicated survivors are the private aux
`StoreFacts.storeLoop_lookup_frame_aux` (`StoreFacts.lean:521`), the helper for
the canonical public `storeLoop_lookup_other_alloc`, and the private adapter
`Zigolean.Writer.read?_storeBytes_disjoint` (`PushRecProof.lean:250`), a u64
forwarding adapter for the canonical `Ptr.read?_storeBytes_disjoint`
(`StoreFacts.lean:618`). Neither is a duplicate law, and neither is renamed.

### 10.3 Frozen targets

The digest is the normalized-header sha256 recorded by `audit_union.py`: the
declaration text from the `theorem` line up to but excluding `:= by`, with
`private`/`protected` removed and whitespace runs collapsed to one space. The
companion `identical: true` row compares that normalized header with the
normalized header parsed from `git show HEAD:<path>`; the substantive
byte-identity evidence is the empty `git diff HEAD -- Zigolean`, since no Lean
source file changed in this cutover.

| Target | File | Line | Normalized digest | Identical to base |
|---|---|---:|---|---|
| `pushRec_correct` | `Zigolean/Writer/PushRecProof.lean` | 491 | `37173386c325f4ea24bb9fb2e026d1a3f28dc30c9ca059e49438784bea9b60c3` | yes |
| `pushRec_correct_core` | `Zigolean/Writer/PushRecProof.lean` | 648 | `72467c76c447328021325082b468c85c814c2d86a5d364f2b7f331fe9ea8e351` | yes |
| `pushRec_total_correct` | `Zigolean/Writer/PushRecProof.lean` | 670 | `ba05f77cc499d9793450456a1eba9c717c72bf8a08105b2a188d76c208d67b4a` | yes |
| `writeEntries_spec` | `Zigolean/ParserProof/Compiled/Entries.lean` | 418 | `771284b46b7f0e90d463c01f5adb46267a2f48dc8f88ef638dcd312a861209ba` | yes |
| `writeSentinels_spec` | `Zigolean/ParserProof/Compiled/Entries.lean` | 507 | `577c7eb7bd41643f129574f77492b59517580fa8be1971053713b944f2454d2c` | yes |

### 10.4 Phase status

| Phase | Final state |
|---|---|
| P0 | Done. Names and targets frozen before P1; no target statement changed through the final base `8cb0e46`. |
| P1 | Done. `StoreFacts` lives at `Zigolean/Semantics/Model/StoreFacts.lean` with 46 declarations. |
| P2 | Done. `Spatial` core in place: 3 theorems plus the witness definitions, with the held-out sentinel proof as the second client. |
| P3 | Done. `Triple` has 13 theorems; `pushRec_correct` is proved through the triple layer with its statement unchanged. |
| P4 | Done. The union audit reports 50 canonical instances and zero duplicates. |
| P5 | Done. Documentation records the final state and the pinned checks are green. |

### 10.5 Residual interface debt

`Zigolean/Theory/Hoare/Triple.lean:14` imports
`Zigolean.JsonSurface.DenoteExt.Machine`. That module is the generic surface
machine; its closure is `DenoteExt.IR`, `DenoteExt.Core`,
`Semantics.Model.Basic`, and `Core.Basic`, with no writer, entry, tape, or JSON
vocabulary. The import is recorded as residual interface debt, and the
separate JSON example re-layering item owns moving it to a neutral module.

### 10.6 Obsolete paths

No obsolete proof path, alias, shim, transient module, old
`Zigolean.Writer.StoreFacts` name, or duplicate law remains. The absent paths
are `Zigolean/Writer/StoreFacts.lean`, `Zigolean/Writer/TapePrefix.lean`, and
`Zigolean/Theory/Hoare/BasicRules.lean`, `Frame.lean`, `Separation.lean`,
`MemorySafe.lean`, `Witness.lean`. A final census finds no Lean reference to
`Zigolean.Writer.StoreFacts` or `Writer/StoreFacts`; no
`Zigolean.Spatial.HeapFrame.mono` reference; and in the five audited modules
plus `Triple.lean`, the only same-short-name sites are the canonical and
private-adapter `read?_storeBytes_disjoint`. The four
historical `Writer/StoreFacts` mentions in the planning and asset records name
no live module; they are historical and are not live paths.

### 10.7 Ledger rule

The client and framework ledgers are separate. The union is reported as 50
canonical instances, not as an additive H1+H3 saving.
