# Proof-layer migration plan

**Status:** proposed. Baseline for adoption is current `main`; the spike measurements were taken at `a66f156`, and H1/H2/H3/H4 remain uncommitted worktrees. Rebase or re-apply them before migration; do not merge the spike branches directly.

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
`u32`/entry/tape names stay in `Writer`/`Entries` or a writer-specific
`TapePrefix` module.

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
  - `Zigolean/Writer/TapePrefix.lean` — writer-specific `TapePrefix` footprint and `tapePrefix_storeBytes_disjoint`.
- Record exact target hashes and the line/token baseline.

**Acceptance:** clean build; target types unchanged; module graph acyclic; no new axioms.

### Phase 1 — Extract `StoreFacts`

- Move the 46 generic declarations out of `Zigolean/Writer/StoreFacts.lean` into the generic heap module.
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
