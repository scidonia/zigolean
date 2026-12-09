# Hoare/spatial spike — extraction, triples, and spatial-law decision

**Status.** Decision report for H5. It reconstructs the H0–H4 ledgers under one
documented counting rule, separates the client and framework ledgers, and
recommends what to adopt. It produced no source edit and made no commit.

**Pin.** `a66f156f2dff2b8f670f5a91eb837dd31775c55c`. The H5 worktree started
at that revision. The H0 baseline report is
`docs/planning/hoare-spike-baseline-a66f156.md`; the H1–H4 trees are the
spike worktrees referenced by the commands in §7.

## 1. Counting rule

All reproduced numbers use the H0 rule, also implemented by
`docs/planning/hoare-spike-baseline/count_lean_bodies.py`:

- **Body lines**: nonblank, noncomment lines after a declaration's `:= by`,
  including a tactic written on the same line. The statement, doc comment and
  tests are excluded.
- **Body tokens**: lexical tokens after comment and blank-line removal;
  whitespace is insignificant.
- **Term-mode bodies** (`:=` plus a term, no `by`) count as zero body lines.
  This matters for H1's `storeBytes_frame`, which is a term-mode constructor;
  H3's tactic-mode copy is 5 body lines / 25 tokens.
- **Duplicate rule**: same declaration name, normalized body equal after
  comments, blank lines and per-line surrounding whitespace are removed.

Two ledger labels are used throughout:

- **[reproduced]** — measured on the lane tree with the rule above.
- **[lane]** — supplied by a lane through the conductor, with a counting rule
  that was not recorded and that this report could not reproduce.

The H1 ledger's line counts are **not** interchangeable with the reproduced
rule. Its 1977→1017 helper figures and 461/3549 `StoreFacts` body figures use
an unrecorded rule; the H0 rule gives 389/3542 for the same file. The 648
source-line figure reproduces only under a trailing-newline `split("\n")`
convention (`wc -l` gives 647); the H1 source totals are 3256→2644 under that
convention and 3254→2641 with `wc -l`.

The H3 lane's "387 relocated helper" figure is a **source-line** figure, not a
body-line figure. The shared declarations' source span measured here is 383
lines for 32 declarations; the four-line difference is a declaration-boundary
convention. It is marked [lane] where it is quoted.

## 2. Client ledger

Client cost is the target proof body plus the declarations and edits the client
itself needs to connect to a framework. General laws are excluded here and
appear in §3. Target statements are unchanged in every lane; only
`pushRec_correct`'s token count changes in H1.

### 2.1 Target proof bodies [reproduced]

| Target | Baseline | H1 | H2 | H3 | H4 |
|---|---:|---:|---:|---:|---:|
| `pushRec_correct` | 190 / 2195 | 190 / 2196 | 175 / 1929 | 162 / 1819 | 162 / 1819 |
| `writeEntries_spec` | 85 / 709 | 85 / 709 | 85 / 709 | 83 / 689 | 83 / 689 |
| `writeSentinels_spec` | 85 / 850 | 85 / 850 | 85 / 850 | 85 / 850 | 80 / 707 |
| `emitted_producer_consumer` | 3 / 39 | 3 / 39 | 3 / 39 | 3 / 39 | 3 / 39 |
| `pushRec_total_correct` | 4 / 49 | 4 / 49 | 4 / 49 | 4 / 49 | 4 / 49 |

Values are body lines / body tokens.

### 2.2 Client-specific adapters and net client cost [reproduced]

| Lane / client | Target delta | Client-specific adapter | Net client delta |
|---|---:|---|---:|
| H1 writer | 0 / +1 | one call changed to the index-generalized `writeFault?_storeBytes` (`… 0 pw` → `… 0 0 pw`) | 0 / +1 |
| H1 entry writer | 0 / 0 | none | 0 / 0 |
| H2 writer | −15 / −266 | none | −15 / −266 |
| H3 writer | −28 / −376 | `recK_disjoint_prefix` 5/29 + `countStore_disjoint_prefix` 22/164 | **−1 / −183** |
| H3 entry writer | −2 / −20 | `elemDisjoint_below` 4/22 | **+2 / +2** |
| H3 held-out sentinel | 0 / 0 | not attempted in H3 | 0 / 0 |
| H4 held-out sentinel | −5 / −143 | none | **−5 / −143** |
| H4 entry writer (incl. held-out) | −7 / −163 | `elemDisjoint_below` 4/22 | **−3 / −141** |
| H4 writer | −28 / −376 | same two adapters as H3 | **−1 / −183** |

H4 is the H3 state plus the held-out sentinel adaptation, so its writer and
entry-writer rows are the same work as H3; only the sentinel row is new
held-out evidence. H4's total client delta across writer and entries is
−4 body lines / −324 tokens, but the held-out delta proper is −5 / −143.

The H3 writer's two adapters are client-specific geometry: one proves the new
record slot is disjoint from the earlier prefix; the other assembles the count
cell's disjointness over the extended prefix `[0, k]`. They are not general
laws.

### 2.3 H1 lane-supplied client figures [lane]

The H1 lane reported the following. They are retained for comparison but are
not used as the decision's reproduced ledger, because the counting rule is
absent and the H0 rule disagrees.

| Measure | Baseline | H1 | Change |
|---|---:|---:|---:|
| Client helper body lines | 1977 | 1017 | −960 (−48.6%) |
| Helper body lines, net, including the new module | 1977 | 1478 | −499 (−25.2%) |
| Helper body tokens, net | 15357 | 11511 | −3846 (−25.0%) |
| Source lines (baseline two files; H1 two files + `StoreFacts`) | 3256 | 2644 | −612 (−18.8%) |
| `StoreFacts.lean` body lines / tokens | — | 461 / 3549 | — |

H1's target statements and body line counts are unchanged; the only target
change is the +1 token from the generalized `writeFault?_storeBytes` call.

## 3. Framework ledger

### 3.1 Unique framework payload

| Lane / module | Declarations | Body lines / tokens | Source lines | Relocated | New |
|---|---:|---:|---:|---:|---:|
| H1 `StoreFacts.lean` | 46 | 389 / 3542 | 647 | 44 decls, 370 / 3390 | 2 decls, 19 / 152 |
| H2 `Triple.lean` | 7 | 47 / 529 | 138 | 0 | 7 decls, 47 / 529 |
| H3 `Spatial.lean` | 39 | 286 / 2505 | 537 | 32 decls, 231 / 2072 | 7 decls, 55 / 433 |
| H4 `Spatial.lean` | 39 | 286 / 2505 | 537 | same as H3 | same as H3 |

H1's two new declarations are `read_after_disjoint_store` (19 / 152) and the
term-mode `storeBytes_frame` (0 / 0 under the rule). H1 also removed 43 writer
declarations (328 / 2923) and 45 entry-module declarations (370 / 3390):
46 distinct names, 44 relocated into `StoreFacts`, two absorbed/removed
(`lookup_live_of_readFault_none`, `read?_fault_none_aux`). H0 records 86
declarations → 44; the per-file count here is 88 declaration instances for the
same 46 names.

H3's new declarations are:

| Declaration | Body lines / tokens | Kind |
|---|---:|---|
| `storeBytes_frame` | 5 / 25 | core |
| `read_after_disjoint_store` | 19 / 153 | core |
| `HeapFrame.mono` | 5 / 47 | core (duplicates existing `heapFrame_mono`) |
| `HeapFrame.trans` | 7 / 81 | core (duplicates existing `heapFrame_trans`) |
| `tapePrefix_storeBytes_disjoint` | 3 / 22 | writer-specific |
| `overlap_not_elemDisjoint` | 8 / 44 | negative witness |
| `overlap_store_read_changes` | 8 / 61 | negative witness |

The genuinely new general core is therefore 36 body lines / 306 tokens; the
two overlap witnesses are evidence, and `tapePrefix_storeBytes_disjoint` is not
used outside the writer.

### 3.2 Relocation versus new logic

- **H1** relocates the duplicated byte, store-loop and read-frame helpers out
  of both clients into one module. It adds one genuinely new read law
  (`read_after_disjoint_store`) and packages the existing byte and
  initialisation frames as `storeBytes_frame`. It also generalizes the index
  parameter of `writeFault?_storeBytes`.
- **H2** adds only new logic: a continuation-indexed `SSpec`/`STriple` layer
  with skip, sequence, block, pointer-store and dereference-store rules. It
  does not relocate any existing helper or absorb any spatial obligation.
- **H3** relocates 32 helpers out of the entry module only. The writer keeps
  its own private copies, so 30 of the relocated names still exist a second
  time in `PushRecProof.lean` (192 body lines / 1659 body tokens; 28 bodies
  textually identical). H3 also restates `heapFrame_mono`/`heapFrame_trans` as
  `HeapFrame.mono`/`HeapFrame.trans` while the originals remain in the entry
  module. That is new duplicate logic, not relocation.
- **H4** adds no framework declaration. It applies the H3 core to the
  held-out sentinel proof.

### 3.3 Actual use per client [reproduced, direct references]

Direct references in client proof bodies; local same-named copies are
excluded. A law used indirectly through another framework law is not counted
here.

| Framework | Client | Direct laws used | Body lines of used laws |
|---|---|---:|---:|
| H1 `StoreFacts` | writer | 16 of 46 | 71 |
| H1 `StoreFacts` | entry module | 19 of 46 | 134 |
| H1 `StoreFacts` | union | 22 of 46 | 145 (1206 tokens) |
| H3 `Spatial` | writer | 4 of 39 | 20 |
| H3 `Spatial` | entry module | 25 of 39 | 148 |
| H3 `Spatial` | union | 26 of 39 | 151 (1237 tokens) |

`storeBytes_frame` is not a direct H1 client reference but is used
transitively by `read_after_disjoint_store`, which both H1 clients call. The
H1 framework has 24 declarations with no direct client reference; some are
used internally by other `StoreFacts` laws, and the count should not be read as
24 wasted declarations.

H3's writer uses exactly four imported laws: `storeBytes_frame`,
`tapePrefix_storeBytes_disjoint`, `HeapFrame.mono`, `HeapFrame.trans`. Its
other byte/read helpers remain local private copies and do not use `Spatial`.
The entry module is the real consumer of the relocated helpers.

### 3.4 Overlap and duplication

**H1 `StoreFacts` versus H3 `Spatial`.**

- 33 declaration names are common.
- 29 have identical normalized bodies: 222 body lines / 2016 tokens that
  would exist twice if both modules were adopted.
- 4 differ in proof shape: `storeBytes_frame` (term-mode 0/0 versus tactic
  5/25), `read?_value` (same 5 lines, different body), `read_after_disjoint_store`
  (both 19 lines, different proof), and `read?_fault_none` (H1 4/… versus H3
  0/… plus `read?_fault_none_aux` 4/26).
- H1 has 13 declarations not in H3: `bytes_of_byte?_some`,
  `heapFrame_trans`, `storeBytes_lookup_frame`, the store-loop
  extent/write/frame helpers, `writeFault?_none_extent`, and
  `writeFault?_storeBytes`.
- H3 has 6 not in H1: `mono`, `trans`, `tapePrefix_storeBytes_disjoint`,
  `read?_fault_none_aux`, and the two overlap witnesses.
- Name-union upper bound: 52 declarations, 424–425 body lines, 3823 tokens.
  This is **not** a semantically deduplicated total: it still counts
  `read?_fault_none` and `read?_fault_none_aux` separately, and counts both
  frame-transitivity presentations.

**H3 versus the writer's private copies.** 30 same-named declarations,
192 body lines / 1659 tokens, 28 with identical bodies. H3's relocation
therefore does not deduplicate the writer; H1's does.

**H3 versus the entry module's frame laws.** `heapFrame_mono` and
`heapFrame_trans` remain in the entry module while `Spatial` adds `mono` and
`trans`. H1 relocated `heapFrame_trans` and removed it from the entry module,
but left `heapFrame_mono` in the entry module.

### 3.5 General laws left outside `Spatial`

These are general or reusable but are not in H3's `Spatial.lean`:

- `writeFault?_storeBytes` — remains private in the writer and public in the
  entry module (two copies). H1 moves a single index-generalized copy into
  `StoreFacts`.
- `writeFault?_none_extent` — remains private in both clients. H1 moves one
  copy into `StoreFacts`.
- `read?_storeBytes_self_u32` — remains public in the entry module. It is the
  u32-specific success/read wrapper and is not in H1's `StoreFacts` either.

`heapFrame_mono` is a fourth: H1 leaves it in the entry module, and H3 both
leaves it and restates it as `HeapFrame.mono`.

## 4. Comparisons and which laws generalize

| Candidate | Verdict | Evidence |
|---|---|---|
| H1 extraction (`StoreFacts`) | **Adopt as relocation, then relocate the module and review** | Target bodies unchanged, writer 0/+1 token, 44 helpers deduplicated from both clients; no target statement changed. |
| H2 triples (`Triple.lean`) | **Do not adopt now; negative** | Writer −15/−266, framework +47/+529; combined +263 tokens and +125 source lines. Spatial obligations remain hand-discharged. |
| H3 spatial core (`storeBytes_frame`, `read_after_disjoint_store`, `HeapFrame` laws) | **Adopt the general core** | Used by H1 writer+entries and by H4's held-out sentinel; H4 sentinel −5/−143 with no new adapter. |
| H3's 32 relocated helpers | **Adopt only through the H1 module, not as a second copy** | 33 names overlap H1, 29 bodies identical; H3 leaves 30 writer copies (192/1659). |
| `tapePrefix_storeBytes_disjoint` | **Keep client-specific / narrow** | Only the writer uses it. H4's held-out sentinel proof does not use it, and `TapePrefix` is a writer-shaped prefix predicate, not a general heap law. |
| `recK_disjoint_prefix`, `countStore_disjoint_prefix` | Client-specific | Writer record/prefix geometry. |
| `elemDisjoint_below` | Client-specific | Entry-buffer u32 stride geometry. |
| Overlap witnesses | Evidence, not reusable laws | They justify why disjointness is required in `read_after_disjoint_store`. |

Held-out evidence: H4 took the H3 `Spatial` module unchanged and adapted
`writeSentinels_spec` without adding a top-level helper or changing the
framework. The sentinel body fell from 85/850 to 80/707. It exercised
`storeBytes_frame`, `read_after_disjoint_store`, `HeapFrame.mono` and
`HeapFrame.trans`. It did **not** exercise `tapePrefix_storeBytes_disjoint`.
That is the strongest evidence in the spike that the frame/read core
generalizes to a second client, and that the tape-prefix law does not yet have
a second client.

## 5. Decision and exact recommendation

1. **Adoption of H1: adopt the extraction, subject to relocation and review.**
   Move the shared module out of `Zigolean/Writer` (for example
   `Zigolean/Semantics/Model/StoreFacts.lean`) and give it a generic
   namespace; update every import and call site; keep the target statements
   byte-identical. Review the one-call index generalization of
   `writeFault?_storeBytes` and the visibility/namespace change separately from
   the mechanical move. Do not import H1's unrecorded ledger; use the
   [reproduced] 389/3542 module count and 370/3390 relocated count.

2. **Adoption of H2: do not adopt the triple layer as infrastructure now.**
   It is a measured negative: the client shrinks by 15 lines / 266 tokens, but
   the framework adds 47 / 529, and the spatial facts still have to be proved
   by hand. Reconsider only if a later item needs continuation-indexed
   contracts and demonstrates that a triple absorbs a spatial obligation rather
   than wrapping it.

3. **Adoption of H3: adopt the general spatial core, not the whole module as a
   second framework.** The core is `storeBytes_frame`,
   `read_after_disjoint_store`, and frame monotonicity/transitivity, merged
   into the H1 module so that there is one `storeBytes_frame`, one
   `read_after_disjoint_store`, and one frame-transitivity law. Prefer the
   existing `heapFrame_mono`/`heapFrame_trans` names or rename all call sites;
   do not keep both `mono` and `heapFrame_mono`, or both `trans` and
   `heapFrame_trans`. Fold H3's 32 relocated helpers into H1's 44 where the
   names/bodies match (29 identical bodies).

4. **`tapePrefix_storeBytes_disjoint`: keep it client-specific in the writer
   until a second client uses it.** It is a general-looking statement over
   `TapePrefix`, but the predicate is the writer's tape-prefix shape, only the
   writer's count-prefix argument consumes it, and the held-out sentinel client
   does not. Do not put it in the shared core on current evidence.

5. **Close the three named gaps before calling the core complete.**
   `writeFault?_storeBytes` and `writeFault?_none_extent` should be single
   shared laws (H1 already does this); `read?_storeBytes_self_u32` should stay
   a u32 adapter in the entry module unless a second width needs it. Also
   decide explicitly whether `heapFrame_mono` belongs in the shared module;
   H1 currently leaves it behind.

6. **The framework ledger is shared infrastructure, and a one-client
   break-even is not a veto.** A general law that one JSON client happens to
   exercise first still belongs in the framework ledger; it is not charged to
   that client's proof-size delta. The requirement is deduplication, not
   single-client profitability.

7. **No additive numbers until H1 and H3 are deduplicated.** H1 and H3 share
   33 names, 29 identical bodies (222 body lines / 2016 tokens), and H3 keeps
   30 same-named writer copies (192 / 1659). Adding H1's −499 net helper lines
   to H3's −1/−183 writer delta, or adding the two framework token totals,
   double-counts the same laws. Quote the union only after one module is
   chosen and the duplicate declarations and client copies are removed.

## 6. Caveats and unverified points

- This item ran no Lean or Zig build. The H0 baseline build and axiom report
  are the only kernel evidence reproduced here; H1–H4 were measured from their
  worktree sources. The H3/H4 kernel status is therefore an inherited lane
  claim, not a check performed by this item.
- The H1 lane ledger uses a different, unrecorded counting rule. Its
  1977→1017 and 461/3549 figures must not be mixed with the H0-rule figures in
  §§2–3.
- The H3 "387 relocated helpers" figure is a source-line figure; the measured
  span is 383 lines for the 32 declarations. Declaration-boundary conventions
  explain the difference.
- Term-mode bodies count as zero under the shared rule (H1
  `storeBytes_frame`), so the H1 framework's 389/3542 understates its real
  logical content relative to H3's tactic-mode copy.
- Direct-reference use counts understate transitive use and include some laws
  used only inside the framework. `storeBytes_frame` is the clear example.
- H4's held-out tree is uncommitted and identical to H3 except for the
  sentinel proof; the decision rests on that diff, not on a separate build.
- The H1 module's location under `Zigolean/Writer` is wrong for a generic
  `Heap`/`Ptr` library. Adoption without relocation would spread a writer
  namespace into the entry-buffer proof.

## 7. Commands run

All counting was done with the H0 harness on the pinned lane trees:

```bash
# Baseline and lane body/token counts (H0 rule)
python3 /home/gavin/.omp/wt/h0/docs/planning/hoare-spike-baseline/count_lean_bodies.py \
  --json /tmp/body-<lane>.json \
  <lane>/Zigolean/Writer/PushRecProof.lean \
  <lane>/Zigolean/ParserProof/Compiled/Entries.lean \
  <lane>/Zigolean/ParserProof/Compiled/Production.lean \
  <lane>/Zigolean/Theory/Source/PackNonzero.lean \
  [<lane>/Zigolean/Writer/StoreFacts.lean] \
  [<lane>/Zigolean/Theory/Hoare/Triple.lean] \
  [<lane>/Zigolean/Theory/Hoare/Spatial.lean]
```

Lanes: `h0`, `hs1`, `hs2`, `hs3`, `h4s` under `/home/gavin/.omp/wt/`.

```bash
# Target and declaration tables from the JSON
jq -r '.files | to_entries[] | .key as $f | [.key, ([.value[].body_lines]|add), ([.value[].body_tokens]|add), (.value|length)] | @tsv' /tmp/body-<lane>.json

# Diff-based classification: added/removed declarations, relocated versus new
git -C <lane> diff --stat
git -C <lane> diff -- Zigolean/Writer/PushRecProof.lean
git -C <lane> diff -- Zigolean/ParserProof/Compiled/Entries.lean
diff -u /home/gavin/.omp/wt/hs3/Zigolean/Theory/Hoare/Spatial.lean \
        /home/gavin/.omp/wt/h4s/Zigolean/Theory/Hoare/Spatial.lean
diff -u /home/gavin/.omp/wt/hs3/Zigolean/ParserProof/Compiled/Entries.lean \
        /home/gavin/.omp/wt/h4s/Zigolean/ParserProof/Compiled/Entries.lean

# Actual use: direct references in client proof bodies, local copies excluded
grep -n 'Zigolean\.Spatial\.' <lane>/Zigolean/Writer/PushRecProof.lean \
  <lane>/Zigolean/ParserProof/Compiled/Entries.lean
```

The declaration-level extraction and use scripts were temporary files under
`/tmp`; they are not part of the repository.

## 8. Recommended follow-up ledger

After one module is chosen and the duplicates are removed, re-run the same H0
harness and publish a single table with:

- client target bodies unchanged from §2.1;
- client adapter bodies from §2.2;
- one framework module with the union of H1's relocated laws and the H3 core,
  minus the duplicate `read?_fault_none` / `read?_fault_none_aux` and the
  duplicate frame-transitivity presentation;
- `tapePrefix_storeBytes_disjoint` reported separately as writer-specific;
- no summed H1+H3 savings.

## 9. Migration outcome

The migration adopted H1 and H3 and deduplicated them into the canonical
modules; H2 was initially measured negative in §3 and was subsequently adopted
in Phase 3 as general infrastructure plus a writer application. The measured
tables in §§2–3 remain the `a66f156` record; the counts below are the delivered
ones.

H1 was adopted and deduplicated into
`Zigolean/Semantics/Model/StoreFacts.lean`: 46 declarations, 389 body lines /
3542 tokens. The generic namespace replaces the pre-migration writer path.

H3 was adopted as `Zigolean/Theory/Hoare/Spatial.lean` — 3 theorems, 20 / 150,
plus 3 witness definitions. The 32 relocated helpers were folded into
`StoreFacts` rather than kept as a second copy; the two overlap witnesses
remain as evidence. The 33 shared names and 29 identical bodies were reduced
to one copy each.

For H2, §5 recommendation 2 is superseded by Phase 3. `Triple.lean` was
adopted with 13 theorems, 107 body lines / 1274 tokens, and `pushRec_correct`
is proved through `SSpec`/`STriple` with its statement unchanged. The framework
cost is reported in the framework ledger; no client saving is claimed.

The predicates `TapePrefix` and `PrefixDisjoint` are defined once in
`Zigolean/Writer/PushRecDefs.lean`. `TapePrefix` is reused by the
entry/consumer/caller/writer proofs, and `PrefixDisjoint` by the writer and the
release-safety proof at `Zigolean/ReleaseFast/Safety/Alloc.lean:121`. Only
`tapePrefix_storeBytes_disjoint` is writer-specific.

Final counts: 52 union names, 33 shared, 29 identical bodies, 50 canonical
theorem instances (46 + 3 + 1); zero identical-body pairs, zero alias/export
declarations, zero old public names. No additive H1+H3 figure is published.

The `Triple.lean:14` import of `Zigolean.JsonSurface.DenoteExt.Machine` is
generic surface-machine vocabulary and residual interface debt; the separate
JSON example re-layering item owns the move.
