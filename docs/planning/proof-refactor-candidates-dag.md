# Proof-refactor candidate DAG

**Status:** complete (9 December 2026). The DAG closed at base `9a961bf` → final `76f905a`. No item is open: R1, R1b, R2, R3 and R4 landed, R5 and R6 closed without a merge, R7 is not authorized by design, and R8 is this record.

## Outcome

The five landed extractions removed 28 exact-body groups, 286 body lines and 2,346 body tokens, and added none. Dispositions:

- **R1** — 7 groups, 94 lines / 724 tokens. It changed four tracked files at 8 insertions / 230 deletions and added the new 132-line `Zigolean/ReleaseFast/Public/WalkFacts.lean`; the tracked diff stat does not include that new file, and `ScanBranch` is 614 → 541 lines (one added import line above the projected 540).
- **R1b** — 3 groups, 83 lines / 747 tokens. The StringBody/StringBytes pair-verdict cluster found while measuring R1, added as a dependent item.
- **R2** — 3 groups, 14 lines / 99 tokens, including the private `Safety.pushM_steps`.
- **R3** — 7 groups, 46 lines / 354 tokens. Six true-lemma groups plus the trivial-class `getD_drop` / `getD_drop'` copy.
- **R4** — 8 groups, 49 lines / 422 tokens.
- **R0** — census complete at `9a961bf`: 76 groups, 848 lines / 4,145 tokens raw, of which 48 non-trivial groups are 457 lines / 3,417 tokens; 40 same-short-name collisions recorded at that revision.
- **R8** — complete: this final cumulative record.

Closed without a merge, both measured as layer experiments whose reviewed bytes were not landed:

- **R5** — adds 26 client source lines for a uniform saving of 55 body tokens / 2 body lines. It removes no proof obligation and only narrows the proof-term citation set. The raw counter's −110 tokens / −8 lines is not a uniform measure: five declarations moved from `:= by` to term mode, which the counter scores as zero lines and tokens, so the uniform body recount is the measure to quote.
- **R6** — adds 232 lines / 2,164 tokens net for one client; the main proof saves 20 lines / 105 tokens, so break-even is ≈11 clients by lines or ≈21 by tokens. The measured plan is 195 lines / 1,763 words.

Not authorized:

- **R7** — DenoteSigned/Denote/DenoteKernel has only 4 lines / 22 tokens of theorem-body duplication, and 567 declarations fall outside the census rule. A definition and statement census is the prerequisite.

## Items

| ID | Work | Depends on | Final status |
|---|---|---|---|
| R0 | Measure normalized duplicate bodies; rank candidates | — | complete |
| R1 | ReleaseFast walk/entry extraction | R0 | landed, 7 groups / 94 L / 724 T |
| R1b | StringBody/StringBytes verdict extraction | R1 | landed, 3 groups / 83 L / 747 T |
| R2 | ModelFull/Agreement contract extraction | R0 | landed, 3 groups / 14 L / 99 T |
| R3 | Reference/ReferenceFull gap/scan extraction | R0 | landed, 7 groups / 46 L / 354 T |
| R4 | Lowering fuel/value extraction | R3 | landed, 8 groups / 49 L / 422 T |
| R5 | Triple/Spatial on `Writer/Callers` | landed Triple/Spatial | closed, no merge |
| R6 | Triple on core `Stmt`/`Config` | landed Triple | closed, no merge |
| R7 | DenoteSigned/Denote/DenoteKernel extraction | R0 | not authorized |
| R8 | Cumulative verification and final record | R1–R4 | complete |

## Cumulative census

The instrument is the existing harness `docs/planning/hoare-spike-baseline/count_lean_bodies.py`. It splits a file at the first `:= by` and measures only `theorem` and `lemma` declarations that have a tactic body; **term-mode bodies score zero**. A group is declarations in at least two files with equal normalized body, and the retained copy is the smallest `(lines, tokens)` one. The 848 / 4,145 figure is the **raw total including trivial groups**; 457 / 3,417 is the non-trivial headline (48 groups), and both must not be quoted as the same measure. The final 562 / 1,799 is again the raw total.

| Measure | Base `9a961bf` | Final `76f905a` | Delta |
|---|---:|---:|---:|
| Lean files | 327 | 328 | +1 |
| theorem/lemma declarations | 4,110 | 4,073 | −37 |
| `:= by` bodies | 3,451 | 3,414 | −37 |
| Exact-body groups | 76 | 48 | −28 (0 added) |
| Removable lines (raw) | 848 | 562 | −286 |
| Removable tokens (raw) | 4,145 | 1,799 | −2,346 |

The final 48 groups split into 21 non-trivial groups of 172 lines / 1,079 tokens and 27 trivial groups of 390 lines / 720 tokens, summing to 562 / 1,799. The non-trivial split is not `457 − 286 = 171 / 1,071`: R3's seventh group, `getD_drop` / `getD_drop'` (1 line / 8 tokens), is one of the base census's 28 unranked trivial groups, so the delta removes 27 non-trivial groups (457 → 172 lines, 3,417 → 1,079 tokens) and one trivial group (391 → 390 lines, 728 → 720 tokens).

## Per-item construction

The five landed items account for all 28 removed groups. The groups are disjoint across items, nothing was added, and the union is exactly the cumulative delta.

| Item | Groups | L / T | Removed groups (lines/tokens) |
|---|---:|---:|---|
| R1 | 7 | 94 / 724 | `entryArray_epAt_eq_stage1` 36/286; `isQuoteB_alignByte_of_doc` 18/130; `modelEpAt_eq_stage1_epAt` 14/86; `docU8_getD` (three ReleaseFast copies) 12/82; `oddRun_add_two_false_of_backslash` 6/70; `alignByte_docU8` 6/58; `oddRun_succ_false_of_not_backslash` 2/12 |
| R1b | 3 | 83 / 747 | `bodyPairFail` / `bodyVerdictFrom_pair_fail` / `bodyVerdictFrom_pair_lone` 40/362; `rawVerdictFrom_pair_fail` / `rawVerdictFrom_pair_lone` 40/362; `spanFrom_quote` / `spanFrom_quote_local` 3/23 |
| R2 | 3 | 14 / 99 | `getElem?_of_getD_lt` 10/73; `acceptPush_pushRecord` 2/19; `pushM_steps` 2/7 |
| R3 | 7 | 46 / 354 | `coveredPre_empty` / `coveredPre_empty_pin` 25/149; `range_split` / `range_split'` (three copies) 8/122; `docU8_getD` / `docU8_getD_eq` 8/38; `docScalar_of_byte` / `docScalar_of_byte'` 1/18; `getD_take` / `getD_take'` 1/11; `docU8_len` / `docU8_length` 2/8; `getD_drop` / `getD_drop'` 1/8 |
| R4 | 8 | 49 / 422 | `readByte_map_range` / `readByte_range_map` (three copies) 30/204; `gep_eval` / `nextLoad_gep_eval` 7/92; `ult_guard` 3/32; `signExtend64_ofNat` 2/29; `runFuel_two_jumps` 1/29; `signExtend_ofNat_toNat` 2/23; `ofNat_ofNat_toNat` 2/9; `dstFrame_refl` 2/4 |
| **Total** | **28** | **286 / 2,346** | equal to the cumulative delta; 0 groups added |

Sums close: lines `94+83+14+46+49 = 286` and tokens `724+747+99+354+422 = 2,346`. The ordered cumulative chain is 76 → 69 → 66 → 63 → 56 → 48 groups and 848/4,145 → 754/3,421 → 671/2,674 → 657/2,575 → 611/2,221 → 562/1,799.

## Residuals

The 21 non-trivial residual groups total 172 lines / 1,079 tokens. Each remains because it is a different statement, a fixture body, a cross-family script, or a statement-level alias outside the extracted candidate families; none is a leftover duplicate of a landed item.

| Group (names) | L / T | Why it stays |
|---|---:|---|
| `literalOf_classes`, `literalOf_getD_lt`, `literalOf_isScalarClass` | 58/464 | One shared proof script over three different statements; needs generalization, not deletion |
| 24-member `decide` witness group (`badLitArr_model`, `bodyCtl_model`, `isWs_witness`, `trailing_model`, `valueAt_witness_*`, `walk_witness_*`) | 46/138 | Witness and fixture bodies just over the non-trivial threshold |
| `hex4_eq_hex4Nat` | 8/69 | Cross-family StringBytes/ReferenceFull; reserved for that cluster |
| `bytesOf_body_esc`, `bytesOf_body_pair`, `bytesOf_body_u`, `bytesOf_pair_rest` | 6/66 | StringBody/StringBytes script over different statements |
| `accept_array_one`, `deep_100_accepted`, `old_fuel_129_truncates`, `out_of_bounds_short_staging`, `wEsc_model`, `wLimit_model` | 5/50 | ModelFull/ReferenceFull divergence witnesses |
| `Entry.walkNopol_contract` | 4/39 | Namespace-dependent contract adapter, not the same proof term |
| `Entry.walkPol_contract` | 4/39 | Same |
| `enormalTerminal_not_memFault`, `normalTerminal_not_memFault` | 6/30 | Writer/Semantics MemSafe script; cross-family ownership |
| `enormalTerminal_not_run`, `normalTerminal_not_run` | 6/30 | Same |
| `accept_string_abc`, `over_limit_129`, `over_limit_129_padded` | 2/26 | Witness fixtures |
| `producedExecution_allocationSufficient`, `producedExecution_sufficient` | 3/23 | Different-name/same-statement alias in ReleaseFast; no extraction decision taken |
| `getD_cons_cons_add_two` | 1/21 | Cross-family StringBody/ReleaseFast one-liner |
| `ememFaultTerminal_not_run`, `memFaultTerminal_not_run` | 4/18 | Writer/Semantics MemSafe script |
| `outcomeS_eq` | 2/16 | Denote variants; reserved for the unauthorized R7 |
| `bodyList_length`, `bodyList_width` | 3/11 | StringBody script |
| `spanFrom_esc_cons`, `spanFrom_esc_skip`, `spanFrom_escape_cons` | 4/10 | StringBody/ReleaseFast cross-family script |
| `blockSizeOf`, `nodeBlockSizeOf` | 2/8 | Different-name/same-statement alias in Elab; same statement and body under two private names, not a generalizable script |
| `pushWord_capacity`, `pushWord_fst_doc` | 2/7 | ReferenceFull/ReleaseFast cross-family script |
| `outcomeS_permits_iff` | 2/6 | Denote variants; reserved for R7 |
| `spanFrom_escape_nil` | 2/5 | StringBody/ReleaseFast cross-family |
| `bytesOf_nil` | 2/3 | StringBody/ReferenceFull cross-family |

The 27 trivial residual groups total 390 lines / 720 tokens: `HexVal` 142-member (141/141); `Footprint` 118-member (117/117); `abc_ep_*` 49-member (48/96); `atPosPolicy_*` 22-member (21/42); `bodyRefute_verdict_none` 18-member (17/51); `runFuel_jump`/`runFuel_ret`/`runFuel_ret_of_step` (9/63); `bytesOf_body_four`/`_one`/`_three`/`_two` (5/35); `cp3_*`/`nat_add_*` (5/5); `execTerm_condbr_tag`/`_untag` (3/24); `stepE_sound`/`stepS_sound`/`step_sound` (3/18); `readBytes_one`/`readBytes_one_of_readByte` (3/18); `boundaryItem_explicit`/`boundaryItem_r1`/`remainingBranches_complete` (2/12); `pushM_fault_of_room`/`pushM_val_of_room` (2/12); `spanFrom_quote_tail` (1/9); `loadValue_byte` (1/9); `Step.ctrl_run`/`estep_ctrl_run` (1/9); `isNonchar_eq` (1/8); `simpleEscape_eq_isEscByte` (1/8); `ofNat_toNat` (1/7); `bridgeFields_complete`/`executionFactFields_complete` (1/6); `coverageObligations_complete`/`obligationMap_complete` (1/6); `execTerm_ret_int64` (1/6); `abort_branch_guarded`/`producedRuntime_sites` (1/4); `bytesToNat_singleton` (1/4); `execTerm_br` (1/4); `wordByte_toNat` (1/4); `Footprint.mem_def`/`star_holds_iff` (1/2). Every Lowering group that ranked as non-trivial was extracted by R4; only its one-line `runFuel_*`, `execTerm_*`, `readBytes_one`, `loadValue_byte`, `ofNat_toNat` and `bytesToNat_singleton` groups remain here.

39 same-short-name/different-body collisions remain across the tree. Thirteen of them are the intentional ModelFull/Agreement `*_contract` adapters, which are statement-level client re-realizations, not exact duplicates. No collision entry contributes an additional group: where a collision member has an exact pair, that pair is counted once as a residual group.

## Public API delta

All 28 retained declarations occur exactly once at `76f905a`; each statement signature equals its base group copy and each normalized body equals the removed-group key, with no reported problem. Twenty-seven retained declarations are public; `Zigolean.ParserProof.Safety.pushM_steps` stays private by R2's call-site decision.

Five public names disappeared, reconciled as four relocations plus one removal:

- `Zigolean.Lowering.Load.nextLoad_gep_eval` → `Zigolean.Lowering.Rel.gep_eval` (renamed and relocated; destination was private), R4.
- `Zigolean.Lowering.Load.signExtend_ofNat_toNat` → `Zigolean.Lowering.Rel.signExtend_ofNat_toNat` (destination was private), R4.
- `Zigolean.Lowering.Load.readByte_map_range` → `Zigolean.Memory.readByte_map_range` (new shared home; both `Representation` copies removed), R4.
- `Zigolean.ParserProof.ModelFull.getElem?_of_getD_lt` → `Zigolean.ParserProof.Agreement.getElem?_of_getD_lt` (destination promoted), R2.
- `Zigolean.ParserProof.Compiled.coveredPre_empty_pin` removed with no replacement name: the lemma survives as the already-public `Zigolean.ParserProof.ReferenceFull.coveredPre_empty`, and only the duplicate public name is gone.

Fourteen public names were added: the four relocation destinations above, plus ten widened or new public names on retained declarations — `Lowering.Pack.dstFrame_refl`, `Lowering.Pack.ofNat_ofNat_toNat`, `Lowering.Pack.runFuel_two_jumps`, `Lowering.Pack.signExtend64_ofNat`, `Lowering.Pack.ult_guard` (R4 private drops); `ParserProof.Agreement.acceptPush_pushRecord` (R2 promotion); `ParserProof.Reference.range_split` (R3); `ParserProof.ReferenceFull.docScalar_of_byte` (R3, private copy promoted while the primed copy was deleted); `ParserProof.StringBody.spanFrom_quote` (R1b); `ParserProof.StringBytes.rawVerdictFrom_pair_fail` (R1b). Every delta is deliberate: `5 = 4 + 1` and `14 = 4 + 10`.

## Verification

Observed on the final bytes at `76f905a`:

| Check | Observed result |
|---|---|
| Focused build | `Build completed successfully (220 jobs)`, exit 0, no `error:` line, no `sorryAx` |
| Whole build | `Build completed successfully (371 jobs)`, exit 0, no `error:` line, no `sorryAx` |
| Axiom census | 3,574 printed records (2,915 `depends on axioms` plus 659 `does not depend on any axioms`); every set is a subset of `{propext, Classical.choice, Quot.sound}`; zero forbidden sets |
| Dev-shell check | `lake_build_status=0`, `fetch_marker_count=0`, LeanLLVM source and copy sha equal |
| Comparison check | `all 10 checks passed` (harness-exit, pins, table-shape, lean-rows, stock-rows, rejection-tags, harness-verdict, divergence-double, divergence-difference, tree-unchanged) |
| Remote tree | the 328 Lean files are byte-identical to the reviewed worktree (source digest `da5fc81e…`) |

The focused and whole builds ran on the same source tree as the census, and no repository edit accompanied them.

## Gates

- The census counts only `theorem` and `lemma` declarations with a `:= by` body. Term-mode proofs score zero, so the uniform body recount used for R5 is cited separately and never mixed with these totals.
- Extraction preserves every statement: no target weakening, no `sorryAx`, and no axiom outside `{propext, Classical.choice, Quot.sound}`.
- Every public-name change is deliberate and enumerated above; no accidental rename remains.
- Generic layers stay free of `Writer`, `TapePrefix` and `JSON`, and `TapePrefix` remains writer-side. No additive saving is claimed without deduplication.
- This page is the canonical ledger. `docs/planning/proof-refactor-candidates-dag.dot`, `docs/planning/proof-refactor-candidates-dag.mmd` and `assets/proof-refactor-candidates-dag-dark.svg` are derived from an earlier state and were not regenerated; they are not a status source for any item above.
- `docs/planning/proof-refactor-census.md` remains the frozen base measurement at `9a961bf`; its base and totals stand unchanged.
