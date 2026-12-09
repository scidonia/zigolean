# Proof-refactor duplicate census

**Base:** `9a961bf` (proof-layer migration complete). **Measured:** 9 December 2026.
**Scope:** every `Zigolean/**/*.lean` theorem or lemma with a `:= by` body.
**Result:** 76 cross-file exact-body groups, of which 48 are non-trivial; 457
lines and 3417 tokens are text-equal to a retained copy in those 48 groups.
That is an upper bound, not a guarantee: 8 lines / 78 tokens are
namespace-dependent adapters, and the 58-line `literalOf` script needs
generalization before it can be shared. The two large true-lemma clusters are
the ReleaseFast walk trio and a previously unnamed StringBody/StringBytes
verdict cluster. The ModelFull/Agreement contract families are statement-level
adapters, not duplicate proofs.

This is a measurement document. It changes no Lean source.

## 1. Method

### 1.1 Instrument

The measurement uses the existing H0 harness,
`docs/planning/hoare-spike-baseline/count_lean_bodies.py`. Its
`declarations(path)` splits each file into top-level `theorem`/`lemma`
declarations at the first `:= by`, and records:

- `body_lines`: nonblank, noncomment lines after `:= by`, including a
  tactic on the same line;
- `body_tokens`: lexical tokens after comment and blank-line removal;
- `body_norm`: the body with comments and blank lines removed and each line
  stripped;
- `header`: the declaration text through `:= by`, with `private`/`protected`
  removed and whitespace collapsed.

The harness's own duplicate rule is "same declared name in two files and equal
`body_norm`". That rule was run unchanged. A separate extension used the same
`declarations`/`normalize_body` functions to group by normalized body
regardless of name, so a copied proof under a different name is visible.

### 1.2 Counting and removable size

A **group** is a set of declarations in at least two files with equal
`body_norm`. Within a group, the retained copy is the one with the smallest
`(body_lines, body_tokens)`; every other copy is counted as removable. This
understates a multi-copy group slightly when comment volume differs and avoids
claiming more than one retained copy. A group of `n` copies contains
`n (n - 1) / 2` duplicate pairs.

The H0 command-line rule reports one copy per *pair*, so its total (266 lines /
2073 tokens) is not comparable with the group total above (457 / 3417). The
group total is the one used for ranking.

### 1.3 Classification

Each group is classified from normalized text:

- **same name and statement**: same declared short name and equal statement
  signature (the header with the declaration name and modifiers removed);
- **different names, same statement**: equal statement signature, different
  short names;
- **same body, different statement**: equal body, different statement
  signature. This is a copied proof script, not necessarily one reusable
  lemma.

"Same statement" is textual normalization, not Lean elaboration. Section 6
records where equal text resolves to different constants.

## 2. Totals

All 327 Lean files under `Zigolean/` were scanned.

| Measure | Count |
|---|---:|
| theorem/lemma declarations | 4110 |
| with a `:= by` body | 3451 |
| cross-file exact-body groups | 76 |
| non-trivial groups | 48 |
| trivial groups | 28 |
| non-trivial duplicate pairs | 381 |
| trivial duplicate pairs | 18588 |
| non-trivial removable lines | 457 |
| non-trivial removable tokens | 3417 |
| trivial removable lines | 391 |
| trivial removable tokens | 728 |
| H0 same-name pairs | 76 |
| H0 same-name pairs with equal headers | 74 |
| same-short-name, different-body collisions | 40 |

The 48 non-trivial groups split as follows.

| Kind | Groups | Removable lines | Removable tokens | Pairs |
|---|---:|---:|---:|---:|
| same name and statement | 22 | 141 | 1125 | 32 |
| different names, same statement | 13 | 170 | 1420 | 21 |
| same body, different statement | 13 | 146 | 872 | 328 |

The 328 pairs in the last row are dominated by a 24-member witness group; its
46 lines / 138 tokens are small `decide`-style witnesses. The 28 trivial groups
account for the remaining 18,588 pairs; they are one-token witness and fixture
bodies and are not ranked. Section 7 records
the excluded trivia.

## 3. Candidate families

`intra` counts groups whose members all lie in the family. `cross` counts
groups with members in the family and outside it; the `cross` figures are the
member-side lines/tokens only. `true` means equal statement signature; `script`
means equal body with a different statement. Trivial groups are excluded.
Families not named in the DAG are marked additional.

| Family | Intra true | Intra script | Cross true | Cross script | Intra / cross groups |
|---|---|---:|---:|---:|---|---:|
| ReleaseFast walk trio (`TermBranch`, `WalkRepair`, `Body/ScanBranch`) | 94 L / 724 T | 0 | 3 L / 26 T | 4 L / 10 T | 7 / 3 |
| StringBody + StringBytes (additional) | 83 L / 747 T | 9 L / 77 T | 13 L / 98 T | 2 L / 5 T | 5 / 5 |
| ReferenceFull | 12 L / 75 T | 58 L / 464 T | 45 L / 362 T | 6 L / 50 T | 5 / 8 |
| Reference | 0 | 0 | 4 L / 61 T | 0 | 0 / 1 |
| Lowering | 19 L / 218 T | 0 | 15 L / 102 T | 0 | 7 / 1 |
| ModelFull | 0 | 0 | 18 L / 151 T | 47 L / 182 T | 0 / 6 |
| Agreement | 0 | 0 | 22 L / 177 T | 0 | 0 / 5 |
| Denote, DenoteExt, DenoteKernel, DenoteSigned | 0 | 4 L / 22 T | 0 | 0 | 2 / 0 |
| Writer (including Writer/Callers) | 0 | 0 | 0 | 16 L / 78 T | 0 / 3 |
| PackNonzero | 0 | 0 | 0 | 0 | 0 / 0 |
| Provenance | 0 | 0 | 0 | 0 | 0 / 0 |

Family notes:

- **ReleaseFast walk trio.** Seven true-lemma groups, all same-name and
  same-statement. Every group has a public copy in `TermBranch`. Two are
  public in both `TermBranch` and `WalkRepair`, in the same namespace
  `Zigolean.ReleaseFast.Public`: `entryArray_epAt_eq_stage1` and
  `modelEpAt_eq_stage1_epAt`. Three have a private `WalkRepair` copy and a
  private `Body/ScanBranch` copy; the remaining two have only the private
  `ScanBranch` copy. No current module imports both `TermBranch` and
  `WalkRepair`, so the duplicate public names do not break the build, but they
  cannot be imported into one environment. This is the strongest extraction
  cluster.
- **StringBody + StringBytes.** Two three-member groups, one for
  `bodyVerdictFrom` and one for `rawVerdictFrom`, each 40 lines / 362 tokens
  removable. The statements resolve to the shared definitions in
  `StringBody/Verdict.lean` and `StringBytes/RawVerdict.lean`; the copies are
  true duplicates. In the `bodyVerdictFrom` group
  `bodyVerdictFrom_pair_fail` is public and the other two copies are private;
  the `rawVerdictFrom` group is entirely private. This cluster is not named in
  the DAG.
- **ReferenceFull.** The 58 lines / 464 tokens of script duplication are the
  three `literalOf` lemmas (`literalOf_classes`, `literalOf_getD_lt`,
  `literalOf_isScalarClass`), which share one 29-line proof script but have
  different statements. The true-lemma duplication is small and mostly
  private. The cross true figures include `coveredPre_empty` (25 L / 149 T),
  `range_split` (8 L / 122 T), and `hex4_eq_hex4Nat` (8 L / 69 T).
- **Lowering.** All seven intra groups are private helpers duplicated between
  `Pack/Compose` and `Pack/Loop`; `Compose` imports `Loop`, so the copies are
  module-local shadows. The only cross group is `readByte_map_range` against
  `Representation/List` and `Representation/Reverse`.
- **ModelFull and Agreement.** No intra duplication. The cross true figures
  include `getElem?_of_getD_lt` (10 L / 73 T), the two `Entry.walk*_contract`
  wrappers (8 L / 78 T total), `acceptPush_pushRecord` (2 L / 19 T), and
  `pushM_steps` (2 L / 7 T). The two wrappers are textually identical but
  resolve `Entry.walk_contract` in their own namespace, so they are not one
  removable proof (Section 6). The cross script figure is the 24-member
  witness group.
- **Denote variants.** Two small script groups, both in
  `Denote/Simulation` vs `DenoteExt/Simulation`. The family has 567 declarations
  that the H0 theorem rule does not count (definitions and structures), so this
  is not a decision about the family.
- **Writer.** The only groups are three script copies in `Writer/MemSafe`
  against `Semantics/Exec/MemSafe`; none are in `Writer/Callers`.
- **PackNonzero, Provenance.** No exact duplicate group, trivial or not.

## 4. Ranking

### 4.1 Extraction candidates

Ranked by measured removable true-lemma lines/tokens first, then by overlap
risk. "Risk" covers namespace resolution, public-name callers, private
witnesses, and cross-family ownership.

| Rank | Cluster | Measured removable | Risk | Why |
|---:|---|---:|---|---|
| 1 | ReleaseFast walk trio | 94 L / 724 T (7 groups) | medium | Seven true duplicates across three files; two public same-namespace names; public callers in `WalkGeometry`; `ScanBranch` copies are private and cannot be imported back. |
| 2 | StringBody/StringBytes verdict lemmas | 83 L / 747 T (5 groups) | low | Two 40 L / 362 T true duplicates on shared `bodyVerdictFrom`/`rawVerdictFrom`; private copies in the same parent namespace. Not in the DAG. |
| 3 | ReferenceFull + Reference/ReferenceFull | 57 L / 437 T true, plus 58 L / 464 T script | medium-high | `coveredPre_empty` needs its private witnesses exported; `range_split` copies are private; `literalOf` shares a script but not a statement. |
| 4 | Lowering | 34 L / 320 T | medium | Private helpers in `Compose` shadow `Loop`; `readByte_map_range` crosses into `Representation` and needs a `Memory`-level home. |
| 5 | ModelFull/Agreement | 14 L / 99 T genuinely removable | high | The 13 contract declarations are intentional client adapters; the two `Entry.walk*_contract` copies are namespace-dependent. Only `getElem?_of_getD_lt` (10 L / 73 T), `acceptPush_pushRecord` (2 L / 19 T), and `pushM_steps` (2 L / 7 T) are clean. |
| 6 | Denote variants | 4 L / 22 T | unknown | Theorem-body duplication is negligible; 567 declarations are outside the H0 rule. A definition/statement census is required before any extraction. |

### 4.2 Triples/spatial candidates

These are application candidates for the landed `Theory.Hoare.Triple` and
`Semantics.Model.StoreFacts`/`Spatial` layers. The census gives them no
duplicate-body basis; their cost/benefit must be measured in client obligation
count and proof size, not in removed copies.

| Candidate | Exact duplication | Finding |
|---|---:|---|
| Writer/Callers (`openObject`, `objectLoop`) | 0 intra groups | No duplicate proof body in `Writer/Callers/*`; the only Writer groups are three script copies in `Writer/MemSafe` against `Semantics/Exec/MemSafe` (16 L / 78 T). Triples/spatial may still reduce composition, but there is nothing to deduplicate by body equality. |
| PackNonzero (`packNonzero_correct`) | 0 groups | 12 theorem declarations, zero exact duplicates; the generic-layer value must be measured by the adapter size and the client proof. |

### 4.3 Not extraction candidates

- **Provenance.** 64 theorem declarations, zero exact duplicates.
- **Reference alone.** No intra duplication; its only group is the shared
  `range_split` copy with ReferenceFull (Section 4.1, rank 3).
- **Writer/PackNonzero/Denote definitions.** The census counts proof bodies;
  these families are definition-heavy and are not decided by it.

## 5. Exact duplicate groups

Non-trivial groups only. `removable` is the group total after retaining the
smallest copy. A group of `n` members has `n (n - 1) / 2` pairs.

### 5.1 Same name and statement

| Names | Sites | Removable |
|---|---|---:|
| `entryArray_epAt_eq_stage1` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:309`; `Zigolean/ReleaseFast/Public/TermBranch.lean:1048`; `Zigolean/ReleaseFast/Public/WalkRepair.lean:275` | 36 L / 286 T |
| `isQuoteB_alignByte_of_doc` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:51`; `Zigolean/ReleaseFast/Public/TermBranch.lean:298`; `Zigolean/ReleaseFast/Public/WalkRepair.lean:335` | 18 L / 130 T |
| `modelEpAt_eq_stage1_epAt` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:501`; `Zigolean/ReleaseFast/Public/TermBranch.lean:1036`; `Zigolean/ReleaseFast/Public/WalkRepair.lean:265` | 14 L / 86 T |
| `docU8_getD` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:36`; `Zigolean/ReleaseFast/Public/TermBranch.lean:281`; `Zigolean/ReleaseFast/Public/WalkRepair.lean:320` | 12 L / 82 T |
| `getElem?_of_getD_lt` | `Zigolean/ParserProof/Agreement/ContractScalar.lean:139`; `Zigolean/ParserProof/ModelFull/Containers.lean:511` | 10 L / 73 T |
| `oddRun_add_two_false_of_backslash` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:70`; `Zigolean/ReleaseFast/Public/TermBranch.lean:321` | 6 L / 70 T |
| `hex4_eq_hex4Nat` | `Zigolean/ParserProof/ReferenceFull/BodyBridge.lean:71`; `Zigolean/ParserProof/StringBytes/RawModel.lean:45` | 8 L / 69 T |
| `alignByte_docU8` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:45`; `Zigolean/ReleaseFast/Public/TermBranch.lean:290`; `Zigolean/ReleaseFast/Public/WalkRepair.lean:329` | 6 L / 58 T |
| `Entry.walkNopol_contract` | `Zigolean/ParserProof/Agreement/ContractEntry.lean:169`; `Zigolean/ParserProof/ModelFull/Contracts.lean:270` | 4 L / 39 T (textual; see §6.2) |
| `Entry.walkPol_contract` | `Zigolean/ParserProof/Agreement/ContractEntry.lean:176`; `Zigolean/ParserProof/ModelFull/Contracts.lean:276` | 4 L / 39 T (textual; see §6.2) |
| `ult_guard` | `Zigolean/Lowering/Pack/Compose.lean:134`; `Zigolean/Lowering/Pack/Loop.lean:203` | 3 L / 32 T |
| `signExtend64_ofNat` | `Zigolean/Lowering/Pack/Compose.lean:129`; `Zigolean/Lowering/Pack/Loop.lean:198` | 2 L / 29 T |
| `runFuel_two_jumps` | `Zigolean/Lowering/Pack/Compose.lean:121`; `Zigolean/Lowering/Pack/Loop.lean:190` | 1 L / 29 T |
| `signExtend_ofNat_toNat` | `Zigolean/Lowering/Load/Basic.lean:133`; `Zigolean/Lowering/Rel/Sim.lean:82` | 2 L / 23 T |
| `getD_cons_cons_add_two` | `Zigolean/ParserProof/StringBody/Domains.lean:137`; `Zigolean/ReleaseFast/Public/TermBranch.lean:85` | 1 L / 21 T |
| `acceptPush_pushRecord` | `Zigolean/ParserProof/Agreement/ContractScalar.lean:152`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:1076` | 2 L / 19 T |
| `oddRun_succ_false_of_not_backslash` | `Zigolean/ReleaseFast/Body/ScanBranch.lean:64`; `Zigolean/ReleaseFast/Public/TermBranch.lean:313` | 2 L / 12 T |
| `ofNat_ofNat_toNat` | `Zigolean/Lowering/Pack/Compose.lean:152`; `Zigolean/Lowering/Pack/Loop.lean:279` | 2 L / 9 T |
| `pushM_steps` | `Zigolean/ParserProof/Agreement/ContractScalar.lean:62`; `Zigolean/ParserProof/Safety/Entry.lean:68` | 2 L / 7 T |
| `spanFrom_escape_nil` | `Zigolean/ParserProof/StringBody/Domains.lean:193`; `Zigolean/ReleaseFast/Public/TermBranch.lean:113` | 2 L / 5 T |
| `dstFrame_refl` | `Zigolean/Lowering/Pack/Compose.lean:173`; `Zigolean/Lowering/Pack/Loop.lean:250` | 2 L / 4 T |
| `bytesOf_nil` | `Zigolean/ParserProof/ReferenceFull/ScalarBridge.lean:319`; `Zigolean/ParserProof/StringBody/ScanBridge.lean:97` | 2 L / 3 T |

### 5.2 Different names, same statement

| Names | Sites | Removable |
|---|---|---:|
| `bodyPairFail`, `bodyVerdictFrom_pair_fail`, `bodyVerdictFrom_pair_lone` | `Zigolean/ParserProof/StringBody/ScanBridge.lean:537`; `Zigolean/ParserProof/StringBytes/Composition.lean:160`; `Zigolean/ParserProof/StringBytes/RawVerdict.lean:384` | 40 L / 362 T |
| `rawVerdictFrom_pair_fail`, `rawVerdictFrom_pair_lone` | `Zigolean/ParserProof/StringBytes/Composition.lean:131`; `Zigolean/ParserProof/StringBytes/RawBridge.lean:717`; `Zigolean/ParserProof/StringBytes/RawVerdict.lean:354` | 40 L / 362 T |
| `readByte_map_range`, `readByte_range_map` | `Zigolean/Lowering/Load/Basic.lean:151`; `Zigolean/Representation/List.lean:548`; `Zigolean/Representation/Reverse.lean:1062` | 30 L / 204 T |
| `coveredPre_empty`, `coveredPre_empty_pin` | `Zigolean/ParserProof/Compiled/Reachable.lean:316`; `Zigolean/ParserProof/ReferenceFull/Defs.lean:340` | 25 L / 149 T |
| `range_split`, `range_split'` | `Zigolean/ParserProof/Reference/Gap.lean:206`; `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:119`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:62` | 8 L / 122 T |
| `gep_eval`, `nextLoad_gep_eval` | `Zigolean/Lowering/Load/Basic.lean:172`; `Zigolean/Lowering/Rel/Sim.lean:139` | 7 L / 92 T |
| `docU8_getD`, `docU8_getD_eq` | `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:77`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:40` | 8 L / 38 T |
| `spanFrom_quote`, `spanFrom_quote_local` | `Zigolean/ParserProof/StringBody/Domains.lean:185`; `Zigolean/ParserProof/StringBody/ScanBridge.lean:1212` | 3 L / 23 T |
| `producedExecution_allocationSufficient`, `producedExecution_sufficient` | `Zigolean/ReleaseFast/Public/Repaired.lean:243`; `Zigolean/ReleaseFast/Public/StatusOutput.lean:60` | 3 L / 23 T |
| `docScalar_of_byte`, `docScalar_of_byte'` | `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:234`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:407` | 1 L / 18 T |
| `getD_take`, `getD_take'` | `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:94`; `Zigolean/ParserProof/ReferenceFull/ScalarBridge.lean:277` | 1 L / 11 T |
| `blockSizeOf`, `nodeBlockSizeOf` | `Zigolean/Elab/Basic.lean:492`; `Zigolean/Elab/Node.lean:374` | 2 L / 8 T |
| `docU8_len`, `docU8_length` | `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:71`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:35` | 2 L / 8 T |

### 5.3 Same body, different statement

These are copied proof scripts, not one reusable lemma unless the statement is
generalized.

| Names | Sites | Removable |
|---|---|---:|
| `literalOf_classes`, `literalOf_getD_lt`, `literalOf_isScalarClass` | `Zigolean/ParserProof/ReferenceFull/DiagLemmas.lean:196`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:470`; `Zigolean/ParserProof/ReferenceFull/ScalarLeaf.lean:505` | 58 L / 464 T |
| 24 witness names | 24 sites in `ParserProof/Diagnostics/Exact.lean`, `ModelFull/Containers.lean`, `ModelFull/Contracts.lean`, `ModelFull/GapTrailing.lean` | 46 L / 138 T |
| `bytesOf_body_esc`, `bytesOf_body_pair`, `bytesOf_body_u`, `bytesOf_pair_rest` | `StringBody/ScanBridge.lean:575,580,586,592`; `StringBytes/RawBridge.lean:70,75,81` | 6 L / 66 T |
| `accept_array_one`, `deep_100_accepted`, `old_fuel_129_truncates`, `out_of_bounds_short_staging`, `wEsc_model`, `wLimit_model` | `ModelFull/Depth.lean:97,134,148`; `ReferenceFull/Agreement.lean:374,417`; `ReferenceFull/Divergences.lean:211` | 5 L / 50 T |
| `enormalTerminal_not_memFault`, `normalTerminal_not_memFault` | `Semantics/Exec/MemSafe.lean:82`; `Writer/MemSafe.lean:96` | 6 L / 30 T |
| `enormalTerminal_not_run`, `normalTerminal_not_run` | `Semantics/Exec/MemSafe.lean:91`; `Writer/MemSafe.lean:106` | 6 L / 30 T |
| `accept_string_abc`, `over_limit_129`, `over_limit_129_padded` | `ModelFull/Depth.lean:107,120`; `ReferenceFull/Divergences.lean:202` | 2 L / 26 T |
| `ememFaultTerminal_not_run`, `memFaultTerminal_not_run` | `Semantics/Exec/MemSafe.lean:100`; `Writer/MemSafe.lean:116` | 4 L / 18 T |
| `outcomeS_eq` | `JsonSurface/Denote/Simulation.lean:117`; `JsonSurface/DenoteExt/Simulation.lean:159` | 2 L / 16 T |
| `bodyList_length`, `bodyList_width` | `StringBody/ContractRefine.lean:33`; `StringBody/ScanBridge.lean:1265` | 3 L / 11 T |
| `spanFrom_esc_cons`, `spanFrom_esc_skip`, `spanFrom_escape_cons` | `StringBody/Domains.lean:199`; `ReleaseFast/Body/ScanBranch.lean:216`; `ReleaseFast/Public/TermBranch.lean:118` | 4 L / 10 T |
| `pushWord_capacity`, `pushWord_fst_doc` | `ReferenceFull/AbortFree.lean:86`; `ReleaseFast/Public/WalkCoverage.lean:72` | 2 L / 7 T |
| `outcomeS_permits_iff` | `JsonSurface/Denote/Simulation.lean:324`; `JsonSurface/DenoteExt/Simulation.lean:499` | 2 L / 6 T |

## 6. False positives and namespace resolution

### 6.1 Same short name, different body

The scan found 40 short names declared in two or more files with at least two
distinct bodies. These are not duplicates and are excluded from every total.

Thirteen are the ModelFull/Agreement contract names: `Helpers.isWs_contract`,
`Error.walkInvalid_contract`, `Error.walkLimit_contract`,
`Number.numGrammar_contract`, `Literal.neLit_contract`,
`Value.scalarAt_contract`, `Value.stringValueAt_contract`,
`Value.valueAtToken_contract`, `Body.walkBody_contract`,
`Container.arrayLoop_contract`, `Container.objectLoop_contract`,
`Entry.parseValueAt_contract`, `Entry.walk_contract`. In every case the
statement is identical and the ModelFull body is a deliberate adapter of the
form `simpa [run] using Agreement...`; the run definition is the difference.
Removing the adapter would delete the ModelFull unfolding, not a duplicate.

The highest-similarity collisions that are not already exact pairs are
near-duplicates, not exact copies: `stagedClose_eq_stage1` 0.9545,
`stagedQuote_eq_stage1` 0.94, `ssteps_simulates` 0.8846,
`packedWord_lt_two_pow_64` 0.8824, `literalOf_getD_lt` 0.875, and
`foldr_lor_eq_add` 0.8519. Four further collisions (`docU8_getD`,
`loadValue_byte`, `natToBytes_byte`, `ofNat_toNat`) score 1.0 only because an
exact pair exists among their members; their remaining member is a
near-variant. None of these are counted in Section 2.

### 6.2 Equal text, different constants

Normalized text equality is not elaborated-term equality. Three cases matter:

- **`Entry.walkNopol_contract` / `Entry.walkPol_contract`.** The bodies are
  byte-identical across Agreement and ModelFull, but they call
  `Entry.walk_contract` unqualified. In `Agreement/ContractEntry` that resolves
  to the Agreement lemma; in `ModelFull/Contracts` it resolves to the local
  ModelFull adapter. The two copies are therefore not the same proof term.
  They are listed in Section 5.1 as text-equal, but the 8 L / 78 T is not
  counted as removable for R2.
- **`coveredPre_empty` / `coveredPre_empty_pin`.** The bodies are identical,
  but the Compiled copy uses private `emptyInput`/`emptyState` definitions
  local to `Compiled/Reachable`, while the ReferenceFull lemma uses private
  definitions in `ReferenceFull/Defs`. The two `CoveredPre` definitions in the
  tree are also different: `Agreement/Defs.lean:124` is the literal-only
  predicate, `ReferenceFull/Defs.lean:124` is the full entry domain. The
  duplicate 25 L / 149 T is real, but the fix is to export the ReferenceFull
  witnesses (or a public empty-state value), not simply to delete a lemma.
- **`range_split`.** The three copies are private in three namespaces.
  `ReferenceFull/ScalarLeaf` imports `Reference/Gap`, but the private copy
  shadows the imported one, so the import does not make the duplicate
  reachable. Making one copy public in `ReferenceFull/DiagLemmas` and deleting
  the ScalarLeaf copy removes the intra-family duplicate; the `Reference/Gap`
  copy remains a separate family decision.

## 7. Scope gaps

- **Definitions are not counted.** The H0 rule counts only `theorem`/`lemma`
  with `:= by`. The tree also has 3180 `def`, 281 `structure`, 132
  `inductive`, 32 `abbrev`, 7 `instance`, 1 `class`, and 1 `axiom`
  declarations. 659 theorem/lemma declarations are term-mode or otherwise have
  no `:= by` body and are not counted. Candidate-family uncovered counts:
  Denote variants 567, Lowering 284, ReferenceFull 124, ModelFull 89,
  Provenance 64, Agreement 52, Writer 32, ReleaseFast walk trio 21,
  PackNonzero 20, StringBody/StringBytes 65. The Denote family in particular
  cannot be judged by a proof-body census.
- **The H0 duplicate rule is same-name only.** The 15 different-name groups
  in Section 5.2 would be invisible to it. The 76 same-name pairs and the 76
  exact groups are not the same set.
- **Exact body equality misses near-duplicates.** Section 6.1 lists the
  closest same-name pairs; the 0.94 `stagedQuote`/`stagedClose` pairs are
  large and nearly identical but not exact.
- **Line wrapping is not normalized.** Two groups are token-equal but not
  body-equal: `wordBytes_get`/`wordBytes_get!` (69 tokens) and
  `natToBytes_byte` (49 tokens). They are not in the 457 L / 3417 T total.
- **Witness and fixture one-liners dominate the count.** The 28 trivial groups
  contribute 391 lines / 728 tokens, but the two largest are a 142-member
  group of one-token bodies and a 118-member group of one-token bodies; a
  24-member `decide` witness group is just over the non-trivial threshold.
  They are counted in Section 2 only to keep the raw total honest and are
  excluded from the ranking.
- **The census measures bodies, not statements or definitions.** It cannot
  price a change that only shares a statement, a structure, or a definition.
  The ModelFull/Agreement statement-level duplication is exactly such a case.

## 8. Recommendation

1. **Authorize the ReleaseFast walk-trio extraction first.** It has the
   largest true-lemma cluster (94 L / 724 T over seven groups) and also
   resolves two public same-namespace duplicate names between `TermBranch` and
   `WalkRepair`. Keep the public names available to `WalkGeometry`, which
   currently imports `WalkRepair`, and to the `TermBranch` clients.
2. **Add an extraction item for StringBody/StringBytes.** The two
   `bodyVerdictFrom`/`rawVerdictFrom` pair-failure lemmas are 40 L / 362 T
   each, true duplicates on shared verdict definitions. This cluster is not in
   the current DAG and is the second-largest measurable saving.
3. **Scope R3 to the true-lemma groups, not the `literalOf` script.** Take
   `coveredPre_empty` (25 L / 149 T) with its witness export, `range_split`
   (8 L / 122 T), and the small ReferenceFull alias lemmas. Treat the 58 L /
   464 T `literalOf` script as a separate generalization experiment: its three
   statements differ, so a shared lemma is not immediate. Coordinate
   `hex4_eq_hex4Nat` (8 L / 69 T) with the StringBytes cluster rather than
   assigning it to R3 by default.
4. **Take R4 only after R3, and treat `readByte_map_range` as shared.** The
   seven Lowering intra groups are 19 L / 218 T of private helpers between
   `Compose` and `Loop` (`Compose` imports `Loop`). The 15 L / 102 T
   `readByte_map_range` duplicate belongs in a `Memory`/`Semantics.Model`-level
   home shared with `Representation`, not in either client.
5. **Narrow R2.** Do not extract the 13 ModelFull/Agreement contract
   adapters; they are intentional client re-realizations. The clean removals
   are `getElem?_of_getD_lt` (10 L / 73 T, with `Containers` importing
   `ContractScalar`), `acceptPush_pushRecord` (2 L / 19 T), and `pushM_steps`
   (2 L / 7 T).
6. **Do not authorize R7 on this census.** Denote variants have 4 L / 22 T of
   theorem-body duplication and 567 uncounted definitions. A definition and
   statement census is the prerequisite.
7. **Keep R5 and R6 as triples/spatial measurements.** Neither has a
   duplicate-body basis: Writer/Callers has zero intra groups, PackNonzero has
   zero groups. Their value must be shown by client obligation count and proof
   size, not by removed copies.
8. **Leave Provenance alone.** Zero exact duplicates in 64 theorem
   declarations.

## Appendix A: commands

The H0 invocation over the whole tree:

```bash
find Zigolean -name '*.lean' | sort > /tmp/r0-all-lean.txt
python3 docs/planning/hoare-spike-baseline/count_lean_bodies.py \
  --json /tmp/r0-h0-all.json $(cat /tmp/r0-all-lean.txt)
```

The extension imported the same module and grouped `declarations(path)` by
`body_norm`, computed a statement signature from `header` with the declaration
name and modifiers removed, and selected the smallest copy as the retained
copy. The two artifacts used for the tables above are the H0 JSON and the
extension JSON; both are measurement artifacts, not repository files.

Namespace and import claims were checked with `grep` and a small import-graph
walk; the relevant modules are `ReleaseFast/Public/{TermBranch,WalkRepair,WalkGeometry}.lean`,
`ReleaseFast/Body/ScanBranch.lean`, `Lowering/Pack/{Compose,Loop}.lean`,
`ParserProof/{ModelFull/Containers,Agreement/ContractScalar,Compiled/Reachable,ReferenceFull/Defs}.lean`,
and `Representation/{List,Reverse}.lean`.

## Appendix B: artifacts

```text
H0 output:          /tmp/r0-h0-all.json       (327 files; 76 same-name pairs)
extension output:   /tmp/r0-census2.json      (76 groups, 40 collisions,
                                               token-equal groups, totals)
group listing:      /tmp/r0-groups.txt
summary fragments:  /tmp/r0-tables.md, /tmp/r0-substantive.tsv
```

The extension script and the artifacts are outside the repository. The census
commits no source and no generated Lean artifact.
