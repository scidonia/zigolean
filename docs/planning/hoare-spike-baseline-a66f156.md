# Hoare/spatial spike · frozen baseline and measurement harness

**Status.** Baseline frozen at `a66f156`. The target modules, theorem statements,
proof-body counts, axiom lists and the same-named duplicate analysis were
measured from the pinned tree; the H1 ordinary-reuse and H2 triples-only
comparators are recorded in §6 without adopting either variant. Every count
claimed by the
[assessment](./zigolean-hoare-spike-assessment-a66f156.md) reproduces. This
baseline item implemented no variant, edited no target statement, and reworked
no existing proof. The measurement commands are in
[`docs/planning/hoare-spike-baseline/`](./hoare-spike-baseline/).

The assessment and the lemma addendum are untracked working files in the main
checkout, not committed at `a66f156`; the hashes below identify the copies this
baseline used.

| Planning artifact | Absolute path | sha256 |
|---|---|---|
| Assessment | `/home/gavin/dev/Scidonia/zigolean/docs/planning/zigolean-hoare-spike-assessment-a66f156.md` | `455e023be6c8eef95509ac796bb249a2184bbca09398fd2c511660ecb1ceeda1` |
| Lemma addendum | `/home/gavin/dev/Scidonia/zigolean/docs/planning/zigolean-hoare-spike-lemma-addendum.md` | `1bd934e3b571237a5819e1fc9e995d5f935c0c5353e0301223b6ac90516d85f0` |

## 1. Pin and target freeze

Worktree `/home/gavin/.omp/wt/h0`, detached at
`a66f156f2dff2b8f670f5a91eb837dd31775c55c`. `git hash-object` of both target
modules equals `git rev-parse a66f156:<path>`, so the measured bytes are the
pin's bytes. All target statements below are copied from that tree; the
`#check` output in `axioms.txt` elaborates the same types.

| Module | Source sha256 | git blob at `a66f156` |
|---|---|---|
| `Zigolean/Writer/PushRecProof.lean` | `7d31f276321718604d1ca6621d9a993da6e02aaf545803c7af519e5b2359ff21` | `af027e76e9fd6f97c957278195e421adc6ad3652` |
| `Zigolean/ParserProof/Compiled/Entries.lean` | `144efcc324f366f27fd70a8fdafa131b0b082583cc84fa2aa7b002a701adb21e` | `c1bb00cba854ce955aa7882fe7516c5e2a8fd803` |
| `Zigolean/ParserProof/Compiled/Production.lean` | `42aff7d5d69d8654233ab3c93f7c3ca771eb6b9238cb333d9584c41ddc55b1cf` | `07cc04281e642bf71d954baa7f288e8462c5bbc1` |
| `Zigolean/Theory/Source/PackNonzero.lean` | `a6f4b6d8685a8cd14b5050ac1d3f23203caac7d0d991e2c8844e3e1498087d35` | `a20811f6c64a574e7d8b2ccb3b70bef797bca7a9` |
| `lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | — |
| `lakefile.toml` | `d347850863e24062d9367f21cf44a5611c06a6692916907208327fd0f3b40b97` | — |
| `lake-manifest.json` | `7893c11c5e771e8904cfa4d663d31a10c51b8fc1a9e985507f398d9fbaf7e68b` | — |
| `flake.lock` | `32c9a36922c4819259f81c169f5b56ae7e1916297ebbfe9e71ec58b94c674662` | — |

### 1.1 Exact target statements

`Zigolean/Writer/PushRecProof.lean:1082`:

```lean
theorem pushRec_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      SSteps n (SConfig.initial env h pushRecBody) ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws
```

`Zigolean/Writer/PushRecProof.lean:1281` (public core corollary):

```lean
theorem pushRec_correct_core
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws
```

`Zigolean/Writer/PushRecProof.lean:1303` (public total corollary):

```lean
theorem pushRec_total_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (d : Denotation) (n : Nat) (h' : Heap),
      denote pushRecModule = .ok d ∧
      d.surface = some pushRecBody ∧
      entryShape? d =
        some ⟨"pushRec", none,
          [(0, .manyPtr false .u64), (1, .ptr false .u64),
           (2, .u64), (3, .u64), (4, .u64)]⟩ ∧
      Option.map EFunc.body d.entry = some (toEStmt pushRecBody) ∧
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws
```

`Zigolean/ParserProof/Compiled/Entries.lean:1054`:

```lean
theorem writeEntries_spec (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat)
    (hp : p.elem = .u32)
    (hf : ∀ k, k < xs.length → Ptr.writeFault? p h (i + k) = none)
    (hv : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32) :
    ∃ h' : Heap, writeEntries p h i xs = .ok h' ∧ WordsRun p h h' i xs
```

`Zigolean/ParserProof/Compiled/Entries.lean:1145`:

```lean
theorem writeSentinels_spec (p : PtrDesc) (h : Heap) (start n j : Nat)
    (hp : p.elem = .u32) (hn : n < 2 ^ 32)
    (hf : ∀ t, t < j → Ptr.writeFault? p h (start + t) = none) :
    ∃ h' : Heap, writeSentinels p h start n j = .ok h' ∧
      (∀ k, start ≤ k → k < start + j → Ptr.read? p h' k = .ok n) ∧
      (∀ k, k < start → Ptr.read? p h' k = Ptr.read? p h k) ∧
      (∀ a : Alloc, h.lookup p.alloc = some a →
        ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent) ∧
      (∀ t, Ptr.writeFault? p h' t = Ptr.writeFault? p h t) ∧
      HeapFrame h h' (fun id off => id = p.alloc ∧
        p.offset + start * p.elem.bytes ≤ off ∧
        off < p.offset + (start + j) * p.elem.bytes)
```

`Zigolean/ParserProof/Compiled/Production.lean:335` (integration):

```lean
theorem emitted_producer_consumer {h : Heap} {p : PtrDesc} {cap : Nat}
    {doc : List Nat} {n : Nat}
    (q d im sp : Nat → BitVec 64)
    (hbase : EntriesBase h p cap n)
    (hmask : MaskWords (docU8 doc n) q d im sp)
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    ∃ h' : Heap,
      flatProducer p h n (stage1Positions (docU8 doc n)) = .ok h' ∧
      Ptr.read? p h' k = .ok ((entryArray doc n).getD k n) ∧
      flatEpLoad p h' n k = some ((entryArray doc n).getD k n) ∧
      CheckedPtrRead p h' k
```

### 1.2 Axioms (`#print axioms`, `Axioms.lean`)

```text
'Zigolean.Writer.pushRec_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zigolean.Writer.pushRec_correct_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zigolean.Writer.pushRec_total_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zigolean.ParserProof.Compiled.writeEntries_spec' depends on axioms: [propext, Quot.sound]
'Zigolean.ParserProof.Compiled.writeSentinels_spec' depends on axioms: [propext, Quot.sound]
'Zigolean.ParserProof.Compiled.emitted_producer_consumer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every list is inside the repository allowance (`propext`, `Classical.choice`,
`Quot.sound`); no `sorryAx` or repository-local axiom appears. The public call
sites `Zigolean/Writer/MemSafe.lean:205` and `Zigolean/Writer/Callers/Contract.lean:64`
still pass through `pushRec_total_correct`; they were not edited.

## 2. Baseline build (remote)

Worker `hoare-spike-parallel-variants-01a23129`, zone `asia-south1-a`, 16 vCPU
and 62 GiB RAM. The tree was synced without `.lake` and built in
`/tmp/zigolean-h0`:

```text
nix develop -c lake build
```

Observed result:

```text
Build completed successfully (358 jobs).
real    1m19.962s
user    11m12.883s
sys     0m33.764s
```

- Lake job count: **358** (`Build completed successfully (358 jobs).`). The
  captured log has 22,877 lines, 355 distinct `Built …` module lines and 3,715
  `info:` lines; the completion summary's 358 is the job count.
- Toolchain: `leanprover/lean4:v4.35.0`; `Lean (version 4.35.0, Release)`;
  `Lake version 5.0.0-src (Lean version 4.35.0)`.
- Pins: LeanLLVM `dcfcb07491d200cde9179b59e044a0f49a3db722`, mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679` (resolved by `lake-manifest.json`).
- Built module hashes (`.lake/build/lib/lean/...`):

| Module | `.olean` sha256 |
|---|---|
| `Zigolean/Writer/PushRecProof.olean` | `66c183b32d14108228d8c5f3c7470cea0c8d38c203002801035fce43703383a4` |
| `Zigolean/ParserProof/Compiled/Entries.olean` | `4b9ec33205900478e622bf5ce589096ea29a09b66709d34ed15cf4e944d4572c` |
| `Zigolean/ParserProof/Compiled/Production.olean` | `b64170038aba9c3a0effbeddc1d86f330b719973e54d05845e0497bdda01b503` |
| `Zigolean/Theory/Source/PackNonzero.olean` | `84570f32d4908e4705b654cb15f0fefd9e5f4755a96c34d57585fa69fecb3a4f` |

The axiom report and the manifest were then elaborated against that build; the
manifest run over the same tree produced byte-identical output (1,019,391
bytes) in two independent runs.

## 3. Proof-body counts

### 3.1 Reporting ledgers

Downstream variant reporting keeps two separate ledgers, and H0 freezes both
inputs for them:

- **Client ledger** — a target's proof-body size and the obligations that
  client itself discharges (the counts in this section, and the body/harness
  costs of the client's own proof). General framework laws that immediately
  serve the JSON clients are shared infrastructure and are **not** charged to a
  client's proof-size delta; laws a client does not use are not counted for it.
- **Total ledger** — the total unique dependency size including the general
  framework, specifications and adapters, each counted once (§5). This is a
  maintenance/trust metric, reported separately and not folded into client
  size.

A one-client break-even is not used as a veto. A general law measured on one
client still belongs to shared infrastructure and appears in the total ledger;
it is reported as framework cost, not as that client's proof change.

Rule (assessment, reproduced exactly by `count_lean_bodies.py`): nonblank,
noncomment lines following the declaration's `:= by`, including a tactic on the
same line; the statement, doc comment and tests are excluded. Tokens are
lexical tokens after comment and blank-line removal (whitespace insignificant).

| Declaration | Location | Body lines | Body tokens | Assessment claim |
|---|---|---:|---:|---:|
| `pushRec_correct` | `PushRecProof.lean:1082` | 190 | 2195 | 190 |
| `pushRec_total_correct` | `PushRecProof.lean:1303` | 4 | 49 | 4 |
| `writeEntries_spec` | `Entries.lean:1054` | 85 | 709 | 85 |
| `writeSentinels_spec` | `Entries.lean:1145` | 85 | 850 | 85 |
| `emitted_producer_consumer` | `Production.lean:335` | 3 | 39 | 3 |
| `bodyRun_nonzero` | `PackNonzero.lean:184` | 173 | 2572 | 173 |
| `bodyRun_zero` | `PackNonzero.lean:372` | 86 | 1237 | 86 |
| `packNonzero_correct` | `PackNonzero.lean:478` | 203 | 2623 | 203 |

All line counts match the assessment. The optional PackNonzero control is
173 + 86 + 203 = 462 body lines (6432 tokens) and remains outside the JSON
subtotal, as the assessment states.

## 4. Same-named duplicate analysis

Scope: `Zigolean/Writer/PushRecProof.lean` and
`Zigolean/ParserProof/Compiled/Entries.lean`. A pair is counted when two
tactic-mode theorem bodies share a name and are equal after removing comments,
blank lines and per-line leading/trailing whitespace.

| Measure | Observed | Assessment claim |
|---|---:|---:|
| Same-named matching tactic bodies | **32** | 32 |
| Body lines in one copy | **315** | 315 |
| Body tokens in one copy | 2840 | — |
| Pairs whose normalized headers also match | **29** | 29 |
| Body lines in one copy of those pairs | **300** | 300 |
| Body tokens in one copy of those pairs | 2700 | — |

The 32 names are
`byte?_of_lookup`, `byte?_setByte_of_ne`, `byte?_setByte_of_off_ne`,
`byte?_setByte_self`, `bytesNat_congr`, `bytes_of_byte?_some`,
`initialized_of_lookup`, `initialized_setByte_of_ne`,
`initialized_setByte_of_off_ne`, `initialized_setByte_self`,
`lookup_setByte_extent`, `lookup_setByte_of_ne`, `lookup_setByte_self`,
`read?_of_fault_none`, `readFault?_eq_none_iff`, `storeBytes_byte?_frame`,
`storeBytes_initialized_frame`, `storeBytes_lookup_frame`,
`storeBytes_lookup_none`, `storeBytes_lookup_some`,
`storeLoop_byte?_frame_aux`, `storeLoop_byte?_write_aux`,
`storeLoop_extent_aux`, `storeLoop_initialized_frame_aux`,
`storeLoop_initialized_write_aux`, `storeLoop_lookup_frame_aux`,
`storeLoop_lookup_none_aux`, `storeLoop_lookup_some_aux`, `uninit?_congr`,
`uninit?_eq_none_iff`, `writeFault?_none_extent`, `writeFault?_storeBytes`.

Methodology note, not a discrepancy: eight same-named declarations are
term-mode aliases (`storeLoop_byte?_frame`, `storeLoop_byte?_write`,
`storeLoop_extent`, `storeLoop_initialized_frame`,
`storeLoop_initialized_write`, `storeLoop_lookup_frame`,
`storeLoop_lookup_none`, `storeLoop_lookup_some`) whose bodies are `:=` terms,
not `:= by` tactic blocks. A mechanical comparator that treats every
theorem/lemma declaration as a body reports 40 pairs and 37 header matches, but
those eight contribute zero body lines, so the assessed totals (315 lines, 300
header-matched lines) are unchanged. The assessment's 32 counts tactic-mode
bodies, which is what the extraction opportunity concerns.

## 5. Deduplicated dependency manifest

`Deps.lean` walks each target's transitive constant dependencies, follows only
declarations owned by this library (module `Zigolean` or `Zigolean.*`), scans
both types and values, and deduplicates by constant name. Foundations (Lean,
LeanLLVM, mathlib) are the fixed boundary and are not entered. Private
declarations are included (298 of the 2094 manifest entries are `_private`
names); `MaskWords` and every other assumption stay at their existing scope.

| Target | Module | Project-owned closure |
|---|---|---:|
| `pushRec_correct` | `Zigolean.Writer.PushRecProof` | 682 |
| `pushRec_correct_core` | `Zigolean.Writer.PushRecProof` | 1089 |
| `pushRec_total_correct` | `Zigolean.Writer.PushRecProof` | 1829 |
| `writeEntries_spec` | `Zigolean.ParserProof.Compiled.Entries` | 189 |
| `writeSentinels_spec` | `Zigolean.ParserProof.Compiled.Entries` | 185 |
| `emitted_producer_consumer` | `Zigolean.ParserProof.Compiled.Production` | 334 |

Sum of the six closures: **4308**. Union, each declaration counted once:
**2094**, across 31 modules. Shared declarations reached by at least two
targets: **1227**. Deduplication therefore avoids 2214 repeated entries.

Pairwise overlaps (row target vs. column target):

| | pushRec_correct | core | total | writeEntries | writeSentinels | emitted |
|---|---:|---:|---:|---:|---:|---:|
| `pushRec_correct` | 682 | 682 | 682 | 67 | 67 | 69 |
| `pushRec_correct_core` | 682 | 1089 | 1089 | 67 | 67 | 69 |
| `pushRec_total_correct` | 682 | 1089 | 1829 | 67 | 67 | 69 |
| `writeEntries_spec` | 67 | 67 | 67 | 189 | 169 | 189 |
| `writeSentinels_spec` | 67 | 67 | 67 | 169 | 185 | 185 |
| `emitted_producer_consumer` | 69 | 69 | 69 | 189 | 185 | 334 |

Manifest composition by kind: 822 `def`, 779 `theorem`, 355 `ctor`, 79
`inductive`, 59 `recursor` (total 2094).

Per-module counts in the union:

| Module | Declarations |
|---|---:|
| `Zigolean.JsonSurface.Syntax.Ast` | 271 |
| `Zigolean.JsonSurface.DenoteExt.Core` | 240 |
| `Zigolean.JsonSurface.DenoteExt.Resolve` | 213 |
| `Zigolean.ParserProof.Compiled.Entries` | 192 |
| `Zigolean.JsonSurface.DenoteExt.Simulation` | 151 |
| `Zigolean.Writer.PushRecProof` | 146 |
| `Zigolean.JsonSurface.DenoteExt.IR` | 143 |
| `Zigolean.Core.Ty` | 83 |
| `Zigolean.JsonSurface.DenoteExt.Machine` | 106 |
| `Zigolean.JsonSurface.Denote.Resolve` | 82 |
| `Zigolean.Core.Value` | 58 |
| `Zigolean.Core.Alloc` | 55 |
| `Zigolean.Core.Expr` | 50 |
| `Zigolean.ParserProof.Compiled.Production` | 42 |
| `Zigolean.Core.Local` | 38 |
| `Zigolean.Writer.PushRecDefs` | 33 |
| `Zigolean.ParserProof.Stage1.Defs` | 29 |
| `Zigolean.Semantics.Model.Access` | 29 |
| `Zigolean.Elab.Basic` | 22 |
| `Zigolean.Elab.Error` | 22 |
| `Zigolean.Semantics.Model.Heap` | 18 |
| `Zigolean.Surface.Ast` | 15 |
| `Zigolean.JsonSurface.Denote.Error` | 15 |
| `Zigolean.Writer.PushRecSource` | 10 |
| `Zigolean.Semantics.Model.Slice` | 4 |
| `Zigolean.Surface.Span` | 8 |
| `Zigolean.Semantics.Exec.Value` | 7 |
| `Zigolean.Core.Span` | 8 |
| `Zigolean.JsonSurface.Writer.Contract` | 2 |
| `Zigolean.ReleaseFast.Staging.Run` | 1 |
| `Zigolean.Semantics.Exec.MemSafe` | 1 |

The machine-readable manifest list is `deps.json` (1,019,391 bytes): one entry
per union declaration with its name, module and kind. `body-counts.json`
(245,559 bytes) holds the per-file declaration tables and duplicate pairs.

## 6. Measured variant comparators

The H1 and H2 lanes completed their variants after the baseline was frozen.
H0 adopted neither and did not edit their files. The values below are the
lanes' measured results, recorded here as comparators for later variants; H0
did not re-measure them.

### 6.1 Ordinary reuse (H1, extraction)

The H1 lane completed the ordinary-reuse control: extraction and relocation of
the duplicated helper bodies. The body-line/token ledger below is
**H1-reported**, supplied to H0 through the conductor; H0 did not reproduce
that ledger. The H1 lane's counting rule and ledger artifact were not supplied.
For comparison, H0's documented `:= by` rule (§3) on the H1 tree gives
`StoreFacts.lean` 389 body lines / 3542 tokens, and the 44 moved helper names
690 / 6260 in the baseline versus 370 / 3390 in H1 (86 declarations versus 44);
an equation-aware variant gives 760 / 6594 for the baseline moved helpers and
428 / 3732 for H1's `StoreFacts.lean`. Those are not the H1 ledger's 1977→1017
and 461 / 3549, so the H1 ledger uses a different, unrecorded rule and is not
interchangeable with §3 until that rule is attached. The 648 total lines and
the 3256→2644 source-line figures do reproduce under a trailing-newline
`split("\n")` convention; `wc -l` gives 647 / 3254 / 2641.

| Measure | Baseline (H0) | H1 ordinary reuse | Change |
|---|---:|---:|---:|
| Target headers | 5 pinned | 5 identical | 0 |
| Target body lines | frozen | unchanged | 0 |
| `pushRec_correct` body tokens | 2195 | 2196 | +1 |
| Helpers moved | — | 44 names (42 duplicated); 86 declarations → 44 | — |
| New lemmas | — | 2 | +2 |
| Client helper body lines | 1977 | 1017 | −960 (−48.6%) |
| Helper body lines (net, including the new module) | 1977 | 1478 | −499 (−25.2%) |
| Helper body tokens (net) | 15357 | 11511 | −3846 (−25.0%) |
| Source lines (baseline: two files; H1: two files + `StoreFacts`) | 3256 | 2644 | −612 (−18.8%) |
| `Zigolean/Writer/StoreFacts.lean` (general infrastructure) | — | 46 declarations, 648 lines, 461 body lines, 3549 tokens | — |

The five target headers and body line counts stayed identical. One call in
`pushRec_correct` was adapted to the index-generalized
`writeFault?_storeBytes` (`h cnt recK 0 pw` becomes `h cnt recK 0 0 pw`), so the
body token count rises by one (2195→2196); no generated behaviour changes. The
extraction is behaviour-preserving at the pinned statements. Under the two
ledgers, H1 is an ordinary-reuse extraction with two distinct effects. The
client ledger records the 1977→1017 helper-body-line drop (−960, −48.6%) in the
target modules, while target body line counts are unchanged (apart from the
one-call index adaptation, +1 token). The total
ledger records the new module: `StoreFacts.lean` holds 46 declarations, all
generic heap/byte/pointer laws (`lookup`/`byte?`/`initialized` on `setByte`,
`storeLoop`/`storeBytes`, `readFault`/`read?`, `Ptr` read/store facts,
`heapFrame_trans`, `storeBytes_frame`, `read_after_disjoint_store`) and no
u32/u64/entry/tape-specific declaration. Its 461 body lines and 3549 tokens are
general infrastructure, not a JSON client cost; net helper body lines become
1478. Adoption of the extraction remains a separate decision; the variants
compare against these numbers without importing H1's moved proofs.

Risks recorded for any later adoption: H1's helper move includes a
namespace/visibility change, and it generalizes the index parameter of
`writeFault?_storeBytes`. The new module is mislocated under `Zigolean/Writer`;
adoption should relocate and canonicalize it as a generic semantics/`Heap`
library, including its module name and imports. Later variants must re-check
implicit namespace dependencies, visibility and every call site before relying
on the moved lemmas.

### 6.2 Triples only (H2, negative comparator)

The H2 lane gave the two writer stores and their sequence local triple
contracts while retaining the same spatial facts. It is a **negative**
comparator: the writer proof shrinks, but the new framework costs more than
the saving.

| Measure | Baseline (H0) | H2 triples only | Change |
|---|---:|---:|---:|
| `pushRec_correct` body lines | 190 | 175 | −15 |
| `pushRec_correct` body tokens | 2195 | 1929 | −266 |
| `Triple.lean` total lines | — | 138 | +138 |
| `Triple.lean` body lines | — | 47 | +47 |
| `Triple.lean` body tokens | — | 529 | +529 |
| Whole-file `PushRecProof.lean` lines (total source) | 1366 | 1353 | −13 |
| Total source lines, `PushRecProof.lean` + `Triple.lean` | 1366 | 1491 | +125 |
| Body tokens, writer client + `Triple.lean` | 2195 | 2458 | +263 |

H2 still discharged the store footprint, count-cell disjointness and
extended-prefix preservation by hand, so the triple layer did not absorb the
spatial obligations the addendum targets. Under the two ledgers, the client
proof changes by −15 body lines / −266 body tokens, while the total source cost
including `Triple.lean` rises by +125 lines (whole-file delta −13 plus
`Triple.lean`'s 138 total lines) and +263 body tokens. The +125 line figure is
therefore a whole-file source metric, not the sum of the client body-line delta
(−15) and `Triple.lean`'s 138, which would be +123. The total is a
maintenance/trust metric, not part of the client delta. H1 extraction remains
the stronger ordinary comparator; H2 is recorded as a measured zero/negative
result and is not adopted.

## 7. Expected new spec/framework cost from the addendum

Nothing in this section is implemented; the expected new
specification/definition cost is recorded here as a forward-looking ledger, not
in `deps.json`, which contains only existing baseline declarations. The
baseline cost is zero measured lines.

The addendum proposes two reusable ordinary-reuse lemmas and one spatial
prefix rule. Their candidate interfaces:

```lean
theorem storeBytes_frame (h : Heap) (p : PtrDesc) (i v : Nat) :
    HeapFrame h (storeBytes h p i v) (InElem p i)

theorem read_after_disjoint_store
    (h : Heap) (dst src : PtrDesc) (i j v : Nat)
    (apart : ElemDisjoint dst i src j) :
    Ptr.read? src (storeBytes h dst i v) j = Ptr.read? src h j
```

and the extended-prefix rule that must package `TapePrefix`'s owned range so
the count-cell store frames the whole extended prefix in one application.

Reuse anchors at `a66f156` (unchanged and available to that work):

| Existing fact | Anchor |
|---|---|
| `storeBytes_byte?_frame` | `Zigolean/Writer/PushRecProof.lean:356` |
| `storeBytes_initialized_frame` | `Zigolean/Writer/PushRecProof.lean:362` |
| `heapFrame_trans` | `Zigolean/ParserProof/Compiled/Entries.lean:962` |
| `read?_eq_of_heapFrame` | `Zigolean/ParserProof/Compiled/Entries.lean:975` |
| `storeBytes_lookup_some` / `_none` | `Zigolean/ParserProof/Compiled/Entries.lean:732`, `:738` |
| `storeBytes_lookup_frame` | `Zigolean/ParserProof/Compiled/Entries.lean:744` |
| `InElem`, `ElemDisjoint` | `Zigolean/Writer/PushRecDefs.lean:13`, `:18` |
| `HeapFrame` | `Zigolean/Writer/PushRecDefs.lean:29` |
| `TapePrefix` | `Zigolean/Writer/PushRecDefs.lean:35` |
| `Alloc`, `Heap` | `Zigolean/Semantics/Model/Heap.lean:15`, `:34` |

Cost categories, mapped to the two ledgers: (a) `storeBytes_frame`,
`read_after_disjoint_store` and their proofs are general framework laws, so
they enter the **total ledger** and are not charged to a single client's
proof-size delta; (b) the one-off `TapePrefix` footprint/prefix rule and any
machine adapter are specification/framework cost in the total ledger, counted
once; (c) the held-out `writeSentinels_spec` application and each client's own
obligations enter that client's ledger, counting only the laws the client
actually uses. A one-client break-even does not veto a general law. The
variants must not import the old target proof, a theorem downstream of it, or a
duplicate implementation of it.

## 8. Reproducing the measurements

The harness lives in `docs/planning/hoare-spike-baseline/`:

| File | sha256 | Purpose |
|---|---|---|
| `measure.sh` | `a3b5306ea313e7533c9e74636bbfb9131dbda65f86af22dbc7a4dc937eac0243` | orchestration; writes all outputs |
| `count_lean_bodies.py` | `3c2e38dffb747d25fdc2078aadc451efc7bcaae455d5ef4d0c8882ee6f235bfe` | body lines/tokens and duplicates |
| `Deps.lean` | `1889e9d2d54b4372f42302ae50b63914b18736491b7a951d41672b197c9923e5` | dependency manifest JSON |
| `Axioms.lean` | `4bae58d27526d9392344dd7228c2f983ec2fbc466c6e7e2c443f39db7bc1dd75` | `#check` and `#print axioms` |

From the repository root, inside the pinned dev shell:

```bash
# everything, with a built .lake:
bash docs/planning/hoare-spike-baseline/measure.sh

# offline counts only:
SKIP_LEAN=1 bash docs/planning/hoare-spike-baseline/measure.sh

# the two Lean measurements individually:
nix develop -c lake env lean docs/planning/hoare-spike-baseline/Axioms.lean
nix develop -c lake env lean docs/planning/hoare-spike-baseline/Deps.lean > deps.json
```

`measure.sh` accepts `PYTHON=…` and `LAKE_CMD=…` (for a Nix shell on a host
without python3/lake on the base PATH, e.g.
`PYTHON=/nix/store/…-python3/bin/python3 LAKE_CMD='nix develop -c lake'`).
Outputs default to `docs/planning/hoare-spike-baseline/out/`:
`head.txt`, `status.txt`, `environment.txt`, `source-sha256.txt`,
`body-counts.json`, `axioms.txt`, `deps.json`, `lean-version.txt`.

Remote baseline procedure used here: the lane wrapper copied the worktree
without `.lake`/`.git` to `/tmp/zigolean-h0` on the worker, ran
`nix develop -c lake build`, then ran `measure.sh` with the same dev shell. The
remote harness run produced all eight outputs, including the 1,019,391-byte
manifest.

## 9. Discrepancies and risks

- No claimed baseline count failed to reproduce: all eight body-line counts,
  both duplicate totals (32/315 and 29/300), and the axioms match.
- The 40-pair/37-header mechanical variants in §4 are a definitional artifact
  of counting term-mode aliases as bodies; they add zero body lines. The
  assessment's tactic-body count is the one reproduced.
- The dependency manifest is defined by this report's rule (project-owned
  modules, types and values, one entry per name). Changing the boundary (for
  example, counting only proof-value dependencies, or including foundations)
  would change the numbers; the raw declaration list is preserved so any such
  recount is auditable.
- The build timing and job count are one clean remote run on a shared worker
  (other lanes were active); they are baseline observations, not a stable
  benchmark. Wall time is secondary to the line/token and dependency counts.
- The assessment and addendum are not in the `a66f156` tree; this report pins
  them by absolute path and hash.
- This item intentionally produced no variant, no target edit and no commit.
