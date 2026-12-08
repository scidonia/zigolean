# Zigolean JSON native-boundary memory evidence

**8 December 2026 · Runtime evidence, not a proof.** This note records runtime
evidence for the unverified boundary between pinned C staging (`tape_flat.c`)
and the stock Zig walk (`walk_matched.zig`) behind `leanllvm_json_tape_flat`:
sanitized and unsanitized differential evidence, not a proof, a theorem, or an
all-input safety claim. It changes no pinned source or release semantics and is
not cited from `RELEASE.md`.

## What was built

`Zigolean/ReleaseFast/Release/checks/native-memory-harness.c` drives
`leanllvm_json_tape_flat` at its public C boundary with a caller-owned tape:
`cap = n` words (at least one) and an eight-word canary over a fill pattern.
After each call it requires the canary to survive and the status to be one of
the six public statuses; on acceptance it additionally requires every word at or
past `count` to keep the fill pattern, and each record span to be non-empty,
inside the document and non-overlapping with its predecessor. Tail and span
checks are scoped to acceptance because a refusal claims no records. Two modes
read the corpus table:

- `--cases TABLE ROOT` emits one observation line per corpus row: `case`, name,
  `class=C`, `status=S`, count, and comma-separated 16-digit lowercase hex words
  in document order (empty unless the status is `ok`).
- `--mutate TABLE ROOT COUNT SEED` seeds a deterministic xorshift generator,
  picks a corpus row and applies one to four byte edits; every mutant call is
  canary- and status-checked, every accepted call also gets the tail and span
  checks, and one `mutations=… accepted=… refused=… canary=ok spans=ok` line is
  printed.

`native-memory-evidence.sh` verifies identity and the tracked source records
before any build, then builds six variants, runs the corpus and mutation lanes,
and writes `metadata.txt` and `summary.txt` under `OUT`; it never writes the
pinned tree and refuses an `OUT` inside the repository. C translation units
compile at
`-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64`
with `-I <pinned>/kernel/json`; sanitizer lanes add
`-fsanitize=address,undefined -fno-omit-frame-pointer -g`. Feature flags:

- C walk: `-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 -DFLAT_EMIT_POS8=0`
- Walk arms (`tape_flat_walk.c`, `tape_flat_walk_empty.c`): `-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1 -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1 -DFLAT_RUNTIME_NOESC=0`
- Zig walk: `-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1` with the three Zig walk symbols

| Variant | Staging | Walk | Instrumentation |
| --- | --- | --- | --- |
| `control-c` | `tape_flat.c` and both `tape_flat_walk.c` arms plus the empty arm | C walk | none |
| `control-zig` | `tape_flat.c` | `walk_matched.zig` at `-O ReleaseFast` | none |
| `asan-c` | as `control-c` | C walk | ASan + UBSan |
| `asan-zig` | `tape_flat.c` | `walk_matched.zig` at `-O ReleaseSafe` | ASan + UBSan on the C translation units |
| `padcut-asan` | work-directory copy of `tape_flat.c` with `TAPE_PAD_AFTER 0` | C walk | ASan + UBSan |
| `padcut-control` | the same cut copy | C walk | none |

Each lane compiles `s1_block.c`, `entry.c`, `escape.c`, `utf8.c`,
`tape_native.c` and the harness (the Zig lane adds `zig/c_helpers.c`). The Zig
walk object is `zig build-obj <pinned>/kernel/json/zig/walk_matched.zig -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -fPIC -fcompiler-rt -I <pinned>/kernel/json`
at `-O ReleaseFast` or `-O ReleaseSafe`, linked with the C objects; the padcut
pair rewrites only `TAPE_PAD_AFTER 128` in a copy, so the pinned file is read,
not edited.

## Identity

| Field | Value |
| --- | --- |
| Repository base commit | `a7700163acd5c2cd63f6ee8e6655869901eb8dee` |
| Pinned Lean-LLVM commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` (`dag/json-perf`) |
| Manifest | `source-verification/SHA256SUMS`, sha256 `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19`, 13 verified `kernel/json` rows |
| Corpus table | `Zigolean/ReleaseFast/Differential/cases.tsv`, sha256 `78c77caa8c21ca40adca6a854916c42f36832914f23254534220b02405cbbb4d`, 42 rows (16 accept, 20 reject, 2 limit, 4 stage) |
| Zig | 0.17.1, `/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig` |
| C compiler | `leanc` resolving to GCC 16.2.0, `/nix/store/ifybrwbk9v444cbc1nw2w40l7dfkxpjd-gcc-wrapper-16.2.0/bin/gcc`; glibc 2.44 |
| Host / OS | `json-memory-safety-dag-01a23129`, Google Cloud worker in `asia-south1-a`; Linux x86-64, `x86_64-linux-gnu`, CPU baseline `x86-64-v3` |

The preflight gate verifies the 13 `kernel/json` rows of
`source-verification/SHA256SUMS` with `sha256sum -c --strict`, and additionally
verifies every compiled unit against the union of the tracked `source.sha256`
records in `Zigolean/ReleaseFast/Differential/expected/metadata.txt` and
`expected-public/metadata.txt` (25 unique rows). It requires all 14 compiled
sources to appear in that union, so `entry.c`, `escape.c`, `utf8.c`,
`s1_block.c`, `tape_native.c`, `tape_flat_walk_empty.c`, `stage2.c` (included
by `tape_flat_walk.c`), `zig/walk.zig` (imported by `walk_matched.zig`) and
both headers are covered even though several of them are not `SHA256SUMS` rows.
It verifies the corpus table against its tracked `cases.tsv` row and names the
failing file on any mismatch (for example `pinned kernel source hash mismatch:
kernel/json/entry.c`). It hashes every corpus document, requires 42 data rows
and Zig 0.17.1, and links an ASan + UBSan probe of the sanitizer runtime.

## Reproduction

Run from the repository root. `LEAN_LLVM_SRC` names the pinned 89250da
checkout, `OUT` the per-invocation artifact directory outside the repository,
`ZIG` the 0.17.1 binary and `CC` the C compiler. The default lane's recorded
invocation used `LEAN_LLVM_SRC=/tmp/llvm-json OUT=/tmp/m4-final` with default
`ZIG` and `CC`; the earlier prototype runs used `/tmp/m4-tracked` and
`/tmp/m4-tracked-strict` with the same observation results. Each invocation
below writes its own `OUT` directory, so a later run keeps the earlier metadata.

```bash
export LEAN_LLVM_SRC=/tmp/llvm-json CC=leanc
export ZIG=/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig
script=Zigolean/ReleaseFast/Release/checks/native-memory-evidence.sh
base=/tmp/m4-native-evidence

run_lane() { # out mutants seed args...
  local out=$1 mutants=$2 seed=$3
  shift 3
  nix develop -c env LEAN_LLVM_SRC="$LEAN_LLVM_SRC" OUT="$out" \
    ZIG="$ZIG" CC="$CC" MUTANTS="$mutants" SEED="$seed" \
    bash "$script" "$@"
}

run_lane "$base/preflight" 4096 1315423911 --preflight-only  # identity and toolchain
run_lane "$base/default" 4096 1315423911                     # six variants, all gates
run_lane "$base/strict-ub" 4096 1315423911 --strict-ub       # also the recorded UB red
run_lane "$base/5000" 5000 1315423911                        # supplementary mutation size
```

The Zig lane needs the worker's dev shell, which realises the pinned 0.17.1
store path; the local dev shell cannot be realised offline, so these commands
are not runnable network-isolated. The script refuses by name on a tampered
compiled source, a tampered corpus table row or document, a wrong Zig version, a
missing sanitizer runtime, or an `OUT` inside the repository.

## Results

**Corpus.** All four observation lanes (`control-c`, `control-zig`, `asan-c`,
`asan-zig`) produced byte-identical 42-line streams with sha256
`7ea4cd8f69e17b4c5db9bc89ad65c61db729722d758e9e9d08fbef9203d83003`, covering
the whole observation file, one line per corpus row; classes conformed (accept
to `ok`, reject to `invalid`, stage to `invalid`, limit to `depthExceeded`) and
every lane exited 0.

**Sanitizers.** No ASan report appeared in any of the four corpus lanes or the
two mutation lanes. The only UBSan reports there were the known `ctz`
diagnostics: 10 per sanitized corpus lane (`asan-c`, `asan-zig`), 0 in the
unsanitized lanes, and 12 per sanitized mutation lane. The gate's known-UB
matcher is site-exact; a ctz diagnostic at any other line, or any other UBSan
diagnostic, fails the run. Any other sanitizer diagnostic, and any unexpected
ASan report, is a gate failure; the padcut lane's report below is intentional
and required.

**Mutation.** Seed 1315423911: 4096 mutants summarized identically by `asan-c`
and `asan-zig` as `accepted=64 refused=4032 canary=ok spans=ok`. A supplementary
run with `MUTANTS=5000 SEED=1315423911` (the checker takes both as environment
variables) summarized both lanes identically as
`accepted=81 refused=4919 canary=ok spans=ok`; the canary held on every call and
the tail and record-span invariants on every accepted call. `metadata.txt`
records the run's `mutation.count` and `mutation.seed`, so a non-default run is
self-describing.

**Padcut.** Removing the 128-byte staging pad makes the ASan + UBSan lane exit 1
with `ERROR: AddressSanitizer`, a READ of size 32 at `tape_flat.c:420` (the work
copy it is compiled from reports `tape_flat_padcut.c:420`, which the gate
requires); the same
cut without sanitizers exits 0, prints all 42 rows and leaves stderr empty,
while the sanitizer sees a real out-of-document read the plain build cannot. The
unsanitized cut is not behaviour-inert: its observation stream is
`2b1a81b3c5ad32905239e92fcb3670b1a6d8ffe4d77f2b295d52a41ad7c05dd2`, not the
padded `7ea4cd8f…3003`, and 14 of the 16 accept rows become `invalid` (`scalars`
and `utf8-plain` still accept; length alone does not decide it — `empty-object`
and `whitespace` are shorter and become `invalid`, so survival depends on the
deterministic slack contents), so the 128-byte zero pad is load-bearing for the
observed outcomes as well as for ASan visibility.

**Strict UB.** `--strict-ub` builds a UBSan-halt variant
(`-fsanitize=undefined -fno-sanitize-recover=all`); it exits 1 at a known `ctz`
site and records `strict-ub: expected red observed (exit=1, known_ctz_sites=1)`.

## Recorded finding: known ctz UB

The sanitized lanes report `passing zero to __builtin_ctz(), which is not a
valid argument` at `__builtin_ctzll` sites in the pinned stage-1 sources:
`entry.c:117,118,121,122,123` in `s1f_ke_b3` and `escape.c:78,79,80,81,82` in
`xl_batch`; the mutation lane also reaches `escape.c:76,77` with the same
diagnostic. Both functions write a fixed batch of positions from a mask by
calling `ctz` and clearing the low bit without stopping when the mask empties;
`__builtin_ctzll(0)` is undefined behaviour, and the code relies on x86
`tzcnt(0) = 64`. `xl_batch` claims `min(popcount, 8)` slots; `s1f_ke_b3` claims
`min(popcount, 7)` in its seven-slot batch and the remainder in its tail loop.
Positions written past the claim come from an exhausted mask and are discarded.

What was observed: the UBSan diagnostic, in instrumented builds only, on the
corpus and mutation lanes. Not observed: any ASan report on this path, any wrong
parse, any canary or span violation, or any C/Zig lane difference. The harness
gives no evidence that this currently produces a wrong result, and no proof that
it cannot; it is a compiler-contract risk in the shipped `-O3` build, where a
compiler may assume the zero case never occurs. It is recorded, not fixed:
changing the masking would change pinned release semantics.

## Residual gaps

- **The R6 differential front end is not rebuilt.**
  `Zigolean/ReleaseFast/Differential/Driver.c` and its `native.obs`/`stage.dump`
  lane are not reproduced. `Zigolean/ReleaseFast/Differential/expected/*`
  (`observations.sha256`, `comparisons.tsv`, `metadata.txt`) is read-only
  context for this note, not a regenerated observation set. The harness calls
  the public entry directly and compares sanitized with unsanitized builds; it
  does not re-run the layered C/Zig/Lean differential.
- **ASan covers the C translation units only.** Zig 0.17.1 has no
  address-sanitizer flag, so the Zig walk runs under `-O ReleaseSafe` runtime
  checks, not shadow memory; Zig-side safety rests on differential agreement
  with the ASan-checked C lane and ReleaseSafe's own checks.
- **ASan sees only allocator redzones.** The pad-cut read is visible in C only
  when the access crosses a redzone; a sub-redzone overread would leave every
  lane green. An isolated control that shortened the staging allocation by one
  byte stayed green, because at least 32 bytes of unaccounted slack follow the
  used region; a planted read one word past the allocation is reported. Absence
  of reports bounds the observed accesses, not all accesses.
- **The pin anchors are tracked records.** The compiled set is verified against
  the source hashes in `expected/metadata.txt` and `expected-public/metadata.txt`,
  and the table against its tracked row. A coordinated change to a source and its
  tracked hash would pass preflight; such a change is a visible tracked edit, not
  a silent one, and is outside what a checker can distinguish from a pin update.
  The `source-verification/SHA256SUMS` 13-row manifest remains an additional
  independent pin.
- **No MemorySanitizer or ThreadSanitizer.** Uninitialized reads and concurrent
  use are not covered.
- **No libFuzzer.** GCC, the pinned compiler, ships no libFuzzer, and clang 21
  is not the pinned compiler; mutation is deterministic but not coverage-guided.
- **Only the `tape_flat` fast path is exercised**, with `cap = n` and
  `max_tokens = n`; the `tape_native` capacity fallback,
  `leanllvm_json_tape_flat_delivery`, `walk_parity.zig`, the ABI adapter
  (`tape_abi.c`), the Lean model comparison and timing are not exercised.
- **One host and CPU.** All evidence comes from a single x86-64-v3 machine, so
  no cross-microarchitecture claim is made.

## Limits of the claim

There is no all-input statement (42 documents and a deterministic mutant
sample), no compiled-Zig memory-safety proof, uninitialized-read coverage,
coverage-guided fuzzing, concurrency evidence, or coverage of the capacity
fallback, delivery entry, ABI adapter, parity walk, Lean model comparison, or
timing. The evidence is one host's runtime observation that, on these inputs and
builds, the C and Zig lanes agree byte for byte, ASan reports nothing, the
padcut control is caught, and the only sanitizer finding is the recorded
`known ctz UB`.
