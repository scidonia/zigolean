# ReleaseFast release record

This is the release record for the ReleaseFast surface of the stock-Zig JSON
parser. The claim it states is kernel-checked in
`Zigolean/ReleaseFast/Release/Claim.lean` as `releaseClaim`; the record adds the
prose, the pinned source and build identity, the R7 measured build identity,
the R6 differential identity, and the rebuild instructions. It asserts nothing
the Lean module does not, and the module carries no hash fact this record does
not label as a recorded observation.

## Claim

Over the derived staged entry — an input satisfying `AdapterPre`, a
`StageRun a (.staged st)` into the pin's staged geometry, and the named
body-safety premise `StagedBodySafe st`, plus the adapter replay premise
`AdapterReplay a expose` for the early-refusal clause — the dispatched walk:

- accepts exactly when the pinned reference `parseBytes` accepts, and on an
  accepting reference parse the tape is the staged tape plus `packedTokens`, the
  count is the token count, the error is `ok/none/0`, the refusal is unchanged,
  and `Frame` holds (`PublicBoundary.accepts`, `PublicSuccess`);
- maps `.invalid` onto a reference `ParseError.invalid` and `.limit` onto the
  reference `.depthExceeded` (`PublicBoundary.invalid`, `PublicBoundary.limit`);
- never returns `.aborted` on the staged domain (`PublicBoundary.notAborted`,
  supported by `staged_abort_free`);
- on `TokenAligned` exposes exactly the reference rejection reason and offset
  through `pinErrorFull` for any `WalkConfig` (`publicExactRejection`);
- has a five-outcome early-refusal set (`staged`, `byteOrderMark`,
  `badUtf8 off`, `allocFail`, `adapterNoMemory`) in which BOM is the reference's
  `byteOrderMark` and bad UTF-8 is a reference invalid error with its `expose`
  image (`earlyRefusal`).

The same claim bundles the 50-row branch disposition table
(`coverageRows`, `coverage_ids`, `coverage_tally = ⟨29, 6, 1, 5, 9⟩`), the
assumption register (`TrustedCore`), and the pinned build inputs
(`PinnedBuild`), so the release claim is one statement.

The claim is conditional on `StagedBodySafe`, `AdapterPre` and the adapter
reference replay. It is not a compiled-object, Zig-lowering, adapter-memory or
benchmark-entry claim.

## Pinned source identity

These literals are exactly `scoredSourcePin` in
`Zigolean/ReleaseFast/Pin/Entry.lean`; the record-check script compares them
with that declaration.

| field | value |
| --- | --- |
| repository | `https://github.com/scidonia/lean-llvm` |
| branch | `dag/json-perf` |
| commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` |
| theorem reference | `dcfcb07491d200cde9179b59e044a0f49a3db722` |
| `walk.zig` | `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845` |
| `walk_matched.zig` | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |
| `tape_flat.c` | `e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016` |
| `tape_abi.c` | `409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5` |
| `c_helpers.c` | `8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394` |
| `build.sh` | `1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba` |
| tree archive | `64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc` |
| `SHA256SUMS` | `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19` |

Separately, the R6 and R7 records note that `source-verification/SHA256SUMS`
lists 13 verified `kernel/json` rows; that is the manifest's verified-row count,
not a `SourcePin` field. `SourcePin.sums` is the sha256 of the manifest file
itself.

## Build configuration

Zig `0.17.1`, target `x86_64-linux-gnu`, CPU `x86_64_v3+pclmul`.

The R1 recorded flags (`scoredWalkFlags`, `scoredCFlags`, `scoredAdapterFlags`
in `Pin/Entry.lean`) are:

```text
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json
-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json
-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1
```

The R7 measured configuration (from `Benchmark/RECORD.md`, "Configuration
identity") used a different Lean store path in the adapter include, so its
adapter flags are kept as a distinct literal and are never merged with the R1
flags:

```text
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseSafe -fPIC -fcompiler-rt -I kernel/json
-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1
-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json
-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1
```

## R7 measured build identity

By sha256 from the R7 run, copied from `Benchmark/RECORD.md`, "Built identity,
by sha256 from this run":

```text
build.fast.archive_baseline_sha256 7305e5664bb28410a226b52ecded7cf4f371592278d6e0906bb3e5e468a8c9fd
build.safe.archive_baseline_sha256 7305e5664bb28410a226b52ecded7cf4f371592278d6e0906bb3e5e468a8c9fd
build.fast.archive_zig_sha256      9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525
build.safe.archive_zig_sha256      dfa626bc1bb7789d4fa6f933a592e60c2d6f9708fe08c915f1c102e15bb2dc78
build.fast.object.walk_fast.o      f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0
build.fast.object.c_helpers.o      0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
build.fast.object.tape_flat_zig.o  f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
build.fast.object.tape_abi_zig.o   835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
build.fast.object.zig_entry.o      fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368
build.safe.object.walk_safe.o      db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f
build.safe.object.c_helpers.o      0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
build.safe.object.tape_flat_zig.o  f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
build.safe.object.tape_abi_zig.o   835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
build.safe.object.zig_entry.o      951cb0fa7fa508c2f497614a1f6435affcb4513c65cf4d89b96b34653eee831d
```

The R7 fast walk object `f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0`
and the R7 safe walk object
`db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f` are harness
build observations recorded by the R7 run. They are not a relation to the Lean
model, and the ELF object hash is not reproducible across build environments.

The same R7 run recorded these observations, which label the corpus and host
the object hashes belong to:

- host digest `08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302`
- corpus manifest `890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2` (10 valid documents)
- refusal table `1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031` (18 refusal documents)

## R6 differential identity

From `Differential/RECORD.md`, "Recorded run identity":

| artifact | sha256 |
| --- | --- |
| walk object (`walk_matched.o`) | `b7ca6eca9ce2ca73f00dfa268a2573d2d6975c52f3557b267b792cc7bee1b030` |
| native driver (`r6-driver`) | `96455864e3bd981cac94fb5d7212b0412c966f2fef362449bb54cdde8b31c293` |
| native observation stream | `720106de0a6908594cbc75083a2fb3e8282c90f8a806c92b595d3796ed3366a2` |
| model observation stream | `2ba8f8aaa8217c2ef1b64919b148bd2842c34a479bdf4a057863a77fe5dcd281` |
| staged-input dump | `9e508e40b269eb20a2d1691b54bb8a8a753bfaf9120a9b5dc40c3903a750da43` |
| comparison output | `9de30ad6513182280676eee528c5befdfe8d6290f5cb066ac7a14e98d30221fb` |

The tracked metadata is `expected/metadata.txt`, sha256 `d7dde3eb…`. The R6
record pins three divergences, all a raw noncharacter inside a string body: the
native `walkPol` policy scan aborts and the model accepts. They are
`raw-noncharacter-fffe` (native `aborted/sinkAbort/1`, public
`invalid/noncharacter/1`; model accepts one token), `raw-noncharacter-fdd0`
(same native pair at offset 1), and `raw-noncharacter-key` (native
`aborted/sinkAbort/2`, public `invalid/noncharacter/2`; model accepts five
tokens). They are named divergences, not claimed agreements.

## Rebuild instructions

The R6 differential is re-run and checked with:

```bash
bash Zigolean/ReleaseFast/Differential/run.sh
bash Zigolean/ReleaseFast/Differential/checks/verify.sh
```

The stock walk object is built with exactly the command recorded in
`Differential/RECORD.md`, "Pinned source and build":

```text
$ZIG build-obj $LEAN_LLVM_SRC/kernel/json/zig/walk_matched.zig \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt -I $LEAN_LLVM_SRC/kernel/json \
  -femit-bin=$R6_OUT/walk_matched.o
```

The R7 capture and check, with the pinned tree at its default path (or
`LEAN_LLVM_SRC` exported), the pinned Zig and C toolchain on `PATH`, and a quiet
host:

```bash
export PIN_ARCHIVE_SHA256=$(awk '$1=="source.archive.sha256"{print $2}' perf/expected/metadata.txt)
bash Zigolean/ReleaseFast/Benchmark/run.sh --preflight
bash Zigolean/ReleaseFast/Benchmark/run.sh --out perf/out/r7-2026-12-05
bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh
```

The wrapper refuses to overwrite an existing capture, so a new capture needs a
new `--out` name.

The Lean side is built and checked with:

```bash
nix develop --offline -c lake build Zigolean.ReleaseFast.Release.Checks
nix develop --offline -c lake build
```

This record's own consistency check is:

```bash
bash Zigolean/ReleaseFast/Release/checks/release-record.sh
```

The R6 and R7 checks re-derive their own recorded bytes from their tracked
inputs; they cannot recompute a compiled object's hash from prose, and this
record does not claim they do.

## What this is not

- No compiled-object correspondence: no theorem relates the model or the ABI
  argument record to a compiled C object's memory and registers.
- No Zig-lowering theorem: the stock-Zig transcription is pinned by sha256, not
  by a kernel term.
- No adapter-memory relation and no benchmark-entry result: the R7 numbers are
  harness walk-arm measurements, not a Zig-through-public-Lean-entry ratio.
- No equality between R1's recorded build hashes and R6/R7's measured artifacts. R1's recorded walk object `7e10abcf7ed6a56ca6b397ed061f0a5dc3c03e9c09240dcb3ea8cbfa71a203e8` is not identified with any R7 measured walk object or R6/R7 artifact; the measured hashes are harness build observations, not a model relation.
- R1's recorded archive `eb32c62dee2b37df64ac045d16d96124b648a3c324ba87b9d6fb7e4e6deecf89` is likewise not identified with any R6/R7 measured archive or artifact; `r1_r7_objects_differ` is the Lean statement of the walk-object non-identification.
- No claim for a different compiler, target, source revision, or caller
  parameter.
