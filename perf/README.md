# T4 — shipping-build performance re-run

Status: **recorded run**, captured UTC 2026-12-04T11:10:20Z–11:12:59Z on the
worker `nixos` (host digest
`4259977f5439ce253f718aa9bf5af713d3f9e31045caf36532e9dae2c293bb1f`). The
values below come from this run's `perf/expected/summary.tsv` and
`perf/expected/metadata.txt`; none is estimated or carried over from a
different run.

## What this measures

A matched-lane timing comparison on one host: the pinned Zig walk
(`kernel/json/zig/walk_matched.zig` importing `walk.zig`) against the shipped C
`walk-flat`, both behind the same C stage-1 harness and both compiled at
`FLAT_VALIDATE=1`. The two arms interleave within each repetition in rotated
order, one process per document.

This is walk-only. The comparison is not a whole-producer, parity-lane or
end-to-end measurement; the Zig producer is not the shipping default,
`TAPE_ABI_ZIG=0` remains the default, and no deployment result is claimed.

## Shipping identity

Source identity, all verified from the pinned tree at capture time:

| field | value |
|---|---|
| repository | `https://github.com/scidonia/lean-llvm` |
| branch | `dag/json-perf` |
| commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` |
| pinned tree | `llvm-json-t4` |
| tree archive sha256 | `64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc` |
| `SHA256SUMS` sha256 | `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19` |
| `walk.zig` | `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845` |
| `walk_matched.zig` | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |
| `c_helpers.c` | `8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394` |
| `tape_flat.c` | `e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016` |
| `tape_abi.c` | `409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5` |
| `build.sh` | `1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba` |

Configuration identity:

| field | value |
|---|---|
| Zig | `/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig` |
| Zig version | `0.17.1` |
| target | `x86_64-linux-gnu` |
| CPU | `x86_64_v3+pclmul` |
| Fast walk flags | `build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json` |
| Safe walk flags | `build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseSafe -fPIC -fcompiler-rt -I kernel/json` |
| staging defines | `-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1` |
| C object flags | `-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json` |
| adapter flags | `-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1` |

Built identity, by sha256 from the run:

```
build.fast.archive_baseline_sha256 b5915a0238cf61b87a7913b3d8463556f3c37979a97d9ba5b37da1b95019da54
build.safe.archive_baseline_sha256 b5915a0238cf61b87a7913b3d8463556f3c37979a97d9ba5b37da1b95019da54
build.fast.archive_zig_sha256      eb32c62dee2b37df64ac045d16d96124b648a3c324ba87b9d6fb7e4e6deecf89
build.safe.archive_zig_sha256      d1ea0dd344977577d08164c713434ddd02c4309d65b39573ec90f2ffbd4a21e4
build.fast.object.walk_fast.o      7e10abcf7ed6a56ca6b397ed061f0a5dc3c03e9c09240dcb3ea8cbfa71a203e8
build.safe.object.walk_safe.o      6f219d01d77c526ad2607d6bd047131fa37e1539d6dadb740ad012547576ccc0
build.fast.object.c_helpers.o      d923d6d4015d4f78d0d711810ecd6ff8cf2265b8ad1847e69a5eee2b914e4931
build.safe.object.c_helpers.o      d923d6d4015d4f78d0d711810ecd6ff8cf2265b8ad1847e69a5eee2b914e4931
build.fast.object.tape_flat_zig.o  73ecb9be4a0f58b685235e7a977c211ba2b21f3b25f27cf95dcd23145104377b
build.safe.object.tape_flat_zig.o  73ecb9be4a0f58b685235e7a977c211ba2b21f3b25f27cf95dcd23145104377b
build.fast.object.tape_abi_zig.o   1928d8e7675feaa4b773e924c0cbcd6889e1deb3f76340cb9879b584ef3895b7
build.safe.object.tape_abi_zig.o   1928d8e7675feaa4b773e924c0cbcd6889e1deb3f76340cb9879b584ef3895b7
build.fast.object.zig_entry.o      8edc7206b05910c82bffaba422ee8f57d6e5ae1730314a0b4bf80aecf93eb974
build.safe.object.zig_entry.o      2ca7529154312b919e4b856f52e09d0a5d0b6258e8454a3ddb5226be852b5f11
```

## Capture protocol

- Host: `nixos`, digest
  `4259977f5439ce253f718aa9bf5af713d3f9e31045caf36532e9dae2c293bb1f`;
  `Linux 6.18.63 x86_64`, `INTEL(R) XEON(R) PLATINUM 8581C CPU @ 2.10GHz`,
  16 processors.
- Rounds and repetitions: 5 rounds by 21 repetitions, pinned to CPU 0; the
  pre-timing equality pass is the warm-up.
- Documents: the frozen corpus at the pin — ten valid documents from
  `perf/expected/manifest.tsv`
  (`890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2`) and
  eighteen refusal documents from `perf/expected/refusals.tsv`
  (`1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031`),
  timed in a separate section. No refusal row enters a valid-document ratio or
  aggregate.
- Equality gate: before any timing the driver ran the Zig arm once per
  document and required exact equality with `walk-flat` on status, reason,
  found, lit, offset, count and every record word; a mismatch aborts the
  capture.
- Behavior basis: the build's own differential driver over `tests/json/corpus`
  reported `rows=188`, `documents=188`, `divergences=0`. The separate
  `kernel/json/diff/differential.sh` harness is structurally inapplicable to
  an archive tree without `.git`; its exact recorded skip is `no-python3`
  (`SETUP: no python3 on PATH`, matching the line in the run's raw bundle).
  That skip is recorded, not a capture fault.

Both arms come from the same pinned source; the only difference is
`-O ReleaseFast` (shipping arm) versus `-O ReleaseSafe` (diagnostic alternate).

## Results

Ratios are `walk-zig` time over `walk-flat` time; a value above 1 means the
Zig walk is slower than C. The analysis parses the harness's six-decimal ratio
to integer parts per million and reports the median of the ten per-document
ratios as the mean of the fifth and sixth sorted values, floored.

### Fast — shipping arm (`ReleaseFast`)

| document | ratio | within 1.10 |
|---|---:|---|
| api-64k.json | 0.993758 | yes |
| config-16k.json | 1.029747 | yes |
| escaped-32k.json | 1.114931 | no |
| geo-64k.json | 0.677599 | yes |
| log-64k.json | 0.927072 | yes |
| unicode-32k.json | 0.905066 | yes |
| dense-1m.json | 1.047922 | yes |
| escaped-1m.json | 0.997740 | yes |
| nested-1m.json | 0.807236 | yes |
| numeric-1m.json | 0.772597 | yes |

Median 0.960415; worst row `escaped-32k.json` 1.114931; range 437332 ppm
(0.677599–1.114931); per-document relative MAD maxima 34111 ppm (Zig) and
38313 ppm (flat); refusals 18, identical.

### Safe — diagnostic alternate (`ReleaseSafe`)

| document | ratio | within 1.10 |
|---|---:|---|
| api-64k.json | 1.128005 | no |
| config-16k.json | 1.107417 | no |
| escaped-32k.json | 1.148362 | no |
| geo-64k.json | 0.654089 | yes |
| log-64k.json | 1.063770 | yes |
| unicode-32k.json | 1.002122 | yes |
| dense-1m.json | 1.097374 | yes |
| escaped-1m.json | 1.036620 | yes |
| nested-1m.json | 1.012707 | yes |
| numeric-1m.json | 0.773989 | yes |

Median 1.050195; worst row `escaped-32k.json` 1.148362; range 494273 ppm
(0.654089–1.148362); per-document relative MAD maxima 40629 ppm (Zig) and
37391 ppm (flat); refusals 18, identical.

Fast and Safe are never blended; the shipping claim is the Fast arm.

## Within-10% judgment

For both arms the median is within 10% of C: Fast 0.960415 and Safe 1.050195
are each at most 1.10. The stricter per-row claim does not hold for either
arm.

Fast has one per-row exception above 1.10: `escaped-32k.json` at 1.114931. Safe
has three: `escaped-32k.json` at 1.148362, `api-64k.json` at 1.128005 and
`config-16k.json` at 1.107417. The verdict is therefore "aggregate within 10%;
per-row exceptions" for both arms, and this report does not claim that every
row is within 10%.

The historical matched-median gate of 1.05 is context, not the T4 threshold:
Fast meets it at 0.960415; Safe misses it by 0.000195 (1.050195 against 1.05).
That Safe crossing is a recorded finding, not a value to round away, and no
re-run is made to change it.

## Historical context

| arm | prior median | prior worst row | T4 median | T4 worst row |
|---|---:|---|---:|---|
| Fast | 0.963632 | escaped-32k 1.104108 | 0.960415 | escaped-32k 1.114931 |
| Safe | 1.046668 | escaped-32k 1.137539 | 1.050195 | escaped-32k 1.148362 |

The prior medians are recorded in
`docs/planning/zigolean-json-performance-decision.md`; the prior worst row and the
per-row values — four Safe rows above 1.10 (`api` 1.113805, `config` 1.110970,
`escaped-32k` 1.137539, `dense` 1.115045) and one Fast row (`escaped-32k`
1.104108) — come from the prior matched capture recorded in the J7 run. The two
runs are different sessions, so a delta is context rather than a paired
change. The prior decision page's sentence that "every row meets it" is
inaccurate for the rows listed here; this report does not repeat it.

## Reproducibility and limits

Reproducible from the record: the source identity and its verification, the
configuration and flags, the document set and its hashes, and the summary as
the documented function of the recorded rows. `bash perf/verify.sh` re-derives
the summary from the checked-in timings and checks the identity against
`source-verification/pin.env` and `SHA256SUMS`; it needs no pinned tree, no Zig
and no network.

Not reproducible: the nanosecond values and ratios. They belong to the named
host digest and session. A re-run on another host is a new measurement, not a
reproduction, and nothing here promises that a fresh run reproduces any ratio.
The driver's timing resolution is about 1 kHz, and the five-round by
twenty-one-repetition median mitigates but does not remove short-document
noise. No hardware counter or profiler is used.

The built object and archive hashes can be re-derived only by rebuilding on
the same toolchain; `perf/verify.sh` checks their recorded presence and format,
not that the recorded timings were physically measured. The raw capture bundle
is the evidence for the measurement layer.

## Files

| path | content |
|---|---|
| `perf/run.sh` | the capture route: preflight, per-arm build and capture, filtering, analysis, metadata |
| `perf/analyze.awk` | the ratio/median/dispersion summary, a pure function of one filtered timings file and the two corpus tables |
| `perf/verify.sh` | repository-only re-derivation and identity check |
| `perf/expected/` | the checked-in filtered record and its source hashes |
| `perf/out/` | untracked capture workspace, ignored by git |

Command shape (run on the capture host, from the repository root):

```bash
PIN_ARCHIVE_SHA256=<64-hex> LEAN_LLVM_SRC=<pinned-tree> \
  bash perf/run.sh --preflight
PIN_ARCHIVE_SHA256=<64-hex> LEAN_LLVM_SRC=<pinned-tree> \
  bash perf/run.sh --both --out perf/out/t4-2026-12-04
bash perf/verify.sh
```
