# NP1 adapter parity evidence

## Run identity

- Base commit: `79f5cafc45bccdbf0b7ebc7adebd5d2eaeb20648`
- Evidence captured: 2026-12-15 UTC
- Remote worker: `north-star-perf-01a23129`, zone `europe-west4-a`
- Remote host / CPU: hostname `nixos`, `AMD EPYC 7B12`, 16 CPUs
- Platform: `Linux-6.18.64-x86_64-with-glibc2.44`
- CPU pin: `taskset -c 4`
- Python: `3.12.16 (main, Oct 25 2026, 18:24:37) [GCC 16.2.0]`
- orjson: `3.13.0`
- Zig: `0.17.1`
- Lean (repository gates): `4.35.0`

## Final source and artifact hashes

| Artifact | Value |
|---|---|
| `python/src/zigolean_json_ext.zig` sha256 (NP1 baseline; superseded for C6c by `north-star-performance-gate.md`) | `3cc9f43031ace542b695741e4dcefc478f92598bfaccaf9557f9c4708eae0843` |
| `python/src/zigolean_json_ext.zig` git blob | `cf2e73e990871882355aeb9ecb431e0e0cb1fb71` |
| `python/src/zigolean_json_ext.zig` lines | `4027` |
| `python/src/zigolean_dumps.zig` sha256 (NP1 baseline; superseded for C6c by `north-star-performance-gate.md`) | `113ba1698843616d5ba54f739a83f26ca2895cd036c8a448fcd90a2ed9fee4b4` |
| wheel `zigolean_json-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` sha256 | `95e7345eab3abcac11e0a84e28d1ce2a9557e07adaf809207d16f6805ded3944` |
| benchmark driver `python/checks/dumps_bench.py` sha256 | `35c8e50663cb0a04839bdb2e0f0de017736e249550379bf3e0f1d9b0d107832c` |
| corpus definition `python/checks/dumps_corpus.py` sha256 | `fe17b8894812fa45d9e8b76df4bffc4469e49bf630f2b93e2e5253121a4a51e2` |

The benchmark driver and corpus are deterministic and repository-local:
`dumps_corpus.benchmark_workloads()`, `adapter_benchmark_workloads()`, and
`option_benchmark_workloads()` define every workload named below; the output
sizes in the tables are the encoded byte counts observed by the driver.

## Final benchmark command

Run from `/tmp/zigolean-np1` on the remote worker after installing the final
wheel into `/tmp/np1-venv`:

```bash
taskset -c 4 /tmp/np1-venv/bin/python python/checks/dumps_bench.py \
  --reps 11 --alloc-reps 1 --rss-reps 1 --option-reps 9
```

The driver runs same-process paired samples of `zigolean_json.dumps` against
orjson 3.13.0 and reports median nanoseconds and the `zig/orjson` ratio.
Final-run raw log sha256:
`af12084b91d12191054324d612051b70bf6b68bd47532b444b6a2fca5df3665c`.

## Plain workloads (paired medians)

| Workload | zig out B | zig ns | orjson ns | zig/orjson |
|---|---:|---:|---:|---:|
| small | 89 | 182.3 | 219.2 | 0.8 |
| nested | 411 | 920.5 | 876.3 | 1.1 |
| wide | 74781 | 55496.6 | 70663.3 | 0.8 |
| large-array | 108891 | 95257.0 | 94650.2 | 1.0 |
| unicode-text | 39891 | 28210.0 | 25965.3 | 1.1 |
| records | 54096 | 53337.7 | 64579.9 | 0.8 |

## Adapter and default workloads (paired medians)

| Workload | zig out B | zig ns | orjson ns | zig/orjson | baseline zig/orjson |
|---|---:|---:|---:|---:|---:|
| datetime-aware | 34994 | 49367.5 | 129449.7 | 0.4 | 2.7 |
| date | 26001 | 20784.1 | 33081.0 | 0.6 | 1.6 |
| uuid | 39001 | 16866.6 | 45915.9 | 0.4 | 3.7 |
| enum | 9001 | 79183.0 | 296464.2 | 0.3 | 2.0 |
| dataclass | 17784 | 72213.5 | 73897.3 | 1.0 | 4.0 |
| default | 31891 | 256324.1 | 255731.9 | 1.0 | 1.7 |

Baseline values are from the pinned baseline run on the same worker
(`/tmp/np1-baseline.txt`, sha256
`e62494ddc38c8b462b13194fef7da9f5c14bf0feaa56ca7864520d6ea8ca55e5`,
same command with `--reps 9 --option-reps 7`).

## Option workloads (paired medians)

| Workload | Option | zig out B | zig ns | orjson ns | zig/orjson |
|---|---|---:|---:|---:|---:|
| small | indent | 123 | 235.0 | 269.1 | 0.9 |
| nested | indent | 4264 | 1725.2 | 1534.1 | 1.1 |
| wide | indent | 118782 | 119442.7 | 119080.5 | 1.0 |
| records | indent | 82597 | 79923.8 | 86956.4 | 0.9 |
| small | sort | 89 | 246.7 | 279.7 | 0.9 |
| wide | sort | 74781 | 81263.2 | 82892.3 | 1.0 |
| records | sort | 54096 | 80827.8 | 92331.3 | 0.9 |
| small | newline | 90 | 198.2 | 230.5 | 0.9 |
| records | newline | 54097 | 58030.3 | 68191.1 | 0.9 |
| int-keys | nonstr | 37781 | 40735.8 | 77403.2 | 0.5 |
| large-array | strict | 108891 | 97174.0 | 94189.1 | 1.0 |
| records | strict | 54096 | 58401.2 | 68733.6 | 0.8 |
| wide | indent+sort | 118782 | 141320.4 | 131076.6 | 1.1 |
| records | indent+sort | 82597 | 102692.2 | 113624.8 | 0.9 |
| records | indent+sort+newline | 82598 | 101202.8 | 113876.0 | 0.9 |
| int-keys | nonstr+sort+indent+newline | 45783 | 94580.7 | 177392.6 | 0.5 |

## Verification runs on the final tree

- `bash Zigolean/MemoryBridge/checks/anchors.sh`:
  `anchors: OK 31 slices path/range/symbol/file-sha/slice-sha verified`
- `bash tools/checks/z1-devshell.sh`: rc=0, `lake_build_status=0`
- `bash tests/checks/z7-compare.sh`: rc=0, all 10 checks passed
- Forced Lean anchor rebuild on the final tree: N3 source anchors 171/171,
  N3 adapter anchors 22/22, SourceClosure option anchors 12/12,
  SourceClosure wall rows 57/57, R8 remaining walls 20/20, build completed.
- Python gates on the final wheel: `test_wheel.py` (48 tests OK),
  `conformance.py`, `test_dumps.py` (24 tests OK), `d5_adapters_contract.py`,
  `dumps_differential.py` (PASS), `zp3_direct_sink_contract.py`,
  `dom_differential.py` (1094 checks agree), `input_types.py`,
  `utf8_differential.py` (PASS), `limits_coverage.py` (19 cases agree),
  `direct_sink.py` (1199 checks agree), and `checks/audit.sh` (PASS).
- Additional baseline-vs-final differential checks (remote): edge corpus 30
  outcomes identical, corpus/options/random differential 2247 outcomes
  identical, huge-timedelta `utcoffset()` errors identical, and split-dict
  insertion-order behavior matched baseline.

## Residual risks / known walls

- **Remaining measured walls:** `unicode-text` plain ~1.09x (pre-existing
  baseline wall), `nested` plain ~1.05x and `nested indent` ~1.12x (small
  absolute cost; closing-bracket indentation still uses the pinned
  `putNewlineIndent` in `zigolean_dumps.zig`), and `wide indent+sort` ~1.08x.
  All adapter/default workloads are at parity or faster (<=1.02x).
- **Pinned Lean model scope:** the pinned adapter source proofs/anchors model
  the buffer-level root helpers (`encodeScalar`, `encodeInt`, `encodeAdapter`,
  `encodeDocument`); per-item container dispatch uses the cursor-aware
  `writeItemCursor`/`encodeAdapterAt` path, which is exercised by the Python
  contract/differential gates and source anchors, not by the old proof slices.
- **No new in-repo edge tests:** pinned test files were left unchanged; the new
  edge behaviors (split-dict insertion order, Enum base/schema mutation,
  invalid/out-of-range `utcoffset`, huge timedelta overflow) were checked by
  remote baseline-vs-final differentials rather than added repository tests.
- **CPython 3.12 ABI specificity:** `PyTypeObject`, `PyDictKeysObject`,
  `PyDictValues`, `PyLongObject`, and UUID slot offsets are probed or
  version-checked at startup; the wheel remains `cp312` manylinux only.
- **Benchmark variance:** single-core pinned median runs have normal ~5-10%
  run-to-run variance; the higher-repetition `reps=11` / `option-reps=9` run
  above is the recorded final evidence.
