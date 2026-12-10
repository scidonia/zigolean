# python-fast prototype

A separate CPython backend modeled on orjson's deserialization path:

- vendored yyjson 0.12.0 (MIT) parses into a typed DOM;
- the builder constructs Python values directly, including direct list-slot
  writes;
- big integers use `YYJSON_READ_BIGNUM_AS_RAW` and `PyLong_FromString`;
- no Zigolean tape and no Lean changes.

The existing `python/` wheel remains the reference implementation. This backend
is outside the proof surface and is validated differentially.

## Build (prototype)

```bash
cd python-fast
PYTHON=python3.12 ./build.sh
```

The build needs CPython 3.12 headers and a C compiler.

## Status

- 414 generated differential documents and numeric edge cases agree with the
  standard library.
- Initial same-run benchmark versus orjson 3.13.0 is near parity on most
  workloads; escaped strings (`~2.3x` slower) and singleton-heavy documents
  (`~1.2-1.3x`) remain.
- Packaging, full 510-document/mutation conformance, key cache, presized dicts,
  and the final parity gate are not done.

## Updated first-gate result

After adding orjson's yyjson pool allocator and a direct compact-Unicode builder
(`PyUnicode_New` + one UTF-8 pass), escaped strings moved from ~2.3x slower to
~0.97x orjson. Current fast/orjson MB/s ratios: bools 1.20, nulls 1.28, small
ints 1.02, large ints 1.06, floats 1.05, plain strings 1.09, escaped strings
0.97, empty arrays 1.03, empty objects 1.11, wide object 0.88.

The pool allocator alone did not move escaped strings; the direct Unicode
builder did. The remaining work is packaging, the full 510/mutation conformance,
and singleton/object-builder tuning.

## Second-gate result

After handling null/true/false directly in the container loops, the remaining
singleton gap is gone:

| bools | nulls | small ints | large ints | floats | plain strings | escaped | empty arr | empty obj | wide obj |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.85x | 1.02x | 1.10x | 1.05x | 1.05x | 1.11x | 1.01x | 1.05x | 1.06x | 0.85x |

The fast backend now beats orjson on bools and wide objects, is at parity on
nulls/strings/escapes/containers, and is within ~10% on small ints and plain
strings. Full 510/mutation conformance and packaging remain.

## Median parity result (5 rounds, pinned CPU)

| bools | nulls | small ints | large ints | floats | plain strings | escaped | empty arr | empty obj | wide obj |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.054x | 1.047x | 0.985x | 0.936x | 0.885x | 1.002x | 1.061x | 0.984x | 0.992x | 1.209x |

The backend now dominates or matches orjson on booleans, nulls, plain/escaped
strings, empty containers, and wide objects. Small ints are near parity; large
ints and floats remain 6-11% behind. That is the remaining number-parser gap.

## Object-heavy and tiny-document results

Same bytes input, same process, pinned CPU, 5 paired rounds:

| workload | fast/orjson |
|---|---:|
| repeated-key objects | **1.074x** |
| small objects | **1.049x** |
| empty-object arrays | **1.002x** |
| empty-array arrays | **0.995x** |
| wide object | **1.274x** |
| tiny `[]` | **0.912x time** |
| tiny `{}` | **0.932x time** |
| tiny `""` | **0.994x time** |

The object path now uses a presized dict, a bounded short-key Unicode cache,
known-hash insertion, a bytes input fast path, and empty-document returns.
