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
