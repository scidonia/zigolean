# Python fast path: Zig-only DAG

**Status:** active. Supersedes the removed C+yyjson prototype.

The fast Python path must use our parser and Zig. No C parser and no yyjson.

| ID | Work | State |
|---|---|---|
| ZP0 | Remove C+yyjson prototype; retain `python/` Zig extension as the base | done |
| ZP1 | Typed DOM in Zig over the existing parser output | done; non-default measurement hook; aggregate 1.147x slower than `loads` |
| ZP2 | Direct CPython builder in Zig: presized lists/dicts, known-hash inserts, key cache | done; wins escaped/wide, aggregate 1.80x slower than orjson |
| ZP3 | Parser sink that emits typed nodes directly, removing the token tape from Python | done; `_loads_dom_direct` non-default, 0.949x vs loads, 1.83x orjson |
| ZP4 | Differential corpus and like-for-like performance medians | done; integrated one-pass + literal-run + tiny-doc + scalar fast paths. Equal-weight geomean **0.9376/0.9343**; time-weighted aggregate **0.9435/0.9375**; large ints **0.915-0.967** |
| ZP5 | Wheel packaging and cutover | pending: hook is non-default; decide public `loads` cutover, CPython 3.12 pin, and multi-failure message policy |

## Constraints

- `python/` remains a Zig extension; no C extension, no yyjson.
- The Lean/tape path remains the proof path.
- The Python DOM/builder is performance code validated differentially; it is not a
  Lean proof target.
- No merge of a performance variant until it beats or matches the Zig baseline
  without semantic regressions.

## One-pass result

`_loads_fused` is the single-pass Zig parser plus in-walk construction. It is
**not** the default and is not used by `loads`.

- Time-weighted aggregate: fused/orjson **0.943-0.976** over four post-fix runs.
- Equal-weight geomean: **~1.18**.
- Fused/direct aggregate: **~0.505**.
- Fused/loads aggregate: **~0.72**.
- Wide objects, large ints, and some container rows win; escaped strings,
  floats, booleans, nulls and tiny documents still lose.
- Deferred multi-failure input can surface the last conversion message rather
  than the first one `loads` reports; type and acceptance/refusal agree.

Aggregation must always be named: time-weighted aggregate and per-workload
geomean answer different questions and must not be quoted interchangeably.

## Integrated geomean result

The accepted literal-run, tiny-document, scalar escape/float/plain-string
patches were integrated with the single-pass fused path. The scalar compact
number path was removed because it regressed large ints; `parseNumber` is the
HEAD path verbatim.

- Equal-weight geomean: **0.9376 / 0.9343** (two runs, 34 rows).
- Time-weighted aggregate: **0.9435 / 0.9375**.
- Base control: geomean **1.2410 / 1.2344**, aggregate 0.9469/0.9398.
- Large ints: 1.175-1.203 -> **0.915-0.967**.
- Residual rows above parity: nested 1.203, corpus/utf8-plain 1.095,
  empty objects 1.090, floats 1.058, corpus/nested 1.057, escaped 1.054,
  small ints 1.037, corpus/utf8-anyhi-mixed 1.035.
- All correctness/differential/leak/audit gates green; `loads` and
  `_loads_dom_direct` unchanged.
- Evidence worker: CPython 3.12.16, orjson 3.11.7; absolute ratios are not
  interchangeable with the earlier orjson 3.13.0 runs.
- `_loads_fused` remains a hidden non-default hook. Cutover requires deciding
  the public error-text policy for multi-failure input and the CPython 3.12
  `retainCached` pin.

## UTF-8 single-pass

The fused success path no longer revalidates the whole document. Raw UTF-8 is
validated inside both string-construction paths; the document-wide recheck
remains only on refusal, preserving bad_UTF-8-before-structural precedence.

- `utf8-plain`: 1.181x -> **1.169x** orjson; candidate/base **0.979x**.
- Target 1.00x for this row: **missed and recorded**.
- Corpus candidate/base geomean 0.976, aggregate 0.989; no regression.
- 17,123,545 UTF-8 differential checks; wheel/conformance/ZPS/leak/audit green.
- Remaining ~20 ns is fastcall + parser dispatch + Unicode construction, not
  the removed validation pass.

## Short-document builder

A bounded general builder handles any valid JSON document up to 64 bytes
without `Fused` init, the value stack, container frames, or per-event dispatch.
Unsupported/refused shapes unwind into the existing single pass.

- `utf8-plain`: **0.822-0.830** orjson.
- Tiny UTF-8 rows: 0.42-0.88.
- 45-row tiny-bench geomean: 0.68-0.69.
- All-34 geomean: **0.8666**; aggregate: **0.9367**.
- Full 17,123,545 UTF-8 differential, 184,766 tiny fuzz docs, wheel/conformance/ZPS/direct/DOM/leak/audit green.
- C7 (`utf8-plain <=1.0`) is now met by this slice; the earlier single-pass
  validation miss remains recorded as superseded for this row.

## Coverage bounds

The Python lane now matches the requested operational coverage:

- No 1 MiB input or token cap. The public entry points have no representational
  document-length bound: `loads` uses the 30-bit tape path up to `2**30 - 1`
  bytes and the fused parser beyond it, so memory is the only bound (allocation
  may still fail first). The tape producer itself remains 30-bit, and its
  measurement hooks refuse a larger document as `input_too_long`.
- Nesting: 1024 containers accepted; the 1025th is `depth_exceeded`.
- Raw invalid UTF-8 surrogates and lone escaped surrogates are rejected;
  valid paired escapes are accepted.
- `json-surface` pinned walk, manifest/spec/census and Lean model are untouched;
  the Python lane builds a documented fork with only the depth bound changed.
- Both `loads` and `_loads_fused` share the behavior; `loads` remains the
  default.

## Real-data result

Real-data benchmarks: NYC 311 (73 MB), GHArchive 50k events (153 MB),
USGS all-month GeoJSON (7.6 MB).

With the bounded short-key cache and presized/known-hash dicts:

| document | fused/orjson | candidate/base |
|---|---:|---:|
| NYC 311 | 0.771-0.787 | 0.751-0.780 |
| GHArchive | 0.803-0.809 | 0.798-0.806 |
| USGS GeoJSON | 0.736-0.747 | 0.739-0.797 |

- Cache gate: 256 KiB documents and larger; below the gate the plain key path
  is compiled, so small/unique-key documents stay at parity.
- Runtime limit with real policy: key cache is per-parse, 512 slots/384 entries,
  adaptive disable after 256 consecutive misses; no cache reference survives.
- All gates on the final wheel: 41 tests, conformance 510, UTF-8 17.1M,
  direct 1199, DOM 1094, limits 19, fuzz 240k, leak 0, audit PASS.
- `_loads_fused` remains non-default; public `loads` is still the old tape path
  (~1.9-2.1x orjson on these documents).
