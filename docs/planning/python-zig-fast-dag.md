# Python fast path: Zig-only DAG

**Status:** active. Supersedes the removed C+yyjson prototype.

The fast Python path must use our parser and Zig. No C parser and no yyjson.

| ID | Work | State |
|---|---|---|
| ZP0 | Remove C+yyjson prototype; retain `python/` Zig extension as the base | done |
| ZP1 | Typed DOM in Zig over the existing parser output | done; non-default measurement hook; aggregate 1.147x slower than `loads` |
| ZP2 | Direct CPython builder in Zig: presized lists/dicts, known-hash inserts, key cache | done; wins escaped/wide, aggregate 1.80x slower than orjson |
| ZP3 | Parser sink that emits typed nodes directly, removing the token tape from Python | done; `_loads_dom_direct` non-default, 0.949x vs loads, 1.83x orjson |
| ZP4 | Differential corpus and like-for-like performance medians | done; one-pass `_loads_fused` non-default. Time-weighted fused/orjson **0.943-0.976**; equal-weight geomean **~1.18**; fused/direct **~0.505** |
| ZP5 | Wheel packaging and cutover | blocked: geomean/tiny docs still below parity; deferred multi-failure message differs from `loads` |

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
