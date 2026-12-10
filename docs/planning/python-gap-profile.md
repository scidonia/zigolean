# Python wheel gap profile

**Date:** 2026-12-10. Same-run measurement on `python-gap-profile-01a23129`
(AMD EPYC 9B45, CPython 3.12.16), wheel `9c1f83f6…`, orjson 3.13.0.

The unit is **ns per tape token**, not per byte or per token kind. `parse` is
`_time_parse`; `materialize` is `_parse_tape` once then `_loads_tape`;
`fused` is `loads`; `orjson` is its total `loads`. The documents use the same
producer and token count where noted.

| Workload | tokens | parse | materialize | fused | stdlib | orjson | fused/orjson |
|---|---:|---:|---:|---:|---:|---:|---:|
| bools | 40,001 | 2.30 | 4.18 | 6.57 | 3.17 | **1.42** | 4.6× |
| nulls | 40,001 | 2.03 | 4.72 | 6.14 | 3.10 | **1.19** | 5.2× |
| small ints | 40,001 | 2.19 | **16.71** | 19.44 | 20.60 | **6.71** | 2.9× |
| large ints | 40,001 | 3.47 | **24.52** | 27.97 | 25.56 | **8.61** | 3.2× |
| floats | 40,001 | 3.73 | **20.38** | 24.17 | 25.03 | **7.84** | 3.1× |
| plain strings | 40,001 | 1.18 | 7.02 | 8.85 | 5.49 | **7.51** | 1.2× |
| escaped strings | 40,001 | 4.88 | **32.41** | 37.38 | 23.05 | **10.79** | 3.5× |
| empty arrays | 60,001 | 1.31 | 9.64 | 10.98 | 10.33 | **8.23** | 1.3× |
| empty objects | 60,001 | 1.37 | 9.18 | 11.07 | 10.49 | **7.60** | 1.5× |
| wide object | 80,001 | 1.97 | 23.24 | 25.52 | 29.07 | **18.99** | 1.3× |

## Reading

- **Number conversion is a major cost.** With the same token count, materializing
  small ints costs 16.7 ns/token, large ints 24.5, floats 20.4; plain strings
  cost 7.0 and booleans 4.2. The current number path copies the span into
  `Scratch` and calls `PyLong_FromString` or `PyOS_string_to_double`.
- **Escaped strings are the other large scalar cost** (32.4 ns/token): the
  scratch decode path, not plain UTF-8 string construction (7.0, competitive
  with orjson's 7.5 total).
- **The tape/construction overhead is still real.** For booleans/nulls, our
  parse-to-tape alone (2.0-2.3 ns/token) is slower than orjson's total
  (1.2-1.4); fused is 4.6-5.2×. For empty containers and wide objects the gap is
  only ~1.3-1.5×; those paths are close.
- **No single number explains the full 2×.** Number and escaped-string
  materialization dominate number/string-heavy documents; plain strings and
  containers are near parity. A mixed-corpus gap is the weighted sum of scalar
  conversion, escape decoding, and per-token tape/C-API overhead.

## Next variants, in order

1. Fast small-integer path: parse digits in Zig into `i64`/`u64` and call
   `PyLong_FromLongLong`; fall back to `PyLong_FromString` for overflow/large
   numbers. This directly targets the 2.5-3× number gap.
2. Fast float parser feeding `PyFloat_FromDouble`, preserving CPython's exact
   parsing/overflow rules.
3. Escape/string decode fast path; plain UTF-8 strings already competitive.
4. Dict/list construction only after scalar conversion; list pre-sizing was
   already measured as a regression.

The list pre-sizing result and this profile together rule out "more list
capacity" as the main lever.
