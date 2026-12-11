# Python dumps DAG

**Status:** active. Base `c3e9658`. All hot-path implementation is Zig; no C, no yyjson, no external parser.

| ID | Work | Depends on |
|---|---|---|
| D0 | `dumps(obj) -> bytes` API, encoder skeleton, strict JSON primitive/container support, errors, build wiring | - |
| D1 | Scalar encoding: integer policy, shortest round-trip float, UTF-8/escape/surrogate rules | D0 |
| D2 | Container traversal: list/tuple/dict[str], ordering, cycles, depth, error cleanup | D0 |
| D3 | Differential and performance harness vs stdlib/orjson; real/synthetic payloads | - |
| D4 | Options: indent, sort keys, append newline, non-str keys, strict integer | D1, D2 |
| D5 | Extension adapters: datetime, UUID, dataclass, numpy, `default` | D4 |
| D6 | Integration, split review, cutover, docs | D1-D5 |

## Gates

- Accepted types and errors must match the documented JSON surface.
- `loads(dumps(x))` round-trip for JSON-compatible values; differential vs stdlib/orjson.
- Cycles/depth fail deterministically; no leaks or double frees.
- Benchmark must report bytes output, time, and orjson ratio; no claim without same-process paired runs.
- No C, no yyjson, no external parser.
