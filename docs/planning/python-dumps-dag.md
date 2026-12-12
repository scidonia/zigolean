# Python dumps DAG

**Status:** closed. Base `c3e9658`; final `main` includes loads/dumps, options, adapters and docs. All hot-path implementation is Zig; no C, no yyjson, no external parser.

| ID | Work | Depends on |
|---|---|---|
| D0 | `dumps(obj) -> bytes` API, encoder skeleton, strict JSON primitive/container support, errors, build wiring | done |
| D1 | Scalar encoding: integer policy, shortest round-trip float, UTF-8/escape/surrogate rules | done; scalar/string at/below orjson |
| D2 | Container traversal: list/tuple/dict[str], ordering, cycles, depth, error cleanup | done/correct; container speed 1.25-1.75x orjson (gap recorded) |
| D3 | Differential and performance harness vs stdlib/orjson; real/synthetic payloads | done |
| D4 | Options: indent, sort keys, append newline, non-str keys, strict integer | done; option/default byte identity + differentials green; option speed 1.0-2.1x |
| D5 | Extension adapters: datetime, UUID, dataclass, numpy, `default` | done; datetime/date/time, UUID, Enum values, dataclass `__dict__`/slots and adapter keys match orjson 3.13.0 byte-for-byte across the exercised corpus; callable `default` matches orjson's 255-deep chain, swallowed-callback and key-exclusion rules; numpy is absent from the worker venv, so that adapter is not claimed (gap recorded); plain speed 1.4-2.6x and adapter/default speed 1.7-4.1x orjson (paired median of 7 reps vs orjson 3.13.0, Python 3.12.16); Python-capable container walks copy their members first, and the capability scan adds a traversal to plain documents |
| D6 | Integration, split review, cutover, docs | done; public README updated; package surface documented; numpy remains an explicitly recorded gap |

## Gates

- Accepted types and errors must match the documented JSON surface.
- `loads(dumps(x))` round-trip for JSON-compatible values; differential vs stdlib/orjson.
- Cycles/depth fail deterministically; no leaks or double frees.
- Benchmark must report bytes output, time, and orjson ratio; no claim without same-process paired runs.
- No C, no yyjson, no external parser.
