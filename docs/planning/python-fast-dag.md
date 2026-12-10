# Python-fast backend DAG

**Status:** active. Separate from the Zigolean tape and Lean proof path.

| ID | Work | State |
|---|---|---|
| F0 | Vendor yyjson 0.12.0; build separate CPython extension | done |
| F1 | Typed-DOM direct builder: arrays/dicts/scalars; bigint fallback | done for prototype |
| F2 | Differential corpus and numeric boundaries | prototype: 414 docs agree; full 510 + mutations pending |
| F3 | Wheel packaging, clean install, audit | pending |
| F4 | orjson parity gate: same corpus, same process | bools 1.05x, nulls 1.05x, strings/containers parity, wide 1.21x; numbers/floats 0.89-0.99x remain |
| F5 | Full conformance, key cache, presized dicts, cutover decision | key cache/presized dicts landed; full 510/mutation and packaging pending |

First benchmark (MB/s, fast / orjson):

| bools | nulls | small ints | large ints | floats | plain strings | escaped | empty arr | empty obj | wide obj |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1450.7/1686.9 | 1414.9/1793.3 | 324.5/342.4 | 802.0/822.2 | 391.6/449.0 | 607.0/244.2 | 178.1/412.3 | 104.3/109.8 | 93.1/116.5 | 186.8/170.8 |

The fast backend is already at or better than orjson on plain strings, wide
objects, integers and containers; escaped strings and singleton/object overhead
are the remaining engineering gaps.
