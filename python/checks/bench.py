#!/usr/bin/env python3
"""Parse-to-tape and tape-to-Python timings for the installed wheel.

`_time_parse` loops over the pinned producer inside the extension, so its
number is parse + walk + its own scratch, with no Python call per iteration and
no tape copy.  `_parse_tape` once, then `_loads_tape` per iteration, isolates
materialisation.  `loads` is the fused path.  Standard-library `json.loads` is a
labelled reference, not a candidate.
"""

from __future__ import annotations

import gc
import json
import time

from zigolean_json import _zigolean_json, loads


def nested() -> bytes:
    value = '"leaf"'
    for _ in range(30):
        value = '{"k":[' + value + ']}'
    return value.encode()


def corpus():
    yield "flat-ints", b"[" + b",".join(str(i).encode() for i in range(100000)) + b"]"
    yield "wide-object", b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(20000)) + b"}"
    yield "string-heavy", b"[" + b",".join(b'"s\\u00e9%d\\t\\n"' % i for i in range(20000)) + b"]"
    yield "nested", nested()


def once(name: str, doc: bytes, iters: int) -> None:
    parse_s = _zigolean_json._time_parse(doc, iters)
    tape = _zigolean_json._parse_tape(doc)
    count = (len(tape) - 16) // 8

    def loop(fn):
        start = time.perf_counter()
        for _ in range(iters):
            fn()
        return time.perf_counter() - start

    mat_s = loop(lambda: _zigolean_json._loads_tape(doc, tape))
    fused_s = loop(lambda: loads(doc))
    ref_s = loop(lambda: json.loads(doc))

    n = len(doc)
    print(
        f"{name}\tbytes={n}\ttokens={count}\ttape={len(tape)}\titers={iters}\t"
        f"parse_ns={parse_s / iters * 1e9:.1f}\tparse_MBps={n * iters / parse_s / 1e6:.1f}\t"
        f"materialize_ns={mat_s / iters * 1e9:.1f}\t"
        f"fused_ns={fused_s / iters * 1e9:.1f}\tfused_MBps={n * iters / fused_s / 1e6:.1f}\t"
        f"stdlib_ns={ref_s / iters * 1e9:.1f}"
    )


def main() -> None:
    for name, doc in corpus():
        iters = 20 if len(doc) > 200_000 else 100
        once(name, doc, iters)


if __name__ == "__main__":
    gc.disable()
    main()
