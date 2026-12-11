#!/usr/bin/env python3
"""`loads` timing for each accepted input type.

The `bytes` row is the regression baseline: the same document is timed as
`bytearray`, `memoryview` and `str` so the cost of reaching the parser from
each spelling is visible.  A wheel that refuses a spelling prints
`unsupported` for it, which is how the pre-change bytes-only wheel reports.

Run with the interpreter that installed the wheel:

    python checks/bench_input_types.py
"""

from __future__ import annotations

import gc
import json
import statistics
import time

from zigolean_json import loads

REPEATS = 7
TARGET_SECONDS = 0.15


def corpus():
    yield "small", b'{"a":1,"b":[true,null,"x"],"c":{"d":-2.5}}'
    yield "medium", json.dumps({f"k{i}": [i, f"s{i}", None, i % 2 == 0] for i in range(200)}).encode()
    yield "large", b"[" + b",".join(str(i).encode() for i in range(50000)) + b"]"


def spellings(doc: bytes):
    return (
        ("bytes", doc),
        ("bytearray", bytearray(doc)),
        ("memoryview", memoryview(doc)),
        ("str", doc.decode()),
    )


def timed(obj, iters: int) -> float:
    start = time.perf_counter()
    for _ in range(iters):
        loads(obj)
    return time.perf_counter() - start


def calibrate(obj) -> int:
    iters = 1
    while timed(obj, iters) < TARGET_SECONDS and iters < 1_000_000:
        iters *= 2
    return iters


def main() -> None:
    gc.disable()
    try:
        print(f"python={__import__('sys').version.split()[0]}")
        print("doc\ttype\tbytes\titers\tns_per_call\tMBps")
        for name, doc in corpus():
            for label, obj in spellings(doc):
                try:
                    iters = calibrate(obj)
                except TypeError:
                    print(f"{name}\t{label}\t{len(doc)}\t-\tunsupported\t-")
                    continue
                samples = []
                for _ in range(REPEATS):
                    samples.append(timed(obj, iters) / iters * 1e9)
                median = statistics.median(samples)
                print(
                    f"{name}\t{label}\t{len(doc)}\t{iters}\t{median:.1f}\t"
                    f"{len(doc) / (median / 1e9) / 1e6:.1f}"
                )
    finally:
        gc.enable()


if __name__ == "__main__":
    main()
