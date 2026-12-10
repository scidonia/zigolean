#!/usr/bin/env python3
"""Same-process timing of the tape fold and the typed-DOM builder.

The two construction paths share the producer and the packed tape.  `loads` is
the tape fold (the default), `_loads_dom` parses and then builds through the
typed DOM, `_loads_tape` and `_loads_dom_tape` isolate materialisation from a
prebuilt tape.  `json.loads` and, when importable, `orjson.loads` are
comparisons, not candidates.  Results are dropped inside every timed loop.
"""

from __future__ import annotations

import gc
import json
import statistics
import time
from pathlib import Path

from zigolean_json import loads
from zigolean_json._zigolean_json import (
    _loads_dom,
    _loads_dom_tape,
    _loads_tape,
    _parse_tape,
)

try:
    import orjson
except ImportError:  # optional comparison
    orjson = None

REPO = Path(__file__).resolve().parents[2]
CORPUS_GLOBS = [
    "Zigolean/ReleaseFast/Differential/corpus/*.json",
    "Zigolean/ParserProof/Consumer/corpus/*.json",
]


def typed(value):
    if isinstance(value, dict):
        return ("dict", [(k, typed(v)) for k, v in value.items()])
    if isinstance(value, list):
        return ("list", [typed(v) for v in value])
    if value is None:
        return ("none",)
    if value is True:
        return ("true",)
    if value is False:
        return ("false",)
    if isinstance(value, int):
        return ("int", int(value))
    if isinstance(value, float):
        return ("float", repr(value))
    if isinstance(value, str):
        return ("str", value)
    raise AssertionError(f"unexpected type {type(value)!r}")


def nested(depth: int) -> bytes:
    value = '"leaf"'
    for _ in range(depth):
        value = '{"k":[' + value + "]}"
    return value.encode()


def synthetic() -> list[tuple[str, bytes]]:
    n = 20_000
    arr = lambda items: b"[" + b",".join(items) + b"]"
    return [
        ("bools", arr([b"true", b"false"] * (n // 2))),
        ("nulls", arr([b"null"] * n)),
        ("small-ints", arr([str(i).encode() for i in range(n)])),
        ("large-ints", arr([str(10**15 + i).encode() for i in range(n)])),
        ("floats", arr([f"{i}.5".encode() for i in range(n)])),
        ("plain-strings", arr([b'"s"'] * n)),
        ("escaped-strings", arr([b'"s\\u00e9"'] * n)),
        ("empty-arrays", arr([b"[]"] * n)),
        ("empty-objects", arr([b"{}"] * n)),
        ("wide-object", b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(n)) + b"}"),
        ("nested", nested(30)),
        ("flat-ints", b"[" + b",".join(str(i).encode() for i in range(100_000)) + b"]"),
    ]


def repository() -> list[tuple[str, bytes]]:
    return [
        (f"{path.parent.name}/{path.name}", path.read_bytes())
        for pattern in CORPUS_GLOBS
        for path in sorted(REPO.glob(pattern))
    ]


def run(fn, *args) -> float:
    fn(*args)
    start = time.perf_counter()
    fn(*args)
    one = time.perf_counter() - start
    iters = max(3, min(2000, int(0.05 / max(one, 1e-9))))
    samples = []
    for _ in range(3):
        start = time.perf_counter()
        for _ in range(iters):
            fn(*args)
        samples.append((time.perf_counter() - start) / iters)
    return statistics.median(samples)


def compare(doc: bytes) -> None:
    want = typed(loads(doc))
    assert typed(_loads_dom(doc)) == want, doc
    tape = _parse_tape(doc)
    assert typed(_loads_tape(doc, tape)) == want, doc
    assert typed(_loads_dom_tape(doc, tape)) == want, doc
    if orjson is not None:
        assert typed(orjson.loads(doc)) == want, doc


def main() -> None:
    gc.disable()
    print(f"orjson: {'unavailable' if orjson is None else orjson.__version__}")
    header = (
        "workload\tbytes\ttokens\tloads_ns\tdom_ns\tdom/loads\tloads_MBps\tdom_MBps\t"
        "stdlib_ns\torjson_ns\tdom/orjson\tmat_loads_ns\tmat_dom_ns\tmat_dom/mat_loads"
    )
    print(header)

    rows = []
    repo_rows = []
    for is_repo, docs in ((False, synthetic()), (True, repository())):
        for name, doc in docs:
            try:
                compare(doc)
            except ValueError as exc:  # expected refusal of a corpus document
                print(f"{name}\tSKIP\t{type(exc).__name__}: {exc}")
                continue
            tape = _parse_tape(doc)
            tokens = (len(tape) - 16) // 8
            timings = {
                "loads": run(loads, doc),
                "dom": run(_loads_dom, doc),
                "stdlib": run(json.loads, doc),
                "orjson": None if orjson is None else run(orjson.loads, doc),
                "mat_loads": run(_loads_tape, doc, tape),
                "mat_dom": run(_loads_dom_tape, doc, tape),
            }
            n = len(doc)
            row = (name, n, tokens, timings)
            rows.append(row)
            if is_repo:
                repo_rows.append(row)
            orjson_ns = "-" if timings["orjson"] is None else f"{timings['orjson'] * 1e9:.1f}"
            dom_orjson = "-" if timings["orjson"] is None else f"{timings['dom'] / timings['orjson']:.2f}"
            print(
                f"{name}\t{n}\t{tokens}\t"
                f"{timings['loads'] * 1e9:.1f}\t{timings['dom'] * 1e9:.1f}\t"
                f"{timings['dom'] / timings['loads']:.3f}\t"
                f"{n / timings['loads'] / 1e6:.1f}\t{n / timings['dom'] / 1e6:.1f}\t"
                f"{timings['stdlib'] * 1e9:.1f}\t{orjson_ns}\t{dom_orjson}\t"
                f"{timings['mat_loads'] * 1e9:.1f}\t{timings['mat_dom'] * 1e9:.1f}\t"
                f"{timings['mat_dom'] / timings['mat_loads']:.3f}"
            )

    repo = aggregate(repo_rows)
    orjson_ns = "-" if repo["orjson"] is None else f"{repo['orjson'] * 1e9:.1f}"
    dom_orjson = "-" if repo["orjson"] is None else f"{repo['dom'] / repo['orjson']:.2f}"
    print(
        "repo-aggregate\t"
        f"{repo['bytes']}\t{repo['tokens']}\t"
        f"{repo['loads'] * 1e9:.1f}\t{repo['dom'] * 1e9:.1f}\t{repo['dom'] / repo['loads']:.3f}\t"
        f"{repo['bytes'] / repo['loads'] / 1e6:.1f}\t{repo['bytes'] / repo['dom'] / 1e6:.1f}\t"
        f"{repo['stdlib'] * 1e9:.1f}\t{orjson_ns}\t{dom_orjson}\t"
        f"{repo['mat_loads'] * 1e9:.1f}\t{repo['mat_dom'] * 1e9:.1f}\t"
        f"{repo['mat_dom'] / repo['mat_loads']:.3f}\t"
        f"files={repo['files']}"
    )


def aggregate(rows):
    if not rows:
        return {key: 0.0 for key in ("loads", "dom", "stdlib", "orjson", "mat_loads", "mat_dom")} | {
            "bytes": 0,
            "tokens": 0,
            "files": 0,
        }
    agg = {
        "bytes": sum(n for _, n, _, _ in rows),
        "tokens": sum(tokens for _, _, tokens, _ in rows),
        "files": len(rows),
    }
    for key in ("loads", "dom", "stdlib", "orjson", "mat_loads", "mat_dom"):
        values = [timing[key] for _, _, _, timing in rows if timing[key] is not None]
        agg[key] = None if not values else sum(values)
    return agg


if __name__ == "__main__":
    main()
