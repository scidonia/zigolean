#!/usr/bin/env python3
"""Differential and same-process timing for the parser-sink paths.

`_loads_dom_direct` runs the parser sink: the staging pass and the
validate-only walk emit typed nodes without producing a token tape.
`_loads_fused` is a separate single-pass parser that builds each Python value
where it recognises it, without a staging pass, DOM layout or reverse sweep.
A short document (at most 64 bytes) is built by a bounded direct builder,
which returns anything it cannot build to the single pass.  This script
compares both with `loads`, `_loads_dom`, `_loads_tape` over `_parse_tape`,
the standard library and, when importable, orjson, on the deterministic
generated corpus, the tracked repository corpus, the numeric boundaries,
refusal fixtures and truncated documents.  It then prints per-document
medians (warmup, nine repetitions) and writes JSONL with `--out`.
"""

from __future__ import annotations

import argparse
import gc
import json
import random
import statistics
import time
from pathlib import Path

from zigolean_json import DecodeError, loads
from zigolean_json._zigolean_json import (
    _loads_dom,
    _loads_dom_direct,
    _loads_fused,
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


def build(rng, depth):
    if depth <= 0:
        return rng.choice(
            [
                None,
                True,
                False,
                rng.randint(-10**12, 10**12),
                rng.choice([0.5, -0.0, 1e300, 1e-300, 3.25]),
                rng.choice(["", "a", "café", "☃", "😀", "\u0000", 'q"q', "b\\b"]),
            ]
        )
    kind = rng.randrange(3)
    if kind == 0:
        return [build(rng, depth - 1) for _ in range(rng.randrange(4))]
    return {f"k{rng.randrange(5)}": build(rng, depth - 1) for _ in range(rng.randrange(4))}


def outcome(fn, *args):
    try:
        return ("ok", typed(fn(*args)))
    except Exception as exc:  # noqa: BLE001 - the point is the exact outcome
        return ("err", type(exc).__name__, str(exc))


def tape_outcome(doc: bytes):
    try:
        tape = _parse_tape(doc)
    except Exception as exc:  # noqa: BLE001 - compare the refusal itself
        return ("err", type(exc).__name__, str(exc))
    return outcome(_loads_tape, doc, tape)


def compare(
    doc: bytes,
    checked: list[int],
    expect_json: bool = True,
    compare_orjson: bool = True,
) -> None:
    default = outcome(loads, doc)
    dom = outcome(_loads_dom, doc)
    assert dom == default, (doc, default, dom)
    direct = outcome(_loads_dom_direct, doc)
    assert direct == default, (doc, default, direct)
    fused = outcome(_loads_fused, doc)
    assert fused == default, (doc, default, fused)
    assert tape_outcome(doc) == default, doc
    if default[0] == "ok":
        if expect_json:
            assert default[1] == typed(json.loads(doc)), doc
        if orjson is not None and compare_orjson:
            try:
                other = ("ok", typed(orjson.loads(doc)))
            except Exception as exc:  # noqa: BLE001 - optional comparison
                other = ("err", type(exc).__name__, str(exc))
            if other[0] == "ok":
                assert other == default, doc
    checked[0] += 1


def corpus_documents():
    rng = random.Random(20261208)
    for index in range(400):
        value = build(rng, rng.randrange(4))
        yield json.dumps(value, ensure_ascii=index % 2 == 0).encode()
    alphabet = b'{}[],:"0123456789-+.eEtruefalsn \\\t\n'
    for _ in range(600):
        doc = bytearray(json.dumps(build(rng, 2)).encode())
        mode = rng.randrange(3)
        if mode == 0 and doc:
            del doc[rng.randrange(len(doc))]
        elif mode == 1:
            doc.insert(rng.randrange(len(doc) + 1), rng.choice(alphabet))
        elif doc:
            doc = doc[: rng.randrange(len(doc))]
        yield bytes(doc)


NUMERIC = [
    b"0", b"-0", b"1", b"-1",
    b"9223372036854775807", b"9223372036854775808",
    b"-9223372036854775808", b"-9223372036854775809",
    b"18446744073709551615", b"18446744073709551616",
    b"123456789012345678901234567890",
    b"-123456789012345678901234567890",
    b"1.5", b"-2.25e3", b"-0.0", b"1e999", b"-1e999", b"1e-999",
    b"0." + b"1" * 300 + b"e-300", b"1" * 5000,
]

# A duplicate key keeps its first insertion position and takes the last value.
# The generated corpus comes from Python dicts and never carries one.
DUPLICATE_KEYS = [
    b'{"a":1,"a":2}',
    b'{"a":1,"\\u0061":2}',
    b'{"\\u0061":1,"a":2}',
    b"{" + b",".join(b'"k%d":%d' % (i % 100, i) for i in range(20_000)) + b"}",
]

REFUSALS = [
    b"",
    b'{"a":',
    b"[1,]",
    b"tru",
    b"01",
    b'"a\x01b"',
    b'"\\ud834"',
    '"\ufdd0"'.encode(),
    b'"\\ufdd0"',
    b'"\\ufffe"',
    b'"\xff"',
    b"\xed\xa0\x80",
    b"\xef\xbb\xbf{}",
    b"1 2",
    b'{"a":1} x',
    b'{"a":[1,2,3],"b":}',
    b'{"a":{"b":[true,false,null]},"c":',
    b"[" * 129 + b"0" + b"]" * 129,
    b'"unterminated',
    b'"\\q"',
    # A multi-byte lead that crosses the closing quote is invalid UTF-8; the
    # trailing document makes an overrun visible instead of silent.
    b'["a\\n\xc3",' + b"1" * 1000 + b"]",
    b'"\xf0"',
    b'["\xc3"]',
    b'["\xf0\x9f"]',
    b'"\xf0\x9f\xbf"',
    b'["a", "\xf0"]',
    b'"\xc3\\n"',
    b'["\xe0\x80\xaf"]',
    b'"\xf4\xbf\xbf\xbf"',
    b'"\xc3\x28"',
    b"[][",
    b'{"a" 1}',
    b"-",
    b"1e",
    b" " * (1048576 + 1),
    # A construction failure (the integer digit limit) is deferred; the later
    # syntax refusal must still win with the same DecodeError as `loads`.
    b"[" + b"1" * 5000 + b"] x",
    b"[" + b"1" * 5000 + b",]",
    b'{"a":' + b"1" * 5000 + b',"b":}',
]

TRUNCATION_SOURCES = [
    b'{"a":[1,2,3],"b":{"c":true}}',
    b'[1,2.5,"x\\u00e9",true,null]',
    b'{"k":"caf\xc3\xa9"}',
    b'[[[{"a":[]}]]]',
]


def truncations():
    for doc in TRUNCATION_SOURCES:
        for cut in range(1, len(doc)):
            yield doc[:cut]


def compare_refusal(doc: bytes, checked: list[int]) -> None:
    want = outcome(loads, doc)
    assert want[0] == "err", (doc, want)
    for fn in (_loads_dom, _loads_dom_direct, _loads_fused):
        got = outcome(fn, doc)
        assert got == want, (doc, want, got)
    assert tape_outcome(doc) == want, doc
    checked[0] += 1


def leak_check(checked: list[int]) -> None:
    import os

    doc = (
        b'{"key":[1,2,3,"value"],"other":{"alpha":true,"beta":null},'
        b'"escaped":"a\\u00e9\\t","big":123456789012345678901234567890}'
    )
    # The 5000-digit integer is a valid JSON number but fails CPython's
    # int-string limit after 200 sibling strings have already been built, so
    # the reverse-sweep unwind must release a partial Python tree.
    partial = b"[" + b"1" * 5000 + b"," + b'"x",' * 200 + b'"x"]'
    truncated = b'{"a":[1,2,3],"b":{"c":true}}'[:-2]

    def refuse(fn) -> None:
        try:
            fn(truncated)
        except DecodeError:
            return
        raise AssertionError("truncated document was accepted")

    def fail_partial(fn) -> None:
        try:
            fn(partial)
        except ValueError:
            return
        raise AssertionError("digit-limit document was accepted")

    for fn in (_loads_dom_direct, _loads_fused):
        for _ in range(50):
            fn(doc)
            refuse(fn)
            fail_partial(fn)
    gc.collect()

    def rss() -> int:
        with open("/proc/self/statm") as handle:
            return int(handle.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")

    before = rss()
    for fn in (_loads_dom_direct, _loads_fused):
        for _ in range(3000):
            fn(doc)
            refuse(fn)
            fail_partial(fn)
    gc.collect()
    grown = rss() - before
    assert grown < 20 * 1024 * 1024, grown
    print(
        f"leak: {grown} bytes over 6000 success+refusal+partial-failure "
        "iterations across the direct and fused builders"
    )
    checked[0] += 1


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


def median_ns(fn, *args) -> float:
    fn(*args)  # warmup
    samples = []
    for _ in range(9):
        start = time.perf_counter_ns()
        fn(*args)
        samples.append(time.perf_counter_ns() - start)
    return float(statistics.median(samples))


def mbps(size: int, ns: float) -> float:
    return size * 1e3 / ns


def measure(out_path: Path | None) -> None:
    print(f"orjson: {'unavailable' if orjson is None else orjson.__version__}")
    print(
        "workload\tbytes\tloads_ns\tdom_ns\tdirect_ns\tfused_ns\t"
        "direct/loads\tfused/loads\tfused/direct\t"
        "loads_MBps\tdom_MBps\tdirect_MBps\tfused_MBps\t"
        "stdlib_ns\torjson_ns\tdirect/orjson\tfused/orjson"
    )
    records = []
    gc.disable()
    try:
        for name, doc in synthetic() + repository():
            try:
                want = typed(loads(doc))
            except ValueError as exc:  # expected refusal of a corpus document
                print(f"{name}\tSKIP\t{type(exc).__name__}: {exc}")
                continue
            assert typed(_loads_dom(doc)) == want, doc
            assert typed(_loads_dom_direct(doc)) == want, doc
            assert typed(_loads_fused(doc)) == want, doc
            if orjson is not None:
                try:
                    other = typed(orjson.loads(doc))
                except Exception:  # noqa: BLE001 - optional comparison
                    other = None
                if other is not None:
                    assert other == want, doc

            timings = {
                "loads": median_ns(loads, doc),
                "dom": median_ns(_loads_dom, doc),
                "direct": median_ns(_loads_dom_direct, doc),
                "fused": median_ns(_loads_fused, doc),
                "stdlib": median_ns(json.loads, doc),
                "orjson": None if orjson is None else median_ns(orjson.loads, doc),
            }
            size = len(doc)
            orjson_ns = "-" if timings["orjson"] is None else f"{timings['orjson']:.1f}"
            direct_orjson = (
                "-" if timings["orjson"] is None else f"{timings['direct'] / timings['orjson']:.2f}"
            )
            fused_orjson = (
                "-" if timings["orjson"] is None else f"{timings['fused'] / timings['orjson']:.2f}"
            )
            ratio = timings["direct"] / timings["loads"]
            fused_ratio = timings["fused"] / timings["loads"]
            fused_direct = timings["fused"] / timings["direct"]
            print(
                f"{name}\t{size}\t"
                f"{timings['loads']:.1f}\t{timings['dom']:.1f}\t{timings['direct']:.1f}\t"
                f"{timings['fused']:.1f}\t"
                f"{ratio:.3f}\t{fused_ratio:.3f}\t{fused_direct:.3f}\t"
                f"{mbps(size, timings['loads']):.1f}\t{mbps(size, timings['dom']):.1f}\t"
                f"{mbps(size, timings['direct']):.1f}\t{mbps(size, timings['fused']):.1f}\t"
                f"{timings['stdlib']:.1f}\t{orjson_ns}\t{direct_orjson}\t{fused_orjson}"
            )
            records.append(
                {
                    "workload": name,
                    "bytes": size,
                    "loads_ns": timings["loads"],
                    "dom_ns": timings["dom"],
                    "direct_ns": timings["direct"],
                    "fused_ns": timings["fused"],
                    "stdlib_ns": timings["stdlib"],
                    "orjson_ns": timings["orjson"],
                    "direct_over_loads": ratio,
                    "fused_over_loads": fused_ratio,
                    "fused_over_direct": fused_direct,
                    "loads_MBps": mbps(size, timings["loads"]),
                    "dom_MBps": mbps(size, timings["dom"]),
                    "direct_MBps": mbps(size, timings["direct"]),
                    "fused_MBps": mbps(size, timings["fused"]),
                }
            )
    finally:
        gc.enable()

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as handle:
            for record in records:
                handle.write(json.dumps(record, sort_keys=True) + "\n")
        print(f"wrote {len(records)} JSONL rows to {out_path}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=None, help="write per-document JSONL here")
    args = parser.parse_args()

    checked = [0]
    for doc in corpus_documents():
        compare(doc, checked)
    for doc in NUMERIC:
        # orjson maps integers outside 64 bits to float, so it is not an
        # oracle for these literals; the typed equality above still is.
        compare(doc, checked, expect_json=False, compare_orjson=False)
    for doc in DUPLICATE_KEYS:
        compare(doc, checked)
    files = sorted(path for pattern in CORPUS_GLOBS for path in REPO.glob(pattern))
    for path in files:
        compare(path.read_bytes(), checked, expect_json=False)
    for doc in REFUSALS:
        compare_refusal(doc, checked)
    for doc in truncations():
        compare(doc, checked, expect_json=False)
    leak_check(checked)
    print(f"direct-differential: {checked[0]} checks agree ({len(files)} repository documents)")

    measure(args.out)


if __name__ == "__main__":
    main()
