#!/usr/bin/env python3
"""Differential checks for the typed-DOM construction path.

The package's default `loads` remains the tape fold.  This script exercises
the measurement entry points that use the typed DOM and direct builder
(`_loads_dom`, `_loads_dom_tape`) against `loads`, `_loads_tape` and the
standard library on the deterministic corpus, the numeric boundaries, the
tracked repository corpus, and tampered tapes.
"""

from __future__ import annotations

import json
import random
from pathlib import Path

from zigolean_json import loads
from zigolean_json._zigolean_json import (
    _loads_dom,
    _loads_dom_tape,
    _loads_tape,
    _parse_tape,
)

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


def compare(doc: bytes, checked: list[int], expect_json: bool = True) -> None:
    default = outcome(loads, doc)
    dom = outcome(_loads_dom, doc)
    assert default == dom, (doc, default, dom)
    if default[0] == "ok":
        tape = _parse_tape(doc)
        assert outcome(_loads_tape, doc, tape) == outcome(_loads_dom_tape, doc, tape), doc
        if expect_json:
            assert default[1] == typed(json.loads(doc)), doc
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


def tampered_tape(checked: list[int]) -> None:
    import struct

    def rec(tag, start, stop):
        return tag | (start << 4) | (stop << 34)

    def tape(words):
        return b"\x00" * 16 + b"".join(struct.pack("<Q", w) for w in words)

    cases = [
        (b"[1,]", tape([rec(0, 0, 1), rec(9, 1, 2), rec(4, 2, 3), rec(1, 3, 4)])),
        (
            b'{"a":1,}',
            tape([rec(2, 0, 1), rec(10, 1, 4), rec(5, 4, 5), rec(9, 5, 6), rec(4, 6, 7), rec(3, 7, 8)]),
        ),
        (b"ab", tape([rec(10, 0, 2)])),
        (b"1_0", tape([rec(9, 0, 3)])),
        (b" 1", tape([rec(9, 0, 2)])),
        # A well-formed span whose escape body the builder must reject.
        (b'"\\q"', tape([rec(10, 0, 4)])),
        # A key position holding a number, and a colon in a value position.
        (b"{1:2}", tape([rec(2, 0, 1), rec(9, 1, 2), rec(5, 2, 3), rec(9, 3, 4), rec(3, 4, 5)])),
        (b'{:"a"}', tape([rec(2, 0, 1), rec(5, 1, 2), rec(10, 2, 5), rec(3, 5, 6)])),
    ]
    depth = (
        [rec(0, i, i + 1) for i in range(1025)]
        + [rec(9, 1025, 1026)]
        + [rec(1, i, i + 1) for i in range(1026, 2051)]
    )
    cases.append((b"[" * 1025 + b"0" + b"]" * 1025, tape(depth)))
    for doc, words in cases:
        default = outcome(_loads_tape, doc, words)
        dom = outcome(_loads_dom_tape, doc, words)
        assert default[0] == "err" and dom == default, (doc, default, dom)
        checked[0] += 1

    doc = b'{"a":[1,2,3],"b":{"c":true}}'
    packed = _parse_tape(doc)
    for cut in (1, 2, 3, 4, 5):
        short = packed[: len(packed) - 8 * cut]
        default = outcome(_loads_tape, doc, short)
        dom = outcome(_loads_dom_tape, doc, short)
        assert default[0] == "err" and dom == default, (cut, default, dom)
        checked[0] += 1


def leak_check(checked: list[int]) -> None:
    import gc
    import os

    doc = (
        b'{"key":[1,2,3,"value"],"other":{"alpha":true,"beta":null},'
        b'"escaped":"a\\u00e9\\t","big":123456789012345678901234567890}'
    )
    short = _parse_tape(doc)[:-8]
    # The 5000-digit integer is a valid JSON number but fails CPython's
    # int-string limit after 200 sibling strings have already been built,
    # so the reverse-sweep unwind must release a partial Python tree.
    partial = b"[" + b"1" * 5000 + b"," + b'"x",' * 200 + b'"x"]'

    def refuse() -> None:
        try:
            _loads_dom_tape(doc, short)
        except ValueError:
            return
        raise AssertionError("truncated tape was accepted")

    def fail_partial() -> None:
        try:
            _loads_dom(partial)
        except ValueError:
            return
        raise AssertionError("digit-limit document was accepted")

    for _ in range(50):
        _loads_dom(doc)
        refuse()
        fail_partial()
    gc.collect()

    def rss() -> int:
        with open("/proc/self/statm") as handle:
            return int(handle.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")

    before = rss()
    for _ in range(3000):
        _loads_dom(doc)
        refuse()
        fail_partial()
    gc.collect()
    grown = rss() - before
    assert grown < 20 * 1024 * 1024, grown
    print(f"dom-leak: {grown} bytes over 3000 success+unwind+partial-failure iterations")
    checked[0] += 1


def main() -> None:
    checked = [0]

    for doc in corpus_documents():
        compare(doc, checked)

    for doc in NUMERIC:
        compare(doc, checked, expect_json=False)

    files = sorted(path for pattern in CORPUS_GLOBS for path in REPO.glob(pattern))
    for path in files:
        compare(path.read_bytes(), checked, expect_json=False)

    tampered_tape(checked)
    leak_check(checked)
    print(f"dom-differential: {checked[0]} checks agree ({len(files)} repository documents)")


if __name__ == "__main__":
    main()
