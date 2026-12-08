#!/usr/bin/env python3
"""Deterministic conformance check against the standard library for valid JSON.

Generates a fixed-seed corpus of nested documents (ASCII and raw UTF-8, escapes,
integers, floats, literals), compares `loads` with `json.loads` on typed values
and dict order, and checks the tape round trip.  Byte mutations then check that
an accepted document still agrees with `json.loads` and that a refusal is a
`DecodeError` rather than a crash.
"""

from __future__ import annotations

import json
import random

from zigolean_json import DecodeError, loads
from zigolean_json._zigolean_json import _loads_tape, _parse_tape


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


def main() -> None:
    rng = random.Random(20261208)
    checked = 0
    for index in range(400):
        value = build(rng, rng.randrange(4))
        doc = json.dumps(value, ensure_ascii=index % 2 == 0).encode()
        got = loads(doc)
        want = json.loads(doc)
        assert typed(got) == typed(want), (doc, typed(got), typed(want))
        tape = _parse_tape(doc)
        assert typed(_loads_tape(doc, tape)) == typed(got), doc
        checked += 1

    alphabet = b'{}[],:"0123456789-+.eEtruefalsn \\\t\n'
    for _ in range(600):
        value = build(rng, 2)
        doc = bytearray(json.dumps(value).encode())
        mode = rng.randrange(3)
        if mode == 0 and doc:
            del doc[rng.randrange(len(doc))]
        elif mode == 1:
            doc.insert(rng.randrange(len(doc) + 1), rng.choice(alphabet))
        elif doc:
            doc = doc[: rng.randrange(len(doc))]
        doc = bytes(doc)
        try:
            got = loads(doc)
        except DecodeError:
            continue
        want = json.loads(doc)
        assert typed(got) == typed(want), (doc, typed(got), typed(want))
        checked += 1

    print(f"conformance: {checked} documents agree")


if __name__ == "__main__":
    main()
