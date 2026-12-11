#!/usr/bin/env python3
"""Behavior checks for the direct parser sink.

The subject is the installed extension attribute
``zigolean_json._zigolean_json._loads_dom_direct``.  A Python caller passes one
immutable ``bytes`` document and receives ordinary Python values or a
``DecodeError``.  The oracle is ``zigolean_json.loads`` on the same document;
no standard-library parser, no recorded expected value, and no network, clock,
model or temporary file is involved.  Fixtures are the literals below, the
tracked repository corpus, and a fixed-seed generated set.
"""

from __future__ import annotations

import json
import random
from pathlib import Path

from zigolean_json import loads
from zigolean_json import _zigolean_json

REPO = Path(__file__).resolve().parents[2]

CORPUS_GLOBS = [
    "Zigolean/ReleaseFast/Differential/corpus/*.json",
    "Zigolean/ParserProof/Consumer/corpus/*.json",
]

# Fixed-seed generated set: the same document generator as
# ``python/checks/dom_differential.py``, then one single-byte mutation per
# document using that script's mutation alphabet.
GENERATOR_SEED = 20261210
GENERATED_VALID = 200
GENERATED_MUTATED = 200
MUTATION_ALPHABET = b'{}[],:"0123456789-+.eEtruefalsn \\\t\n'

ACCEPTED_LITERALS = [
    b"null",
    b"true",
    b"false",
    b"0",
    b"-0",
    b"1.5",
    b"{}",
    b"[]",
    b"[[]]",
    b'{"a":{}}',
    b'{"a": [1, 2.5, null, true, false, {"b": "c"}], "d": -3}',
    b'"caf\xc3\xa9"',  # raw non-ASCII
    b'"\\u00e9"',  # escaped non-ASCII
    b'"\\ud83d\\ude00"',  # surrogate pair
    b'"a\\u0000b"',  # escaped control character
    b'"q\\"q"',
    b'"b\\\\b"',
    b' {"k": 1} \n',  # surrounding whitespace
    b'{"a": 1, "a": 2}',  # duplicate key
]

REFUSAL_LITERALS = [
    b"\xef\xbb\xbf{}",  # byte-order mark
    b'"\xff"',  # invalid UTF-8
    b'"\\ud800"',  # lone surrogate escape
    b'"\xef\xb7\x90"',  # raw U+FDD0
    b'"\\ufdd0"',  # escaped U+FDD0
    b'"\x01"',  # raw control character
    b"[] []",  # trailing data
    b'{"a":',  # truncated document
    b'{"a" 1}',  # expected colon
    b"[1,]",  # expected comma
    b"01",  # bad number
    b"tru",  # bad literal
    b"[" * 1025 + b"0" + b"]" * 1025,  # depth 1025
]

NUMERIC_LITERALS = [
    b"0",
    b"-0",
    b"1",
    b"-1",
    b"9223372036854775807",
    b"9223372036854775808",
    b"-9223372036854775808",
    b"-9223372036854775809",
    b"18446744073709551615",
    b"18446744073709551616",
    b"123456789012345678901234567890",
    b"1.5",
    b"-2.25e3",
    b"-0.0",
    b"1e999",
    b"-1e999",
    b"1e-999",
    b"1" * 5000,  # interpreter int-string limit
]

DUPLICATE_KEY_LITERALS = [
    (b'{"a": 1, "a": 2}', {"a": 2}),
    (b'{"a": 1, "\\u0061": 2}', {"a": 2}),
    (b'{"\\u0061": 1, "a": 2}', {"a": 2}),
]


def typed(value):
    """Project a decoded value so bool never equals int and float never equals int."""
    if isinstance(value, dict):
        return ("dict", [(key, typed(item)) for key, item in value.items()])
    if isinstance(value, list):
        return ("list", [typed(item) for item in value])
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


def outcome(fn, doc):
    try:
        return ("ok", typed(fn(doc)))
    except Exception as exc:  # the exact class and message are the outcome
        return ("err", type(exc).__name__, str(exc))


def tracked_corpus_documents():
    return sorted(
        path for pattern in CORPUS_GLOBS for path in REPO.glob(pattern)
    )


def build(rng, depth):
    """The deterministic document generator of ``checks/dom_differential.py``."""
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


def generated_documents():
    """Return the fixed-seed valid documents and their single-byte mutations."""
    rng = random.Random(GENERATOR_SEED)
    valid = []
    for index in range(GENERATED_VALID):
        value = build(rng, rng.randrange(4))
        valid.append(json.dumps(value, ensure_ascii=index % 2 == 0).encode())
    mutated = []
    for doc in valid:
        edit = bytearray(doc)
        mode = rng.randrange(3)
        if mode == 0 and edit:
            del edit[rng.randrange(len(edit))]
        elif mode == 1:
            edit.insert(rng.randrange(len(edit) + 1), rng.choice(MUTATION_ALPHABET))
        elif edit:
            edit[rng.randrange(len(edit))] = rng.choice(MUTATION_ALPHABET)
        mutated.append(bytes(edit))
    return valid, mutated


def zps1_accepted_documents_agree_with_loads() -> None:
    """An accepted document decodes to the same typed value through both entries."""
    assert hasattr(_zigolean_json, "_loads_dom_direct"), "direct hook is absent"
    direct = _zigolean_json._loads_dom_direct
    paths = tracked_corpus_documents()
    assert paths, "tracked corpus is absent"
    valid, _ = generated_documents()
    for doc in ACCEPTED_LITERALS:
        assert typed(direct(doc)) == typed(loads(doc)), doc
    corpus_checked = 0
    for path in paths:
        doc = path.read_bytes()
        try:
            expected = loads(doc)
        except Exception:
            continue  # the oracle refuses this document; not an accepted one
        assert typed(direct(doc)) == typed(expected), path
        corpus_checked += 1
    assert corpus_checked > 0, "tracked corpus contributed no accepted document"
    for doc in valid:
        assert typed(direct(doc)) == typed(loads(doc)), doc


def zps2_refusals_match_loads() -> None:
    """A refused document raises the same class and message through both entries."""
    direct = _zigolean_json._loads_dom_direct
    _, mutated = generated_documents()
    for doc in REFUSAL_LITERALS:
        expected = outcome(loads, doc)
        assert expected[0] == "err", ("fixture is accepted by the oracle", doc)
        assert outcome(direct, doc) == expected, doc
    for doc in mutated:
        expected = outcome(loads, doc)
        if expected[0] != "err":
            continue  # the oracle accepts this mutation; not a refusal fixture
        assert outcome(direct, doc) == expected, doc


def zps3_numeric_typing_and_dict_order() -> None:
    """Number typing, integer boundaries and object key order match the oracle."""
    direct = _zigolean_json._loads_dom_direct
    for doc in NUMERIC_LITERALS:
        expected = outcome(loads, doc)
        if expected[0] == "err":
            assert outcome(direct, doc) == expected, doc
            continue
        left = direct(doc)
        right = loads(doc)
        assert type(left) is type(right), (doc, type(left), type(right))
        assert typed(left) == typed(right), doc
    for doc, expected_value in DUPLICATE_KEY_LITERALS:
        left = direct(doc)
        right = loads(doc)
        assert list(left) == list(right), (doc, list(left), list(right))
        assert left == expected_value, (doc, left, expected_value)


def zps4_depth_boundary() -> None:
    """The last accepted nesting and the first refused one match the oracle."""
    direct = _zigolean_json._loads_dom_direct
    accepted = b"[" * 1024 + b"0" + b"]" * 1024
    for fn in (loads, direct):
        value = fn(accepted)
        for _ in range(1024):
            assert isinstance(value, list) and len(value) == 1
            value = value[0]
        assert value == 0
    refused = b"[" * 1025 + b"0" + b"]" * 1025
    expected = outcome(loads, refused)
    assert expected == ("err", "DecodeError", "depth_exceeded at byte 1024"), expected
    assert outcome(direct, refused) == expected, refused


def main() -> None:
    zps1_accepted_documents_agree_with_loads()
    zps2_refusals_match_loads()
    zps3_numeric_typing_and_dict_order()
    zps4_depth_boundary()
    print("ZPS1 ZPS2 ZPS3 ZPS4: the direct sink agrees with loads")


if __name__ == "__main__":
    main()
