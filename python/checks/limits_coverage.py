#!/usr/bin/env python3
"""Coverage for the decoder's bounds and its surrogate policy.

The decoder has no fixed 1 MiB input or token cap.  The public entry points
have no representational document-length bound either: `loads` uses the tape
path within the producer's 30-bit record span (2**30 - 1 bytes) and the fused
parser beyond it, and `_loads_fused` always uses the fused parser, whose
offsets are 64-bit.  Only memory limits them.  A token consumes at least one
input byte, so the token count is bounded by the document's own size.  The
tape producer itself remains 30-bit.  Nesting is bounded at 1024 containers.
Raw UTF-8 surrogate encodings, and escapes that spell a lone surrogate, are
refused; a paired escape is accepted.  `loads` and `_loads_fused` must agree
on every outcome, including the refusal reason and offset.

Run with the interpreter that installed the wheel:

    python checks/limits_coverage.py

An input past 2**30 - 1 bytes exercises the routing from `loads` to the fused
parser, but allocates more than a gibibyte, so it runs only when asked for:

    ZIGOLEAN_LARGE_MIB=1100 python checks/limits_coverage.py
"""

from __future__ import annotations

import os

from zigolean_json import DecodeError, loads
from zigolean_json._zigolean_json import _loads_fused

# A document past the tape producer's 30-bit span is the only one that takes
# `loads`' fused branch; it is too large for an ordinary run.
LARGE_MIB = int(os.environ.get("ZIGOLEAN_LARGE_MIB", "0"))


def outcome(fn, doc):
    try:
        return ("ok", fn(doc))
    except Exception as exc:  # noqa: BLE001 - the outcome is the comparison
        return ("err", type(exc).__name__, str(exc))


def both(doc, label):
    """Both entry points accept `doc` with the same value."""
    default = outcome(loads, doc)
    fused = outcome(_loads_fused, doc)
    assert default[0] == "ok", (label, default)
    assert fused == default, (label, default, fused)


def both_refuse(doc, label, reason, offset):
    """Both entry points refuse `doc` with the same type, reason and offset."""
    default = outcome(loads, doc)
    fused = outcome(_loads_fused, doc)
    assert default[0] == "err", (label, default)
    assert fused == default, (label, default, fused)
    assert default[1] == DecodeError.__name__, (label, default)
    assert default[2] == f"{reason} at byte {offset}", (label, default, reason, offset)
    for fn in (loads, _loads_fused):
        try:
            fn(doc)
        except DecodeError as exc:
            assert type(exc) is DecodeError, (label, type(exc))
        else:
            raise AssertionError((label, "document was accepted"))


def nested(depth: int) -> bytes:
    return b"[" * depth + b"0" + b"]" * depth


def check_sizes() -> int:
    checked = 0
    for mib in (2, 8, 16):
        body = b"a" * (mib * 1024 * 1024 - 2)
        doc = b'"' + body + b'"'
        default = loads(doc)
        fused = _loads_fused(doc)
        assert len(default) == len(fused) == len(body)
        assert default == fused
        checked += 1
    return checked


def check_large() -> int:
    """A document past the tape producer's 30-bit record span.

    `loads` routes it to the fused parser, and `_loads_fused` decodes it
    directly.  Both must return the string's full length; the two results are
    checked and released in turn so the run does not hold both at once.
    """
    if LARGE_MIB <= 1024:
        return 0
    body = b"a" * (LARGE_MIB * 1024 * 1024 - 2)
    doc = b'"' + body + b'"'
    del body
    for fn in (loads, _loads_fused):
        value = fn(doc)
        assert type(value) is str
        assert len(value) == len(doc) - 2
        assert value[:4] == "aaaa" and value[-4:] == "aaaa"
        del value
    # Both entry points report the document's own verdict past the tape bound,
    # not `input_too_long`: `loads` has handed the document to the fused parser.
    bad = doc + b"0"
    del doc
    expected = ("err", DecodeError.__name__, f"trailing_data at byte {len(bad) - 1}")
    assert outcome(loads, bad) == expected
    assert outcome(_loads_fused, bad) == expected
    return 1


def check_tokens() -> int:
    count = 1_100_000
    doc = b"[" + b",".join([b"0"] * count) + b"]"
    default = loads(doc)
    fused = _loads_fused(doc)
    assert len(default) == count and len(fused) == count
    assert default == fused
    assert default[0] == 0 and default[-1] == 0
    return 1


def check_depth() -> int:
    checked = 0
    for depth in (1023, 1024):
        doc = nested(depth)
        default = loads(doc)
        fused = _loads_fused(doc)
        value = default
        for _ in range(depth):
            assert isinstance(value, list) and len(value) == 1
            value = value[0]
        assert value == 0
        value = fused
        for _ in range(depth):
            assert isinstance(value, list) and len(value) == 1
            value = value[0]
        assert value == 0
        checked += 1
    both_refuse(nested(1025), "depth 1025", "depth_exceeded", 1024)
    checked += 1
    return checked


def check_surrogates() -> int:
    checked = 0
    # Raw UTF-8 encodings of a high and a low surrogate are invalid UTF-8, at
    # the document's end, in a value and in a key for both entry points.
    for doc in (
        b'"\xed\xa0\x80"',
        b'"\xed\xbf\xbf"',
        b'{"\xed\xa0\x80":1}',
        b"\xed\xa0\x80",
        b'"\xed\xa0"',
    ):
        both_refuse(doc, f"raw surrogate {doc!r}", "bad_utf8", len(doc))
        checked += 1
    # A document-wide UTF-8 verdict precedes a structural one: the document
    # is unterminated, yet the invalid byte is reported at its end.
    doc = b'[1,"\xed\xa0\x80"'
    both_refuse(doc, "raw surrogate precedence", "bad_utf8", len(doc))
    checked += 1
    # A lone escaped surrogate is refused at its own escape, whether the
    # document writes it in a value, a key, or beside an unrelated literal.
    for doc, offset in (
        (b'"\\ud834"', 1),
        (b'"\\udc00"', 1),
        (b'{"\\ud834":1}', 2),
        (b'"\\ud834x"', 1),
    ):
        both_refuse(doc, f"lone escape {doc!r}", "unpaired_surrogate", offset)
        checked += 1
    # A high-and-low pair is one code point.
    both(b'"\\ud834\\udd1e"', "surrogate pair")
    assert loads(b'"\\ud834\\udd1e"') == "\U0001d11e"
    checked += 1
    both(b'"\\ud834\\udd1e\xc3\xa9"', "pair with raw")
    checked += 1
    return checked


def main() -> None:
    checked = (
        check_sizes()
        + check_tokens()
        + check_depth()
        + check_surrogates()
        + check_large()
    )
    print(f"limits coverage: {checked} cases agree across both entry points")


if __name__ == "__main__":
    main()
