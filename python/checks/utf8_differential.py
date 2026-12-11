#!/usr/bin/env python3
"""UTF-8 differential: `_loads_fused` against the `loads` oracle.

`loads` is the unchanged document validator, so it is the oracle for both the
accepted value and the refusal (exception type, reason and offset).  Every
document is also parsed with `json.loads` when the oracle accepts it.  The
enumeration is deterministic and offline; no orjson is imported.

Documents are built from a raw body and an envelope.  The array envelope is
the one the exhaustive three-byte sweep uses; the other sets use all four
envelopes, which covers a value position, a key position, and the escape
decoder (the body follows a `\\t` escape).

Run with the interpreter that installed the wheel:

    python checks/utf8_differential.py            # full suite
    python checks/utf8_differential.py --quick    # skips the 16.7M sweep
"""

from __future__ import annotations

import argparse
import json

from zigolean_json import loads
from zigolean_json._zigolean_json import _loads_fused


def typed(value):
    """A JSON-shaped value with Python types kept explicit."""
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


def outcome(fn, doc):
    try:
        return ("ok", typed(fn(doc)))
    except Exception as exc:  # noqa: BLE001 - the outcome is the comparison
        return ("err", type(exc).__name__, str(exc))


CHECKS = [0]


def check(doc: bytes) -> None:
    oracle = outcome(loads, doc)
    fused = outcome(_loads_fused, doc)
    if fused != oracle:
        raise SystemExit(
            "divergence\n  doc:   %r\n  loads: %r\n  fused: %r" % (doc, oracle, fused)
        )
    if oracle[0] == "ok":
        expected = typed(json.loads(doc))
        if oracle[1] != expected:
            raise SystemExit(
                "oracle mismatch against json.loads\n  doc:  %r\n  loads: %r\n  json: %r"
                % (doc, oracle[1], expected)
            )
    elif oracle[1] == "DecodeError" and oracle[2].startswith("bad_utf8"):
        want = f"bad_utf8 at byte {len(doc)}"
        if oracle[2] != want:
            raise SystemExit(
                "bad_utf8 offset\n  doc:  %r\n  loads: %r\n  want: %r"
                % (doc, oracle[2], want)
            )
    CHECKS[0] += 1


def env_string(body: bytes) -> bytes:
    return b'"' + body + b'"'


def env_array(body: bytes) -> bytes:
    return b'["' + body + b'"]'


def env_key(body: bytes) -> bytes:
    return b'{"' + body + b'":0}'


def env_escape(body: bytes) -> bytes:
    return b'"x\\t' + body + b'"'


ENVELOPES = (env_string, env_array, env_key, env_escape)


def check_bodies(name: str, bodies) -> None:
    before = CHECKS[0]
    for body in bodies:
        for env in ENVELOPES:
            check(env(body))
    print(f"{name}: {CHECKS[0] - before} checks")


def one_byte_bodies():
    for a in range(256):
        yield bytes((a,))


def two_byte_bodies():
    for a in range(256):
        for b in range(256):
            yield bytes((a, b))


# Representative second/third/fourth bytes for the four-byte boundary grid.
FOUR_SECONDS = (0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF)
FOUR_CONT = (0x00, 0x7F, 0x80, 0xBF, 0xC0, 0xFF)


def four_byte_bodies():
    for lead in range(0xF0, 0xF8):
        for second in FOUR_SECONDS:
            for third in FOUR_CONT:
                for fourth in FOUR_CONT:
                    yield bytes((lead, second, third, fourth))
    for cp in (0x10000, 0x10348, 0x10FFFF):
        yield chr(cp).encode("utf-8")


def truncated_bodies():
    """Every proper prefix, as a distinct byte string, of a valid encoding."""
    # 2-byte: the lead alone.
    for lead in range(0xC2, 0xE0):
        yield bytes((lead,))
    # 3-byte: the lead alone, and the lead with its valid second byte.
    yield b"\xe0"
    for second in range(0xA0, 0xC0):
        yield bytes((0xE0, second))
    for lead in list(range(0xE1, 0xED)) + [0xEE, 0xEF]:
        yield bytes((lead,))
        for second in range(0x80, 0xC0):
            yield bytes((lead, second))
    yield b"\xed"
    for second in range(0x80, 0xA0):
        yield bytes((0xED, second))
    # 4-byte: the lead, the lead with a valid second, and the first three
    # bytes of every valid encoding (the fourth does not affect a prefix).
    yield b"\xf0"
    for second in range(0x90, 0xC0):
        yield bytes((0xF0, second))
        for third in range(0x80, 0xC0):
            yield bytes((0xF0, second, third))
    for lead in (0xF1, 0xF2, 0xF3):
        yield bytes((lead,))
        for second in range(0x80, 0xC0):
            yield bytes((lead, second))
            for third in range(0x80, 0xC0):
                yield bytes((lead, second, third))
    yield b"\xf4"
    for second in range(0x80, 0x90):
        yield bytes((0xF4, second))
        for third in range(0x80, 0xC0):
            yield bytes((0xF4, second, third))


def cut_documents():
    """A document cut right after the lead, and mid-sequence."""
    docs = []
    for lead in range(0x80, 0x100):
        docs.append(b'"' + bytes((lead,)))
    for lead in range(0xE0, 0xF0):
        docs.append(b'"' + bytes((lead, 0x80)))
    for lead in range(0xF0, 0xF5):
        docs.append(b'"' + bytes((lead, 0x90, 0x80)))
    return docs


def cross_quote_bodies():
    for lead in range(0xC2, 0xF5):
        need = 2 if lead < 0xE0 else (3 if lead < 0xF0 else 4)
        yield bytes((lead,))
        for extra in range(1, need):
            yield bytes([lead] + [0x80] * extra)
    for lead in (0xF5, 0xF6, 0xFE, 0xFF):
        yield bytes((lead,))


NAMED_INVALID = (
    b"\xc0\x80",
    b"\xc1\xbf",
    b"\xe0\x80\x80",
    b"\xe0\x9f\xbf",
    b"\xf0\x80\x80\x80",
    b"\xf0\x8f\xbf\xbf",
    b"\xed\xa0\x80",
    b"\xed\xbf\xbf",
    b"\xf4\x90\x80\x80",
    b"\xf5\x80\x80\x80",
    b"\xff",
)


def named_invalid_bodies():
    yield from NAMED_INVALID
    for c in range(0x80, 0xC0):
        yield bytes((c,))


MIXED_BODIES = (
    b"\xc3\xa9\x80\xc3\xa9",  # valid, invalid, valid
    b"\xc3\xa9\xe0\x80\x80\xc3\xa9",
    b"\x80\\u0041",  # invalid byte, then an escape
    b"\\u0041\x80",
    b"\xef\xb7\x90",  # U+FDD0 raw
    b"\xef\xbf\xbe",  # U+FFFE raw
    b"\xef\xb7\x90\x80",  # noncharacter and an invalid byte
    b"\x80\xef\xbf\xbe",
    b"\xef\xbf\xbf",  # U+FFFF
    b"\xf4\x8f\xbf\xbf",  # U+10FFFF
    b"\xed\x9f\xbf",  # U+D7FF
    b"\xee\x80\x80",  # U+E000
)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--quick",
        action="store_true",
        help="skip the exhaustive three-byte sweep",
    )
    args = ap.parse_args()

    check_bodies("one-byte bodies", one_byte_bodies())
    check_bodies("two-byte bodies", two_byte_bodies())

    if args.quick:
        print("three-byte exhaustive (array envelope): skipped (--quick)")
    else:
        before = CHECKS[0]
        lead = b'["'
        tail = b'"]'
        for v in range(1 << 24):
            check(lead + v.to_bytes(3, "big") + tail)
        print(f"three-byte exhaustive (array envelope): {CHECKS[0] - before} checks")

    check_bodies("four-byte boundary classes", four_byte_bodies())
    check_bodies("truncated encodings", truncated_bodies())

    before = CHECKS[0]
    for doc in cut_documents():
        check(doc)
    print(f"documents cut after the lead: {CHECKS[0] - before} checks")

    check_bodies("cross-quote bodies", cross_quote_bodies())
    check_bodies("named invalid classes", named_invalid_bodies())
    check_bodies("mixed valid/invalid bodies", MIXED_BODIES)

    print(f"total checks: {CHECKS[0]}")
    print("utf8-differential: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
