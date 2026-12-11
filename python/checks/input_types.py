#!/usr/bin/env python3
"""Input-surface checks for `loads`.

`loads` accepts one complete UTF-8 JSON document as `bytes`, `bytearray`,
`memoryview` or `str`, and accepts nothing else.  Every accepted type produces
the same value as the `bytes` spelling; a refusal produces the same
`DecodeError`, reason and offset.  The `memoryview` branch borrows through the
buffer protocol, so its export is released before return on both the accepted
and refused paths.  `str` is encoded to UTF-8 with the interpreter's strict
codec, so a lone surrogate is an encoding error rather than a document refusal.

Accepted values are also compared with `json.loads` (bytes, bytearray and str
only; the standard library has no memoryview input) and, when importable, with
`orjson.loads` on all four types.

Run with the interpreter that installed the wheel:

    python checks/input_types.py
"""

from __future__ import annotations

import gc
import json
import sys

from zigolean_json import DecodeError, loads

try:
    import orjson
except ImportError:  # the differential arm is optional
    orjson = None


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


def outcome(obj):
    try:
        return ("ok", typed(loads(obj)))
    except Exception as exc:  # noqa: BLE001 - the outcome is the comparison
        return ("err", type(exc).__name__, str(exc))


def spellings(doc: bytes):
    """Every accepted input spelling of one document.

    A document that is not valid UTF-8 has no `str` spelling, so only the
    byte-oriented inputs are compared for it.
    """
    items = [
        ("bytes", doc),
        ("bytearray", bytearray(doc)),
        ("memoryview", memoryview(doc)),
    ]
    try:
        text = doc.decode()
    except UnicodeDecodeError:
        return tuple(items)
    items.append(("str", text))
    return tuple(items)


def check_acceptance() -> int:
    docs = [
        b"null",
        b"true",
        b"-12.5e-3",
        b'""',
        b'"caf\\u00e9 \\u2603 \\ud834\\udd1e"',
        b'{"a":[1,true,null],"b":{"c":"d"}}',
        b'{"a":1,"b":2,"a":3}',
        b"[" + b",".join(str(i).encode() for i in range(1000)) + b"]",
        ('"caf\u00e9 \u2603 \U0001d11e"').encode(),
    ]
    checked = 0
    for doc in docs:
        want = typed(json.loads(doc))
        base = typed(loads(doc))
        assert base == want, (doc, base, want)
        for label, obj in spellings(doc):
            got = typed(loads(obj))
            assert got == base, (label, doc, got, base)
            checked += 1
        if orjson is not None:
            orjson_value = typed(orjson.loads(doc))
            assert orjson_value == base, (doc, orjson_value, base)
            for label, obj in spellings(doc):
                assert typed(orjson.loads(obj)) == base, (label, doc)
                checked += 1
    return checked


def check_slices() -> int:
    doc = b'  {"a":[1,2,3],"b":"text"}  '
    want = json.loads(doc)
    checked = 0
    for label, obj in spellings(doc):
        sliced = obj[2:-2]
        assert loads(sliced) == want, (label, sliced)
        checked += 1
    # A strided view is non-contiguous and is refused as an input shape.
    for source in (b"abcdef", bytearray(b"abcdef")):
        strided = memoryview(source)[::2]
        try:
            loads(strided)
        except TypeError as exc:
            assert "C-contiguous" in str(exc), str(exc)
        else:
            raise AssertionError("non-contiguous view accepted")
        checked += 1
    # A str slice still encodes as UTF-8 when its characters are multibyte.
    text = '  "caf\u00e9"  '
    assert loads(text[2:-2]) == "caf\u00e9"
    return checked + 1


def check_buffer_shapes() -> int:
    import array

    checked = 0
    # A non-byte item size and a multi-dimensional contiguous shape are both
    # one C-contiguous byte span; the parser reads the bytes, not the items.
    doc = b"[1,2,3,4]   "
    assert len(doc) % 4 == 0
    items = array.array("I", doc)
    assert loads(memoryview(items)) == [1, 2, 3, 4]
    assert loads(memoryview(items).cast("B")) == [1, 2, 3, 4]
    assert loads(memoryview(doc).cast("B", (3, 4))) == [1, 2, 3, 4]
    checked += 3

    # A released view keeps the interpreter's own ValueError.
    released = memoryview(b"{}")
    released.release()
    try:
        loads(released)
    except ValueError as exc:
        assert str(exc) == "operation forbidden on released memoryview object", str(exc)
    else:
        raise AssertionError("released view accepted")
    checked += 1

    class B(bytes):
        pass

    class BA(bytearray):
        pass

    class S(str):
        pass

    want = {"a": 1}
    for obj in (B(b'{"a":1}'), BA(b'{"a":1}'), S('{"a":1}')):
        assert loads(obj) == want, type(obj)
        checked += 1
    return checked


def check_empty() -> int:
    checked = 0
    for label, obj in (
        ("bytes", b""),
        ("bytearray", bytearray()),
        ("memoryview", memoryview(b"")),
        ("str", ""),
    ):
        got = outcome(obj)
        assert got == ("err", DecodeError.__name__, "unexpected_byte at byte 0"), (label, got)
        checked += 1
    return checked


def check_large() -> int:
    body = b"a" * (2 * 1024 * 1024 - 2)
    doc = b'"' + body + b'"'
    want = body.decode()
    checked = 0
    for label, obj in spellings(doc):
        value = loads(obj)
        assert type(value) is str and value == want, (label, len(value))
        checked += 1
    # A document far past the bounded short-document builder.
    doc = b"[" + b",".join(b"%d" % i for i in range(20000)) + b"]"
    want = json.loads(doc)
    for label, obj in spellings(doc):
        assert loads(obj) == want, label
        checked += 1
    return checked


def check_mutation_and_lifetime() -> int:
    checked = 0
    # The buffer-protocol export is released before return, so the source
    # bytearray can be re-sized afterwards.  A live export would raise
    # BufferError from bytearray.extend.
    ba = bytearray(b'{"a":1}')
    view = memoryview(ba)
    before = sys.getrefcount(view)
    for _ in range(200):
        assert loads(view) == {"a": 1}
    gc.collect()
    assert sys.getrefcount(view) == before, (before, sys.getrefcount(view))
    del view
    checked += 2

    # Each call's temporary export is released before return, so the source
    # can be re-sized once the call is over.  A leaked export would keep the
    # temporary memoryview alive and make this extend raise.
    for _ in range(50):
        assert loads(memoryview(ba)) == {"a": 1}
    ba.extend(b" ")
    assert len(ba) == 8
    checked += 2

    # The same release runs on the refusal path.
    bad = bytearray(b'{"a":')
    for _ in range(200):
        try:
            loads(memoryview(bad))
        except DecodeError:
            pass
        else:
            raise AssertionError("truncated document accepted")
    bad.extend(b"1}")
    assert loads(memoryview(bad)) == {"a": 1}
    checked += 1

    # The bytes are read at call time: a later mutation is visible to the next
    # call and cannot affect a value already built.
    mutable = bytearray(b"1")
    first = loads(mutable)
    mutable[:] = b"2"
    second = loads(mutable)
    assert (first, second) == (1, 2), (first, second)
    mutable_view = memoryview(mutable)
    assert loads(mutable_view) == 2
    mutable_view[0:1] = b"3"
    assert loads(mutable_view) == 3
    checked += 3
    return checked


def check_error_surface() -> int:
    checked = 0
    for obj in (None, 1, 1.5, [], {}, object()):
        try:
            loads(obj)
        except TypeError as exc:
            assert str(exc) == "Input must be bytes, bytearray, memoryview, or str", (obj, str(exc))
        else:
            raise AssertionError((obj, "unsupported object accepted"))
        checked += 1

    try:
        loads(memoryview(bytearray(b"abcdef"))[::2])
    except TypeError as exc:
        assert str(exc) == "memoryview: underlying buffer is not C-contiguous", str(exc)
    else:
        raise AssertionError("non-contiguous memoryview accepted")
    checked += 1

    try:
        loads('"\ud800"')
    except UnicodeEncodeError as exc:
        assert "surrogates not allowed" in str(exc), str(exc)
    else:
        raise AssertionError("lone surrogate accepted")
    checked += 1

    try:
        loads(data=b"{}")
    except TypeError as exc:
        assert str(exc) == "loads() takes no keyword arguments", str(exc)
    else:
        raise AssertionError("keyword call accepted")
    checked += 1
    for args, given in (([], 0), (([b"1", b"2"], 2))):
        try:
            loads(*args)
        except TypeError as exc:
            assert str(exc) == f"function takes exactly 1 argument ({given} given)", (args, str(exc))
        else:
            raise AssertionError((args, "wrong arity accepted"))
        checked += 1
    return checked


def check_refusal_parity() -> int:
    docs = [
        b"",
        b"{",
        b"[1,]",
        b'{"a":',
        b'{"a":1} x',
        b"01",
        b'tru',
        b'"\x01"',
        b'"\xff"',
        b'"\\ud834"',
        b'"\\ufdd0"',
        b"\xef\xbb\xbf{}",
        b"[" * 1025 + b"0" + b"]" * 1025,
    ]
    checked = 0
    for doc in docs:
        want = outcome(doc)
        assert want[0] == "err" and want[1] == DecodeError.__name__, (doc, want)
        for label, obj in spellings(doc):
            got = outcome(obj)
            assert got == want, (label, doc, got, want)
            checked += 1
    # Every truncation of a valid document refuses alike across the spellings.
    doc = b'{"a":[1,true,null],"b":"caf\\u00e9"}'
    for cut in range(len(doc)):
        prefix = doc[:cut]
        want = outcome(prefix)
        assert want[0] == "err", (prefix, want)
        for label, obj in spellings(prefix):
            got = outcome(obj)
            assert got == want, (label, prefix, got, want)
            checked += 1
    return checked


def main() -> None:
    gc.disable()
    try:
        checked = (
            check_acceptance()
            + check_slices()
            + check_buffer_shapes()
            + check_empty()
            + check_large()
            + check_mutation_and_lifetime()
            + check_error_surface()
            + check_refusal_parity()
        )
    finally:
        gc.enable()
    print(
        f"input types: {checked} checks passed "
        f"(orjson {'available' if orjson is not None else 'unavailable'})"
    )


if __name__ == "__main__":
    main()
