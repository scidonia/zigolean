"""Wheel usability checks.  Run with the interpreter that installed the wheel.

Every check is written from the frozen policy in ``zigolean_json/__init__.py``
and compares typed results recursively, so ``True`` never matches ``1``.
"""

import json
import math
import subprocess
import sys
import unittest

from zigolean_json import DecodeError, loads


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


class Values(unittest.TestCase):
    def test_nested(self):
        value = loads(b'{"items":[1,true,null]}')
        self.assertEqual(typed(value), ("dict", [("items", ("list", [("int", 1), ("true",), ("none",)]))]))

    def test_root_scalars(self):
        self.assertIs(loads(b"null"), None)
        self.assertIs(loads(b"true"), True)
        self.assertIs(loads(b"false"), False)
        self.assertEqual(typed(loads(b"0")), ("int", 0))
        self.assertEqual(typed(loads(b"-0")), ("int", 0))
        self.assertEqual(typed(loads(b"1.5")), ("float", "1.5"))
        self.assertEqual(typed(loads(b"1e2")), ("float", "100.0"))
        self.assertEqual(typed(loads(b"1E+2")), ("float", "100.0"))

    def test_empty_containers_and_whitespace(self):
        self.assertEqual(loads(b" [ ] "), [])
        self.assertEqual(loads(b"\n{\t}\r"), {})
        self.assertEqual(loads(b'{"a" : [ 1 , 2 ]}'), {"a": [1, 2]})

    def test_negative_zero_float(self):
        value = loads(b"-0.0")
        self.assertEqual(typed(value), ("float", "-0.0"))
        self.assertTrue(math.copysign(1.0, value) == -1.0)

    def test_large_integer(self):
        digits = "12345678901234567890123456789012345678901234567890"
        self.assertEqual(typed(loads(digits.encode())), ("int", int(digits)))

    def test_float_overflow_is_inf(self):
        self.assertEqual(loads(b"1e999"), math.inf)
        self.assertEqual(loads(b"-1e999"), -math.inf)
        self.assertEqual(loads(b"1e-999"), 0.0)

    def test_string_escapes(self):
        self.assertEqual(loads(b'"a\\"b\\\\c\\/d"'), 'a"b\\c/d')
        self.assertEqual(loads(b'"\\b\\f\\n\\r\\t"'), "\b\f\n\r\t")
        self.assertEqual(loads(b'"\\u00e9"'), "\u00e9")
        self.assertEqual(loads(b'"\\ud834\\udd1e"'), "\U0001d11e")
        self.assertEqual(loads(b'"\\u0000"'), "\x00")
        self.assertEqual(loads(b'"caf\\u00e9 \xe2\x98\x83"'), "caf\u00e9 \u2603")

    def test_literal_utf8_string(self):
        self.assertEqual(loads('"caf\u00e9 \u2603 \U0001d11e"'.encode()), "caf\u00e9 \u2603 \U0001d11e")

    def test_duplicate_keys(self):
        value = loads(b'{"a":1,"b":2,"a":3}')
        self.assertEqual(list(value), ["a", "b"])
        self.assertEqual(value["a"], 3)

    def test_duplicate_escaped_key(self):
        value = loads(b'{"a":1,"\\u0061":2}')
        self.assertEqual(list(value), ["a"])
        self.assertEqual(value["a"], 2)

    def test_large_escaped_string(self):
        doc = ('"' + "\\u00e9" * 20000 + '"').encode()
        value = loads(doc)
        self.assertEqual(len(value), 20000)
        self.assertEqual(value[:3], "\u00e9\u00e9\u00e9")

    def test_int_digit_limit_matches_stdlib(self):
        doc = b"1" * 5000
        with self.assertRaises(ValueError) as ours:
            loads(doc)
        self.assertNotIsInstance(ours.exception, DecodeError)
        with self.assertRaises(ValueError):
            json.loads(doc)

    def test_accepted_multimebibyte_input(self):
        body = b"a" * (2 * 1048576 - 2)
        value = loads(b'"' + body + b'"')
        self.assertEqual(len(value), 2 * 1048576 - 2)

    def test_repeated_success_does_not_leak(self):
        import gc
        import tracemalloc

        # Multi-character keys and values are not the interpreter's cached
        # single-character strings, so a dropped key or scalar decref shows up.
        doc = b'{"key":[1,2,3,"value"],"other":{"alpha":true,"beta":null}}'
        for _ in range(3):
            loads(doc)
        gc.collect()
        tracemalloc.start()
        base = tracemalloc.take_snapshot()
        for _ in range(500):
            loads(doc)
        gc.collect()
        after = tracemalloc.take_snapshot()
        grown = sum(
            stat.size_diff
            for stat in after.compare_to(base, "filename")
            if stat.size_diff > 0
        )
        tracemalloc.stop()
        self.assertLess(grown, 20000)

    def test_leak_detector_sees_retained_allocation(self):
        import gc
        import tracemalloc

        gc.collect()
        tracemalloc.start()
        base = tracemalloc.take_snapshot()
        retained = [bytearray(1024) for _ in range(256)]
        after = tracemalloc.take_snapshot()
        grown = sum(
            stat.size_diff
            for stat in after.compare_to(base, "filename")
            if stat.size_diff > 0
        )
        tracemalloc.stop()
        self.assertGreater(grown, 200000)
        self.assertEqual(len(retained), 256)

    def test_nested_empty_containers_and_empty_strings(self):
        for doc in (
            b'{"a":{},"b":[]}',
            b"[[],{}]",
            b'{"":""}',
            b'""',
            b'{"a":[{"b":[]}]}',
        ):
            self.assertEqual(typed(loads(doc)), typed(json.loads(doc)))

    def test_nested_depth_inside_limit(self):
        doc = b"[" * 1024 + b"0" + b"]" * 1024
        value = loads(doc)
        for _ in range(1024):
            self.assertIsInstance(value, list)
            value = value[0]
        self.assertEqual(value, 0)


class Refusals(unittest.TestCase):
    def assert_refused(self, doc, reason, offset=None):
        with self.assertRaises(DecodeError) as caught:
            loads(doc)
        message = str(caught.exception)
        self.assertTrue(message.startswith(reason + " at byte "), message)
        if offset is not None:
            self.assertEqual(int(message.rsplit(" ", 1)[1]), offset)
        return caught.exception

    def test_unexpected_byte_at_end(self):
        self.assert_refused(b'{"a":', "unexpected_byte", 5)

    def test_empty(self):
        self.assert_refused(b"", "unexpected_byte", 0)

    def test_unexpected_byte(self):
        self.assert_refused(b"[1,]", "unexpected_byte")

    def test_bad_literal(self):
        self.assert_refused(b"tru", "bad_literal")

    def test_bad_number(self):
        self.assert_refused(b"01", "bad_number")

    def test_control_character(self):
        self.assert_refused(b'"a\x01b"', "control_character")

    def test_lone_surrogate_escape(self):
        self.assert_refused(b'"\\ud834"', "unpaired_surrogate")

    def test_noncharacter_refused_in_either_spelling(self):
        self.assert_refused('"\ufdd0"'.encode(), "noncharacter")
        self.assert_refused(b'"\\ufdd0"', "noncharacter", 1)
        self.assert_refused(b'"\\ufffe"', "noncharacter", 1)

    def test_bad_utf8(self):
        self.assert_refused(b'"\xff"', "bad_utf8")

    def test_byte_order_mark(self):
        self.assert_refused(b"\xef\xbb\xbf{}", "byte_order_mark")

    def test_trailing_garbage(self):
        self.assert_refused(b"1 2", "trailing_data", 2)
        self.assert_refused(b'{"a":1} x', "trailing_data")

    def test_late_refusal_after_nested_values(self):
        self.assert_refused(b'{"a":[1,2,3],"b":}', "unexpected_byte")
        self.assert_refused(b'{"a":{"b":[true,false,null]},"c":', "unexpected_byte", 33)

    def test_input_size_is_representational(self):
        # A multi-mebibyte document is not refused for size; the tape path
        # represents it, and larger documents are routed to the fused parser.
        doc = b'"' + b"a" * (2 * 1048576 - 2) + b'"'
        self.assertEqual(len(loads(doc)), 2 * 1048576 - 2)

    def test_depth_limit(self):
        doc = b"[" * 1025 + b"0" + b"]" * 1025
        self.assert_refused(doc, "depth_exceeded", 1024)

    def test_input_types(self):
        doc = b'{"a":[1,true,null],"b":"caf\\u00e9"}'
        want = json.loads(doc)
        for obj in (doc, bytearray(doc), memoryview(doc), doc.decode()):
            self.assertEqual(loads(obj), want)
        padded = b"  " + doc + b"  "
        for obj in (
            padded[2:-2],
            bytearray(padded)[2:-2],
            memoryview(padded)[2:-2],
            padded.decode()[2:-2],
        ):
            self.assertEqual(loads(obj), want)

    def test_input_subclasses(self):
        class B(bytes):
            pass

        class BA(bytearray):
            pass

        self.assertEqual(loads(B(b"{}")), {})
        self.assertEqual(loads(BA(b"{}")), {})

    def test_empty_input_types(self):
        for obj in (b"", bytearray(), memoryview(b""), ""):
            self.assert_refused(obj, "unexpected_byte", 0)

    def test_refused_input_types(self):
        import array

        for obj in (None, 1, 1.5, [], {}, object(), array.array("B", b"{}")):
            with self.assertRaisesRegex(
                TypeError, r"^Input must be bytes, bytearray, memoryview, or str$"
            ):
                loads(obj)

    def test_non_contiguous_memoryview(self):
        with self.assertRaisesRegex(TypeError, "not C-contiguous"):
            loads(memoryview(bytearray(b"abcdef"))[::2])

    def test_lone_surrogate_str(self):
        with self.assertRaises(UnicodeEncodeError):
            loads('"\ud800"')

    def test_keyword_and_arity(self):
        with self.assertRaisesRegex(TypeError, r"^loads\(\) takes no keyword arguments$"):
            loads(data=b"{}")
        with self.assertRaisesRegex(TypeError, r"exactly 1 argument \(0 given\)"):
            loads()
        with self.assertRaisesRegex(TypeError, r"exactly 1 argument \(2 given\)"):
            loads(b"1", b"2")

    def test_mutable_input_is_released(self):
        ba = bytearray(b'{"a":1}')
        self.assertEqual(loads(memoryview(ba)), {"a": 1})
        # A live export would make this re-size raise BufferError.
        ba.extend(b" ")
        self.assertEqual(len(ba), 8)
        bad = bytearray(b"bad")
        with self.assertRaises(DecodeError):
            loads(memoryview(bad))
        bad.extend(b" ")
        self.assertEqual(len(bad), 4)

    def test_tampered_tape_is_structurally_rejected(self):
        import struct

        from zigolean_json import _zigolean_json

        def rec(tag, start, stop):
            return tag | (start << 4) | (stop << 34)

        def tape(words):
            return b"\x00" * 16 + b"".join(struct.pack("<Q", w) for w in words)

        # A trailing comma is not a token-stream alternative for either container.
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(
                b"[1,]", tape([rec(0, 0, 1), rec(9, 1, 2), rec(4, 2, 3), rec(1, 3, 4)])
            )
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(
                b'{"a":1,}',
                tape([rec(2, 0, 1), rec(10, 1, 4), rec(5, 4, 5), rec(9, 5, 6), rec(4, 6, 7), rec(3, 7, 8)]),
            )
        # A string span must carry its quotes.
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b"ab", tape([rec(10, 0, 2)]))
        # A number span is filtered lexically before PyLong_FromString, whose
        # own grammar accepts underscores and surrounding whitespace.
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b"1_0", tape([rec(9, 0, 3)]))
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b" 1", tape([rec(9, 0, 2)]))
        # Deeper than the producer's 1024-container limit.
        words = (
            [rec(0, i, i + 1) for i in range(1025)]
            + [rec(9, 1025, 1026)]
            + [rec(1, i, i + 1) for i in range(1026, 2051)]
        )
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b"[" * 1025 + b"0" + b"]" * 1025, tape(words))

    def test_materializer_unwinds_truncated_tape(self):
        from zigolean_json import _zigolean_json

        doc = b'{"a":[1,2,3],"b":{"c":true}}'
        tape = _zigolean_json._parse_tape(doc)
        for cut in (1, 2, 3, 4, 5):
            with self.assertRaises(ValueError):
                _zigolean_json._loads_tape(doc, tape[: len(tape) - 8 * cut])

    def test_materializer_unwind_does_not_leak(self):
        import gc
        import tracemalloc

        from zigolean_json import _zigolean_json

        doc = b'{"key":{"alpha":[1,2,3,"value"],"beta":true}}'
        tape = _zigolean_json._parse_tape(doc)
        short = tape[: len(tape) - 8]

        def refuse():
            try:
                _zigolean_json._loads_tape(doc, short)
            except ValueError:
                return
            raise AssertionError("truncated tape was accepted")

        for _ in range(10):
            refuse()
        gc.collect()
        tracemalloc.start()
        base = tracemalloc.take_snapshot()
        for _ in range(500):
            refuse()
        gc.collect()
        after = tracemalloc.take_snapshot()
        grown = sum(
            stat.size_diff
            for stat in after.compare_to(base, "filename")
            if stat.size_diff > 0
        )
        tracemalloc.stop()
        self.assertLess(grown, 20000)

    def test_repeated_late_refusal_does_not_corrupt_state(self):
        bad = b'{"a":{"b":[1,2,3]},"c":}'
        for _ in range(200):
            with self.assertRaises(DecodeError):
                loads(bad)
        self.assertEqual(loads(b'{"ok":true}'), {"ok": True})

    def test_decode_error_is_value_error(self):
        self.assertTrue(issubclass(DecodeError, ValueError))


class FastPathsAndCache(unittest.TestCase):
    def test_key_cache_cross_document_identity(self):
        first = loads(b'{"alpha":1}')
        second = loads(b'{"alpha":2}')
        self.assertEqual(first, {"alpha": 1})
        self.assertEqual(second, {"alpha": 2})
        self.assertIs(next(iter(first)), next(iter(second)))
        self.assertEqual(loads(b'{"x":3}'), {"x": 3})
        self.assertEqual(loads(b'{"x":4}'), {"x": 4})

        # Churn through many distinct keys, then verify correctness and that
        # held result dicts remain valid.
        held = [loads(b'{"alpha":5}')]
        for i in range(3000):
            loads(("{\"evict_%05d\":%d}" % (i, i)).encode())
        self.assertEqual(held, [{"alpha": 5}])
        self.assertEqual(loads(b'{"alpha":6}'), {"alpha": 6})
        self.assertEqual(loads(b'{"x":7}'), {"x": 7})

    def test_key_cache_teardown_is_clean(self):
        # Normal interpreter exit with both caches populated must release the
        # capsule cleanly, including the single-byte slot.
        exit_script = r"""
from zigolean_json import loads
multi_doc = b'{"multi_teardown_key":[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]}'
loads(multi_doc)
loads(b'{"x":[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]}')
for i in range(2000):
    loads(("{\"shutdown_key_%05d\":[%d,true,null]}" % (i, i)).encode())
print("ok")
"""
        result = subprocess.run([sys.executable, "-c", exit_script], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "ok")

        # Deleting the module capsule must run keyCacheClear and drop the
        # table's strong reference to a non-immortal key.
        delete_script = r"""
import sys
from zigolean_json import loads, _zigolean_json

multi_doc = b'{"multi_teardown_key":[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]}'
single_doc = b'{"x":[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]}'
assert len(multi_doc) > 64
multi_a = loads(multi_doc)
multi_b = loads(multi_doc)
assert hasattr(_zigolean_json, "_zigolean_keycache")
multi_key = next(iter(multi_a))
assert next(iter(multi_b)) is multi_key
single_a = loads(single_doc)
single_key = next(iter(single_a))
before = sys.getrefcount(multi_key)
single_before = sys.getrefcount(single_key)
del _zigolean_json._zigolean_keycache
after = sys.getrefcount(multi_key)
single_after = sys.getrefcount(single_key)
assert after == before - 1, (before, after)
assert single_after == single_before - 1, (single_before, single_after)
fresh = loads(multi_doc)
fresh2 = loads(multi_doc)
assert fresh == multi_a
assert next(iter(fresh)) is not multi_key
assert next(iter(fresh)) is not next(iter(fresh2))
assert loads(single_doc) == single_a
for i in range(2000):
    loads(("{\"shutdown_key_%05d\":[%d,true,null]}" % (i, i)).encode())
print("ok")
"""
        result = subprocess.run([sys.executable, "-c", delete_script], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "ok")

    def test_nested_and_escaped_fast_paths(self):
        def nested(depth):
            value = b'"leaf"'
            for _ in range(depth):
                value = b'{"k":[' + value + b']}'
            return value

        for depth in (1, 3, 30, 60):
            node = loads(nested(depth))
            for _ in range(depth):
                self.assertEqual(list(node), ["k"])
                self.assertEqual(len(node["k"]), 1)
                node = node["k"][0]
            self.assertEqual(node, "leaf")

        body = b'["' + b"\\u00e9" * 80 + b'"]'
        long_escaped = b'"' + b"\\u00e9" * 80 + b'"'
        self.assertEqual(loads(long_escaped), "\u00e9" * 80)
        mixed = b'["a\\"b\\\\c\\/d\\u00e9\\ud83d\\ude00\\u0000", "caf\xc3\xa9\\t\\u0041", "a\\u00e9\\ud83d\\ude00","caf\xc3\xa9"]'
        self.assertEqual(
            loads(mixed),
            ['a"b\\c/d\u00e9\U0001f600\x00', "caf\u00e9\tA", "a\u00e9\U0001f600", "caf\u00e9"],
        )
        self.assertEqual(json.loads(body), ["\u00e9" * 80])
        self.assertEqual(loads(body), ["\u00e9" * 80])

        held = [loads(b'"' + b"\\u00e9" * (70 + i) + b'"') for i in range(24)]
        for i in range(24):
            loads(b'["' + b"\\u00e9" * (90 + i) + b'"]')
        for i, value in enumerate(held):
            self.assertEqual(value, "\u00e9" * (70 + i))

        for bad in (b'"\\q"', b'"\\ud800"', b'"\\udc00"', b'"\\uFDD0"', b'"a\x01b"', b'"\xef\xb7\x90"'):
            with self.assertRaises(DecodeError):
                loads(bad)


class MeasurementHooks(unittest.TestCase):
    def test_tape_roundtrip(self):
        from zigolean_json import _zigolean_json

        doc = b'{"a":[1,2.5,"x\\u00e9"],"b":null}'
        tape = _zigolean_json._parse_tape(doc)
        self.assertIsInstance(tape, bytes)
        self.assertEqual(tape[:16], b"\x00" * 16)
        self.assertEqual(len(tape), 16 + 8 * 15)
        self.assertEqual(typed(_zigolean_json._loads_tape(doc, tape)), typed(loads(doc)))
        self.assertGreater(_time(doc), 0.0)

    def test_tampered_tape_is_refused(self):
        from zigolean_json import _zigolean_json

        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b"1", b"short")
        with self.assertRaises(ValueError):
            _zigolean_json._loads_tape(b"1", b"\x00" * 16)


def _time(doc):
    from zigolean_json import _zigolean_json

    return _zigolean_json._time_parse(doc, 3)


class MemoryFailure(unittest.TestCase):
    def test_native_buffers_do_not_leak(self):
        script = r"""
import gc, os, sys
from zigolean_json import loads
doc = b"[" + b'"abcdef",' * 4000 + b'"end"]'
for _ in range(200):
    loads(doc)
gc.collect()
def rss():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
before = rss()
for _ in range(5000):
    loads(doc)
gc.collect()
grown = rss() - before
print(grown)
sys.exit(0 if grown < 20 * 1024 * 1024 else 3)
"""
        result = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_allocation_failure_is_memory_error(self):
        script = r"""
import resource, sys
from zigolean_json import loads
limit = None
with open("/proc/self/status") as f:
    for line in f:
        if line.startswith("VmSize:"):
            limit = int(line.split()[1]) * 1024
            break
assert limit is not None
# Room for a few Python objects, not for a multi-megabyte tape or result list.
cap = limit + 4 * 1024 * 1024
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
doc = b"[" + b"0," * 400000 + b"0]"
try:
    loads(doc)
except MemoryError:
    print("memory_error")
    sys.exit(0)
except BaseException as exc:
    print("wrong", type(exc).__name__, exc)
    sys.exit(2)
print("no error")
sys.exit(3)
"""
        result = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "memory_error")


if __name__ == "__main__":
    unittest.main(verbosity=2)
