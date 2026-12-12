"""Behavior contract for ``zigolean_json.dumps``.

Run with the interpreter that installed the wheel, from ``python/``::

    python checks/test_dumps.py

Every case names the public callable: one Python call with one positional
value is the whole boundary.  No fixture, no network, no clock.  The single
subprocess is the leak probe, which runs this interpreter again and reads its
own ``/proc/self/statm``.
"""

import json
import math
import subprocess
import sys
import unittest

import zigolean_json
from zigolean_json import dumps


class DumpsContract(unittest.TestCase):
    def test_api_surface(self):
        self.assertTrue(callable(dumps))
        self.assertIs(dumps, zigolean_json._zigolean_json.dumps)
        self.assertIn("dumps", zigolean_json.__all__)
        self.assertIs(type(dumps(None)), bytes)

    def test_arity_keywords(self):
        cases = [
            (lambda: dumps(), "function takes exactly 1 argument (0 given)"),
            (lambda: dumps(1, 2), "function takes exactly 1 argument (2 given)"),
            (lambda: dumps(obj=None), "dumps() takes no keyword arguments"),
            (lambda: dumps(None, extra=1), "dumps() takes no keyword arguments"),
        ]
        for call, expected in cases:
            with self.assertRaises(TypeError) as caught:
                call()
            self.assertIs(type(caught.exception), TypeError)
            self.assertEqual(str(caught.exception), expected)

    def test_scalars(self):
        self.assertEqual(dumps(None), b"null")
        self.assertEqual(dumps(True), b"true")
        self.assertEqual(dumps(False), b"false")
        self.assertEqual(dumps(0), b"0")
        self.assertEqual(dumps(-7), b"-7")
        for value in (10**100, -(10**100)):
            self.assertEqual(dumps(value), str(value).encode("ascii"))

    def test_int_digit_limit(self):
        previous = sys.get_int_max_str_digits()
        sys.set_int_max_str_digits(640)
        try:
            with self.assertRaises(ValueError) as caught:
                dumps(10**5000)
            self.assertIs(type(caught.exception), ValueError)
            self.assertEqual(dumps(1), b"1")
        finally:
            sys.set_int_max_str_digits(previous)

    def test_float_token(self):
        for value in (1.5, -0.0, 1e300):
            out = dumps(value)
            self.assertIs(type(out), bytes)
            decoded = json.loads(out)
            self.assertIs(type(decoded), float, out)
            self.assertEqual(decoded, value, out)
            self.assertEqual(
                math.copysign(1.0, decoded), math.copysign(1.0, value), out
            )
            self.assertEqual(out, out.strip(), out)

    def test_strings(self):
        self.assertEqual(dumps(""), b'""')
        self.assertEqual(
            dumps('a"b\\c\n\t\x01é☃'),
            b'"a\\"b\\\\c\\n\\t\\u0001' + "é☃".encode() + b'"',
        )
        self.assertEqual(dumps("\b\f\n\r\t"), b'"\\b\\f\\n\\r\\t"')

    def test_containers(self):
        self.assertEqual(dumps([]), b"[]")
        self.assertEqual(dumps(()), b"[]")
        self.assertEqual(dumps({}), b"{}")
        self.assertEqual(dumps([1, True, None]), b"[1,true,null]")
        self.assertEqual(dumps(("a", 2)), b'["a",2]')
        self.assertEqual(dumps({"a": 1, "b": [2, 3]}), b'{"a":1,"b":[2,3]}')
        self.assertEqual(dumps({"k": [None, False, 3]}), b'{"k":[null,false,3]}')
        self.assertEqual(dumps({"é": "☃"}), '{"é":"☃"}'.encode())
        # A deleted slot leaves a null-value entry in the combined table.
        d = {"a": 1, "b": 2}
        del d["a"]
        d["c"] = 3
        self.assertEqual(dumps(d), b'{"b":2,"c":3}')
        # An instance __dict__ may still share its keys (a split table).
        class Holder:
            pass
        holder = Holder()
        holder.x = 1
        self.assertEqual(dumps(holder.__dict__), b'{"x":1}')
        # A string longer than the inline span exercises the cursor's growth.
        long_escaped = "abé" * 300 + "\n\"\\"
        self.assertEqual(json.loads(dumps([long_escaped])), [long_escaped])

    def assert_refused(self, exc_type, value, message):
        with self.assertRaises(exc_type) as caught:
            dumps(value)
        self.assertIs(type(caught.exception), exc_type)
        self.assertEqual(str(caught.exception), message)

    def test_refusals(self):
        self.assert_refused(
            TypeError, object(), "Object of type object is not JSON serializable"
        )
        self.assert_refused(
            TypeError, set(), "Object of type set is not JSON serializable"
        )
        self.assert_refused(TypeError, {1: 2}, "Dict keys must be str, not int")
        self.assert_refused(
            TypeError, {"a": 1, None: 2}, "Dict keys must be str, not NoneType"
        )
        a = []
        a.append(a)
        self.assert_refused(ValueError, a, "Circular reference detected")
        d = {}
        d["x"] = d
        self.assert_refused(ValueError, d, "Circular reference detected")
        for value in (math.inf, -math.inf, math.nan):
            self.assert_refused(
                ValueError,
                value,
                "Out of range float values are not JSON compliant",
            )
        # A container element and a dict value take the cursor path, which must
        # refuse exactly like a top-level scalar.
        for value in ([math.inf], (1.0, math.nan), {"k": -math.inf}):
            self.assert_refused(
                ValueError,
                value,
                "Out of range float values are not JSON compliant",
            )
        x = [1]
        self.assertEqual(dumps([x, x]), b"[[1],[1]]")

    def test_depth(self):
        node = 0
        for _ in range(1024):
            node = [node]
        self.assertEqual(dumps(node), b"[" * 1024 + b"0" + b"]" * 1024)
        node = [node]
        with self.assertRaises(ValueError) as caught:
            dumps(node)
        self.assertIs(type(caught.exception), ValueError)
        self.assertEqual(str(caught.exception), "Nesting depth exceeds 1024")

    def test_no_leak(self):
        script = r"""
import gc, os, sys
from zigolean_json import dumps
big = "x" * 8192
success_payload = [big]
for _ in range(500):
    dumps(success_payload)
gc.collect()
def rss():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
before = rss()
for _ in range(5000):
    dumps(success_payload)
failure_payload = [big, object()]
for _ in range(5000):
    try:
        dumps(failure_payload)
    except TypeError:
        pass
    else:
        print("unsupported object accepted")
        sys.exit(2)
gc.collect()
grown = rss() - before
print(grown)
sys.exit(0 if grown < 20 * 1024 * 1024 else 3)
"""
        result = subprocess.run(
            [sys.executable, "-c", script], capture_output=True, text=True
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
