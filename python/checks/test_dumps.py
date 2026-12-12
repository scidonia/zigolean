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
        flags = {
            "OPT_INDENT_2": 1,
            "OPT_NON_STR_KEYS": 4,
            "OPT_SORT_KEYS": 32,
            "OPT_STRICT_INTEGER": 64,
            "OPT_APPEND_NEWLINE": 1024,
        }
        for name, value in flags.items():
            self.assertIn(name, zigolean_json.__all__)
            self.assertEqual(getattr(zigolean_json, name), value)
            self.assertEqual(
                getattr(zigolean_json._zigolean_json, name), value, name
            )

    def test_arity_keywords(self):
        cases = [
            (lambda: dumps(), "dumps() missing 1 required positional argument: 'obj'"),
            (
                lambda: dumps(obj=None),
                "dumps() got an unexpected keyword argument 'obj'",
            ),
            (
                lambda: dumps(None, extra=1),
                "dumps() got an unexpected keyword argument 'extra'",
            ),
            (
                lambda: dumps(1, 0, 1),
                "dumps() takes from 1 to 2 positional arguments but 3 were given",
            ),
            (
                lambda: dumps(1, 0, option=0),
                "dumps() got multiple values for argument 'option'",
            ),
            (lambda: dumps(1, option="x"), "Invalid opts"),
            (lambda: dumps(1, option=True), "Invalid opts"),
            (lambda: dumps(1, option=-1), "Invalid opts"),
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

    def assert_refused(self, exc_type, value, message, option=0):
        with self.assertRaises(exc_type) as caught:
            dumps(value, option=option)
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

    def test_options_default_bytes(self):
        values = [
            [1, True, None],
            {"b": 1, "a": [2.5, "x"]},
            (1, (2, 3)),
            {"é": "☃"},
            list(range(100)),
        ]
        for value in values:
            expected = dumps(value)
            self.assertEqual(dumps(value, option=0), expected)
            self.assertEqual(dumps(value, 0), expected)
            self.assertEqual(dumps(value, option=None), expected)
        self.assertEqual(
            dumps("x", option=zigolean_json.OPT_APPEND_NEWLINE), b'"x"\n'
        )
        # A bit this build does not implement is accepted and ignored.
        self.assertEqual(dumps([1], option=1 << 30), b"[1]")

    def test_indent(self):
        I = zigolean_json.OPT_INDENT_2
        self.assertEqual(dumps([], option=I), b"[]")
        self.assertEqual(dumps({}, option=I), b"{}")
        self.assertEqual(dumps(1, option=I), b"1")
        self.assertEqual(dumps([1, 2], option=I), b"[\n  1,\n  2\n]")
        self.assertEqual(dumps((1,), option=I), b"[\n  1\n]")
        self.assertEqual(
            dumps({"a": [1, {"b": 2}], "c": {}}, option=I),
            b'{\n  "a": [\n    1,\n    {\n      "b": 2\n    }\n  ],\n  "c": {}\n}',
        )
        self.assertEqual(
            dumps([[[1]]], option=I),
            b"[\n  [\n    [\n      1\n    ]\n  ]\n]",
        )
        self.assertEqual(
            dumps({"a": 1}, option=I | zigolean_json.OPT_APPEND_NEWLINE),
            b'{\n  "a": 1\n}\n',
        )

    def test_sort_keys(self):
        S = zigolean_json.OPT_SORT_KEYS
        self.assertEqual(
            dumps({"b": 1, "a": 2, "aa": 3, "A": 4, "é": 5}, option=S),
            b'{"A":4,"a":2,"aa":3,"b":1,"\xc3\xa9":5}',
        )
        self.assertEqual(
            dumps({"b": [1, 2], "a": {"z": 1, "y": 2}}, option=S),
            b'{"a":{"y":2,"z":1},"b":[1,2]}',
        )
        self.assertEqual(dumps({}, option=S), b"{}")
        self.assertEqual(
            dumps(
                {2: "a", "10": "b", 1: "c"},
                option=S | zigolean_json.OPT_NON_STR_KEYS,
            ),
            b'{"1":"c","10":"b","2":"a"}',
        )
        # A str key sorts by its value bytes, not by its escaped spelling.
        self.assertEqual(
            dumps({"\u0001": 1, "!": 2}, option=S), b'{"\\u0001":1,"!":2}'
        )
        # Two keys that serialize alike keep insertion order.
        self.assertEqual(
            dumps({1.5: 1, "1.5": 2}, option=S | zigolean_json.OPT_NON_STR_KEYS),
            b'{"1.5":1,"1.5":2}',
        )
        d = {"a": 1, "b": 2}
        del d["a"]
        d["c"] = 3
        self.assertEqual(dumps(d, option=S), b'{"b":2,"c":3}')
        class Holder:
            pass
        holder = Holder()
        holder.x = 1
        self.assertEqual(dumps(holder.__dict__, option=S), b'{"x":1}')

    def test_non_str_keys(self):
        N = zigolean_json.OPT_NON_STR_KEYS
        self.assertEqual(
            dumps({1: 2, -3: 4, 0: 5}, option=N), b'{"1":2,"-3":4,"0":5}'
        )
        self.assertEqual(
            dumps({True: 1, False: 2, None: 3}, option=N),
            b'{"true":1,"false":2,"null":3}',
        )
        self.assertEqual(
            dumps({1.5: 1, 1.0: 2, -0.0: 3, 1e300: 4, 1e-5: 5, 1e20: 6}, option=N),
            b'{"1.5":1,"1.0":2,"-0.0":3,"1e+300":4,"0.00001":5,"1e+20":6}',
        )
        for value in (float("nan"), float("inf"), float("-inf")):
            self.assertEqual(dumps({value: 1}, option=N), b'{"null":1}')
        self.assertEqual(
            dumps(
                {2**64 - 1: 1, -(2**63): 2},
                option=N,
            ),
            b'{"18446744073709551615":1,"-9223372036854775808":2}',
        )
        self.assertEqual(
            dumps({2**63: 1}, option=N), b'{"9223372036854775808":1}'
        )
        self.assert_refused(
            TypeError,
            {2**64: 1},
            "Dict integer key must be within 64-bit range",
            option=N,
        )
        self.assert_refused(
            TypeError,
            {-(2**63) - 1: 1},
            "Dict integer key must be within 64-bit range",
            option=N,
        )
        self.assert_refused(
            TypeError,
            {(1, 2): 3},
            "Dict key must be a type serializable with OPT_NON_STR_KEYS",
            option=N,
        )
        self.assert_refused(
            TypeError, {b"x": 1},
            "Dict key must be a type serializable with OPT_NON_STR_KEYS",
            option=N,
        )
        self.assert_refused(TypeError, {1: 2}, "Dict keys must be str, not int")
        # OPT_STRICT_INTEGER never applies to a key.
        self.assertEqual(
            dumps({2**53: 1}, option=N | zigolean_json.OPT_STRICT_INTEGER),
            b'{"9007199254740992":1}',
        )

    def test_strict_integer(self):
        T = zigolean_json.OPT_STRICT_INTEGER
        self.assertEqual(dumps(2**53 - 1, option=T), b"9007199254740991")
        self.assertEqual(dumps(-(2**53) + 1, option=T), b"-9007199254740991")
        for value in (2**53, -(2**53), 10**100):
            self.assert_refused(
                TypeError, value, "Integer exceeds 53-bit range", option=T
            )
        self.assert_refused(
            TypeError, [2**53], "Integer exceeds 53-bit range", option=T
        )
        self.assert_refused(
            TypeError, {"k": -(2**53)}, "Integer exceeds 53-bit range", option=T
        )
        # The default keeps the arbitrary-size integer surface.
        self.assertEqual(dumps(10**100), str(10**100).encode())

    def test_option_combinations(self):
        value = {"z": [1, 2], "a": {"y": 1, "x": 2}}
        I = zigolean_json.OPT_INDENT_2
        S = zigolean_json.OPT_SORT_KEYS
        A = zigolean_json.OPT_APPEND_NEWLINE
        self.assertEqual(
            dumps(value, option=I | S),
            b'{\n  "a": {\n    "x": 2,\n    "y": 1\n  },\n  "z": [\n    1,\n    2\n  ]\n}',
        )
        self.assertEqual(
            dumps(value, option=I | S | A),
            b'{\n  "a": {\n    "x": 2,\n    "y": 1\n  },\n  "z": [\n    1,\n    2\n  ]\n}\n',
        )
        combined = (
            zigolean_json.OPT_NON_STR_KEYS
            | I
            | S
            | A
        )
        self.assertEqual(
            dumps({2: "a", True: [1, 2], None: {}}, option=combined),
            b'{\n  "2": "a",\n  "null": {},\n  "true": [\n    1,\n    2\n  ]\n}\n',
        )
        expected = {"z": [1, 2], "a": {"x": 2, "y": 1}}
        for option in (0, I, S, A, I | S, I | A, S | A, I | S | A):
            self.assertEqual(json.loads(dumps(value, option=option)), expected)
        nonstr = {(1, 2): "tuple", 3: "int"}
        self.assert_refused(
            TypeError,
            nonstr,
            "Dict key must be a type serializable with OPT_NON_STR_KEYS",
            option=combined,
        )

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
option_payload = {"z": [big], "a": [1, 2]}
nonstr_payload = {index: big for index in range(16)}
strict_payload = [big, 2**60]
for _ in range(500):
    dumps(success_payload)
    dumps(option_payload, option=1 | 32)
    dumps(nonstr_payload, option=4 | 32)
gc.collect()
def rss():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
before = rss()
for _ in range(3000):
    dumps(success_payload)
    dumps(option_payload, option=1 | 32 | 1024)
    dumps(nonstr_payload, option=4 | 32 | 1)
failure_payload = [big, object()]
for _ in range(3000):
    try:
        dumps(failure_payload)
    except TypeError:
        pass
    else:
        print("unsupported object accepted")
        sys.exit(2)
    try:
        dumps(strict_payload, option=64)
    except TypeError:
        pass
    else:
        print("strict integer accepted")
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
