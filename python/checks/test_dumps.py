"""Behavior contract for ``zigolean_json.dumps``.

Run with the interpreter that installed the wheel, from ``python/``::

    python checks/test_dumps.py

Every case names the public callable: one ``dumps`` call with the value and
the optional ``default``/``option`` arguments is the whole boundary.  No
fixture, no network, no clock.  The single subprocess is the leak probe, which
runs this interpreter again and reads its own ``/proc/self/statm``.
"""

import datetime
import enum
import json
import math
import subprocess
import sys
import unittest
import uuid
from dataclasses import dataclass, field

import zigolean_json
from zigolean_json import dumps, OPT_INDENT_2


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
                lambda: dumps(1, 0, 1, 0),
                "dumps() takes from 1 to 3 positional arguments but 4 were given",
            ),
            (
                lambda: dumps(1, None, 0, option=0),
                "dumps() got multiple values for argument 'option'",
            ),
            (
                lambda: dumps(1, None, default=lambda value: 1),
                "dumps() got multiple values for argument 'default'",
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

    def assert_refused(self, exc_type, value, message, option=0, default=None):
        with self.assertRaises(exc_type) as caught:
            dumps(value, default, option=option)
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
            self.assertEqual(dumps(value, None, 0), expected)
            self.assertEqual(dumps(value, option=None), expected)
        # A non-callable `default` in the middle position is ignored.
        self.assertEqual(dumps(1, 0, 0), b"1")
        self.assertEqual(dumps(1, None, 0), b"1")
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

    def test_default(self):
        class Thing:
            def __init__(self, name):
                self.name = name

        def describe(value):
            return {"kind": type(value).__name__}

        self.assertEqual(
            dumps(Thing("a"), default=describe),
            b'{"kind":"Thing"}',
        )
        self.assertEqual(
            dumps([Thing("a"), {"x": Thing("b")}], default=describe),
            b'[{"kind":"Thing"},{"x":{"kind":"Thing"}}]',
        )
        # `None` and any non-callable default are silently ignored.
        self.assert_refused(
            TypeError, Thing("a"), "Object of type Thing is not JSON serializable"
        )
        self.assert_refused(
            TypeError,
            Thing("a"),
            "Object of type Thing is not JSON serializable",
            default=42,
        )

        def raising(value):
            raise KeyboardInterrupt

        # The callback's own exception is swallowed, even a BaseException.
        self.assert_refused(
            TypeError,
            Thing("a"),
            "Object of type Thing is not JSON serializable",
            default=raising,
        )
        # Depth belongs to one chain, not to a cumulative sibling count.
        self.assertEqual(
            dumps([Thing(str(index)) for index in range(300)], default=lambda value: 1),
            b"[" + b",".join([b"1"] * 300) + b"]",
        )
        self.assert_refused(
            TypeError,
            object(),
            "default serializer exceeds recursion limit",
            default=lambda value: [value],
        )
        # `default` is never consulted for a native type, an adapter type, or
        # a dict key.
        calls = []

        def record(value):
            calls.append(value)
            return 0

        # The recorder is shown finding its object before absence is claimed.
        probe = Thing("probe")
        self.assertEqual(dumps(probe, default=record), b"0")
        self.assertEqual(calls, [probe])
        calls.clear()
        self.assertEqual(dumps(1, default=record), b"1")
        self.assertEqual(
            dumps(datetime.date(2026, 1, 2), default=record), b'"2026-01-02"'
        )
        self.assertEqual(
            dumps({1: 2}, option=zigolean_json.OPT_NON_STR_KEYS, default=record),
            b'{"1":2}',
        )
        # An adapter's own refusal is not handed to `default` either.
        self.assert_refused(
            TypeError,
            datetime.time(1, tzinfo=datetime.timezone.utc),
            "datetime.time must not have tzinfo set",
            default=record,
        )
        self.assertEqual(calls, [])
        # A default result still obeys the package's float policy.
        self.assert_refused(
            ValueError,
            object(),
            "Out of range float values are not JSON compliant",
            default=lambda value: math.inf,
        )

    def test_datetime(self):
        class FixedOffset(datetime.tzinfo):
            def __init__(self, delta):
                self.delta = delta

            def utcoffset(self, value):
                return self.delta

            def dst(self, value):
                return None

            def tzname(self, value):
                return None

        class RaisingOffset(datetime.tzinfo):
            def utcoffset(self, value):
                raise RuntimeError("offset failed")

            def dst(self, value):
                return None

            def tzname(self, value):
                return None

        self.assertEqual(dumps(datetime.date(2026, 1, 2)), b'"2026-01-02"')
        self.assertEqual(
            dumps(datetime.datetime(2026, 1, 2, 3, 4, 5)),
            b'"2026-01-02T03:04:05"',
        )
        self.assertEqual(
            dumps(datetime.datetime(2026, 1, 2, 3, 4, 5, 6)),
            b'"2026-01-02T03:04:05.000006"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5, tzinfo=datetime.timezone.utc
                )
            ),
            b'"2026-01-02T03:04:05+00:00"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026,
                    1,
                    2,
                    3,
                    4,
                    5,
                    tzinfo=datetime.timezone(
                        datetime.timedelta(hours=5, minutes=30)
                    ),
                )
            ),
            b'"2026-01-02T03:04:05+05:30"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026,
                    1,
                    2,
                    3,
                    4,
                    5,
                    tzinfo=datetime.timezone(
                        -datetime.timedelta(hours=3, minutes=30)
                    ),
                )
            ),
            b'"2026-01-02T03:04:05-03:30"',
        )
        # The offset is rounded to the nearest minute, half away from zero,
        # and the sign comes from the exact offset.
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5,
                    tzinfo=FixedOffset(datetime.timedelta(seconds=29)),
                )
            ),
            b'"2026-01-02T03:04:05+00:00"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5,
                    tzinfo=FixedOffset(datetime.timedelta(seconds=30)),
                )
            ),
            b'"2026-01-02T03:04:05+00:01"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5,
                    tzinfo=FixedOffset(datetime.timedelta(seconds=90)),
                )
            ),
            b'"2026-01-02T03:04:05+00:02"',
        )
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5,
                    tzinfo=FixedOffset(datetime.timedelta(seconds=-1)),
                )
            ),
            b'"2026-01-02T03:04:05-00:00"',
        )

        class OffsetDelta(datetime.timedelta):
            pass

        # A timedelta subclass is read through the base layout.
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5,
                    tzinfo=FixedOffset(OffsetDelta(hours=5, minutes=30)),
                )
            ),
            b'"2026-01-02T03:04:05+05:30"',
        )
        # A `None` offset omits the suffix; a raised one propagates.
        self.assertEqual(
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5, tzinfo=FixedOffset(None)
                )
            ),
            b'"2026-01-02T03:04:05"',
        )
        with self.assertRaises(RuntimeError) as caught:
            dumps(
                datetime.datetime(
                    2026, 1, 2, 3, 4, 5, tzinfo=RaisingOffset()
                )
            )
        self.assertEqual(str(caught.exception), "offset failed")

        self.assertEqual(dumps(datetime.time(3, 4, 5)), b'"03:04:05"')
        self.assertEqual(dumps(datetime.time(3, 4, 5, 6)), b'"03:04:05.000006"')
        self.assert_refused(
            TypeError,
            datetime.time(1, tzinfo=datetime.timezone.utc),
            "datetime.time must not have tzinfo set",
        )

        class MyDate(datetime.date):
            pass

        class MyDateTime(datetime.datetime):
            pass

        self.assert_refused(
            TypeError,
            MyDate(2026, 1, 2),
            "Object of type MyDate is not JSON serializable",
        )
        self.assert_refused(
            TypeError,
            MyDateTime(2026, 1, 2),
            "Object of type MyDateTime is not JSON serializable",
        )
        self.assertEqual(
            dumps(MyDate(2026, 1, 2), default=lambda value: value.isoformat()),
            b'"2026-01-02"',
        )

    def test_uuid(self):
        ident = uuid.UUID("12345678-1234-5678-1234-567812345678")
        self.assertEqual(
            dumps(ident), b'"12345678-1234-5678-1234-567812345678"'
        )

        class MyUUID(uuid.UUID):
            pass

        self.assert_refused(
            TypeError,
            MyUUID("12345678-1234-5678-1234-567812345678"),
            "Object of type MyUUID is not JSON serializable",
        )

    def test_enum(self):
        class Colour(enum.Enum):
            RED = 1
            BLUE = "blue"

        class Number(enum.IntEnum):
            TWO = 2

        class Word(enum.StrEnum):
            ALPHA = "alpha"

        class Bit(enum.Flag):
            A = 1
            B = 2

        self.assertEqual(dumps(Colour.RED), b"1")
        self.assertEqual(dumps(Colour.BLUE), b'"blue"')
        self.assertEqual(dumps(Number.TWO), b"2")
        self.assertEqual(dumps(Word.ALPHA), b'"alpha"')
        self.assertEqual(dumps(Bit.A | Bit.B), b"3")

        class Bad(enum.Enum):
            VALUE = object()

        self.assert_refused(
            TypeError,
            Bad.VALUE,
            "Object of type object is not JSON serializable",
        )
        self.assertEqual(dumps(Bad.VALUE, default=lambda value: "claimed"), b'"claimed"')

        class Loop(enum.Enum):
            A = 1

        Loop.A._value_ = Loop.A
        self.assert_refused(ValueError, Loop.A, "Circular reference detected")

    def test_dataclass(self):
        @dataclass
        class Point:
            x: int
            y: int = 0

        point = Point(1, 2)
        self.assertEqual(dumps(point), b'{"x":1,"y":2}')
        point.extra = 3
        self.assertEqual(dumps(point), b'{"x":1,"y":2,"extra":3}')
        del point.extra
        self.assertEqual(dumps(point), b'{"x":1,"y":2}')

        @dataclass
        class Hidden:
            shown: int
            hidden: int = field(init=False)

        hidden = Hidden(1)
        self.assertEqual(dumps(hidden), b'{"shown":1}')
        hidden.hidden = 5
        self.assertEqual(dumps(hidden), b'{"shown":1,"hidden":5}')
        del hidden.shown
        self.assertEqual(dumps(hidden), b'{"hidden":5}')

        @dataclass(slots=True)
        class SlotPoint:
            x: int
            y: int

        self.assertEqual(dumps(SlotPoint(1, 2)), b'{"x":1,"y":2}')

        @dataclass(slots=True)
        class SlotHidden:
            shown: int
            hidden: int = field(init=False)

        self.assertEqual(dumps(SlotHidden(1)), b'{"shown":1}')

        I = zigolean_json.OPT_INDENT_2
        S = zigolean_json.OPT_SORT_KEYS
        N = zigolean_json.OPT_NON_STR_KEYS
        self.assertEqual(
            dumps(Point(1, 2), option=I), b'{\n  "x": 1,\n  "y": 2\n}'
        )

        @dataclass
        class Ordered:
            z: int
            a: int

        # OPT_SORT_KEYS leaves the dataclass's own keys alone.
        self.assertEqual(dumps(Ordered(1, 2), option=S), b'{"z":1,"a":2}')

        @dataclass
        class Holder:
            data: dict

        # A nested dict value still honours sort and indent.
        self.assertEqual(
            dumps(Holder({"b": 1, "a": 2}), option=S),
            b'{"data":{"a":2,"b":1}}',
        )
        self.assertEqual(
            dumps(Holder({"b": 1, "a": 2}), option=I),
            b'{\n  "data": {\n    "b": 1,\n    "a": 2\n  }\n}',
        )

        # OPT_NON_STR_KEYS does not relax the dataclass key type either.
        nonstr = Point(1, 2)
        nonstr.__dict__[1] = 3
        self.assert_refused(
            TypeError, nonstr, "Dict keys must be str, not int", option=N
        )

        @dataclass
        class Node:
            child: object = None

        node = Node()
        node.child = node
        self.assert_refused(ValueError, node, "Circular reference detected")

        @dataclass
        class Base:
            x: int

        class Plain(Base):
            pass

        self.assert_refused(
            TypeError,
            Plain(1),
            "Object of type Plain is not JSON serializable",
        )
        self.assertEqual(
            dumps(Plain(1), default=lambda value: "sub"), b'"sub"'
        )

        @dataclass
        class Decorated(Base):
            y: int = 0

        self.assertEqual(dumps(Decorated(1, 2)), b'{"x":1,"y":2}')

    def test_adapter_keys(self):
        N = zigolean_json.OPT_NON_STR_KEYS
        S = zigolean_json.OPT_SORT_KEYS
        day = datetime.date(2026, 1, 2)
        moment = datetime.datetime(2026, 1, 2, 3, 4, 5)
        clock = datetime.time(3, 4, 5)
        ident = uuid.UUID("12345678-1234-5678-1234-567812345678")

        class Colour(enum.Enum):
            RED = 1
            BLUE = "blue"

        self.assertEqual(dumps({day: 1}, option=N), b'{"2026-01-02":1}')
        self.assertEqual(
            dumps({moment: 1}, option=N), b'{"2026-01-02T03:04:05":1}'
        )
        self.assertEqual(dumps({clock: 1}, option=N), b'{"03:04:05":1}')
        self.assertEqual(
            dumps({ident: 1}, option=N),
            b'{"12345678-1234-5678-1234-567812345678":1}',
        )
        self.assertEqual(
            dumps({Colour.RED: 1, Colour.BLUE: 2}, option=N),
            b'{"1":1,"blue":2}',
        )
        aware = datetime.datetime(
            2026,
            1,
            2,
            tzinfo=datetime.timezone(datetime.timedelta(hours=5, minutes=30)),
        )
        self.assertEqual(
            dumps({aware: 1}, option=N),
            b'{"2026-01-02T00:00:00+05:30":1}',
        )
        # 36-byte UUID text exercises the raised key cap and sorts by text.
        low = uuid.UUID(int=0)
        high = uuid.UUID("ffffffff-ffff-ffff-ffff-ffffffffffff")
        self.assertEqual(
            dumps({high: 1, low: 2, ident: 3, "m": 4}, option=N | S),
            b'{"00000000-0000-0000-0000-000000000000":2,'
            b'"12345678-1234-5678-1234-567812345678":3,'
            b'"ffffffff-ffff-ffff-ffff-ffffffffffff":1,'
            b'"m":4}',
        )
        self.assert_refused(
            TypeError,
            {datetime.time(1, tzinfo=datetime.timezone.utc): 1},
            "datetime.time must not have tzinfo set",
            option=N,
        )

        class Bad(enum.Enum):
            VALUE = object()

        self.assert_refused(
            TypeError,
            {Bad.VALUE: 1},
            "Dict key must be a type serializable with OPT_NON_STR_KEYS",
            option=N,
        )

        class Loop(enum.Enum):
            A = 1

        Loop.A._value_ = Loop.A
        self.assert_refused(
            ValueError,
            {Loop.A: 1},
            "Circular reference detected",
            option=N,
        )
        self.assert_refused(
            TypeError,
            {day: 1},
            "Dict keys must be str, not datetime.date",
        )

    def test_snapshot_mutation(self):
        # A callback that mutates the open container must not change the
        # emitted document; each row is red on the pre-snapshot build at an
        # assertion in normal execution.
        class Thing:
            pass

        mapping = {"a": Thing(), "b": 2}

        def clear_mapping(value):
            mapping.clear()
            mapping["z"] = 9
            return 0

        self.assertEqual(
            dumps(mapping, default=clear_mapping), b'{"a":0,"b":2}'
        )

        sequence = [Thing(), 2]

        def replace_item(value):
            sequence[1] = 5
            return 0

        self.assertEqual(dumps(sequence, default=replace_item), b"[0,2]")

        # Adapter with no `default`: utcoffset() mutates the list being encoded.
        class MutatingOffset(datetime.tzinfo):
            def __init__(self):
                self.armed = True

            def utcoffset(self, value):
                if self.armed:
                    self.armed = False
                    adapter_sequence.clear()
                    adapter_sequence.extend([9, 9])
                return datetime.timedelta(0)

            def dst(self, value):
                return None

            def tzname(self, value):
                return None

        adapter_sequence = [
            datetime.datetime(2026, 1, 2, 3, 4, 5, tzinfo=MutatingOffset()),
            2,
        ]
        self.assertEqual(
            dumps(adapter_sequence),
            b'["2026-01-02T03:04:05+00:00",2]',
        )

        # Refusals do not leak the subject they name.
        victim = object()
        baseline = sys.getrefcount(victim)
        for _ in range(100):
            with self.assertRaises(TypeError):
                dumps([victim])
        self.assertEqual(sys.getrefcount(victim), baseline)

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

    def test_deep_indent_scalar(self):
        value = list(range(300))
        for _ in range(60):
            value = [value]
        expected = json.dumps(value, indent=2).encode()
        self.assertEqual(dumps(value, option=OPT_INDENT_2), expected)

    def test_no_leak(self):
        script = r"""
import gc, os, sys
from zigolean_json import dumps, OPT_INDENT_2
big = "x" * 8192
success_payload = [big]
option_payload = {"z": [big], "a": [1, 2]}
nonstr_payload = {index: big for index in range(16)}
strict_payload = [big, 2**60]
import datetime, enum, uuid
from dataclasses import dataclass
@dataclass
class Point:
    x: int
    y: int
class Colour(enum.Enum):
    RED = 1
    BLUE = "blue"
class Thing:
    pass
def thing_default(value):
    return 0
adapter_payload = [
    datetime.datetime(2026, 1, 2, 3, 4, 5, tzinfo=datetime.timezone.utc),
    datetime.date(2026, 1, 2),
    datetime.time(3, 4, 5),
    uuid.UUID(int=1),
    Point(1, 2),
    Colour.RED,
]
key_payload = {
    datetime.date(2026, 1, 2): 1,
    uuid.UUID(int=2): 2,
    Colour.BLUE: 3,
    4: 4,
}
default_payload = [Thing(), Thing()]
for _ in range(500):
    dumps(success_payload)
    dumps(option_payload, option=1 | 32)
    dumps(nonstr_payload, option=4 | 32)
    dumps(adapter_payload)
    dumps(key_payload, option=4 | 32)
    dumps(default_payload, default=thing_default)
gc.collect()
def rss():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
before = rss()
for _ in range(3000):
    dumps(success_payload)
    dumps(option_payload, option=1 | 32 | 1024)
    dumps(nonstr_payload, option=4 | 32 | 1)
    dumps(adapter_payload)
    dumps(key_payload, option=4 | 32 | 1)
    dumps(default_payload, default=thing_default)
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
    try:
        dumps(default_payload, default=lambda value: (_ for _ in ()).throw(ValueError("x")))
    except TypeError:
        pass
    else:
        print("raising default accepted")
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

    def test_enum_finalizer_invalidates_scalar_cache(self):
        class Finished(enum.IntEnum):
            A = 1

        class Thing:
            def __del__(self):
                Finished.A._value_ = 2

        inner = [Thing(), Finished.A, Finished.A]
        outer = [inner, Finished.A]
        result = dumps(outer, default=lambda value: (inner.clear(), 0)[1])
        self.assertEqual(result, b"[[0,1,1],2]")
        self.assertEqual(dumps(Finished.A), b"2")

    def test_spoofed_member_descriptor_is_not_a_slot(self):
        class member_descriptor:
            pass

        class Fake:
            __slots__ = ()
            __dataclass_fields__ = {"x": object()}
            x = member_descriptor()

        with self.assertRaises(TypeError):
            dumps(Fake())

        @dataclass(slots=True)
        class Real:
            x: int
            y: int

        self.assertEqual(dumps([Real(1, 2)]), b'[{"x":1,"y":2}]')

    def test_real_member_descriptor_from_other_class_rejected(self):
        class Owner:
            __slots__ = ("y",)

        class Other:
            __slots__ = ("z",)
            __dataclass_fields__ = {"x": object()}
            x = Owner.y

        value = Other()
        value.z = 123
        with self.assertRaises(TypeError):
            dumps(value)

        class Evil(int):
            __slots__ = ()
            __dataclass_fields__ = {"x": object()}
            x = Owner.y

        with self.assertRaises(TypeError):
            dumps(Evil(7))

        @dataclass(slots=True)
        class Base:
            b: int

        @dataclass(slots=True)
        class Sub(Base):
            s: int

        self.assertEqual(dumps(Sub(1, 2)), b'{"b":1,"s":2}')


if __name__ == "__main__":
    unittest.main()
