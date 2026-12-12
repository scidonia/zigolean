"""Deterministic values for the `zigolean_json.dumps` harness.

The differential cases are built from literals and fixed loops only: no clock,
random generator, network, or temporary file is read.  A case either must be
accepted (``errors`` is empty) or must be refused with one of the named
exception classes.  Cycles and non-JSON objects are the refusals.  The
extension adapters (``datetime``, ``uuid.UUID``, ``enum.Enum`` and dataclass
instances) and the ``default`` callable are covered here with literal
expected bytes for the runs where orjson is unavailable.  numpy arrays are
not supported by this build and are deliberately absent.

Benchmark workloads are representative payload shapes rather than corpus edge
cases: a small object, a deeply nested value, a wide object, a large scalar
array, a text-heavy value, and a list of ordinary API records.
"""

from __future__ import annotations

import datetime
import enum
import math
import uuid
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Case:
    name: str
    value: Any
    errors: tuple[str, ...] = ()
    default: Any = None
    # Literal expected bytes for a value the standard library cannot encode.
    expected: bytes | None = None


def _nested(depth: int) -> Any:
    value: Any = {"leaf": [0, 1, 2]}
    for level in range(depth):
        if level % 2 == 0:
            value = {"level": level, "items": [value, level]}
        else:
            value = [value, {"level": level}]
    return value


def _cycle_list() -> Any:
    value: list[Any] = []
    value.append(value)
    return value


def _cycle_dict() -> Any:
    value: dict[str, Any] = {}
    value["self"] = value
    return value


def _mutual_cycle() -> Any:
    array: list[Any] = []
    mapping: dict[str, Any] = {"array": array}
    array.append(mapping)
    return array


@dataclass
class _Point:
    x: int
    y: int = 0


@dataclass
class _Wrapped:
    z: int
    inner: dict


@dataclass(slots=True)
class _SlotPoint:
    x: int
    y: int


class _Colour(enum.Enum):
    RED = 1
    BLUE = "blue"


class _Number(enum.IntEnum):
    TWO = 2


class _Word(enum.StrEnum):
    ALPHA = "alpha"


class _Thing:
    def __init__(self, name: str) -> None:
        self.name = name


def _nonstr_point() -> _Point:
    """A dataclass whose instance `__dict__` holds a non-`str` key."""
    point = _Point(1, 2)
    point.__dict__[1] = 3
    return point


def _thing_default(value: Any) -> Any:
    if isinstance(value, _Thing):
        return {"thing": value.name}
    raise TypeError("no default")


def _raising_default(value: Any) -> Any:
    raise RuntimeError("default failed")


class DefaultChain:
    """One link in a `default` chain that ends at a fixed depth."""

    def __init__(self, n: int) -> None:
        self.n = n


def default_chain(limit: int):
    """A callback that resolves at `limit` calls and recurses below it."""

    def chain(value: Any) -> Any:
        if value.n >= limit:
            return "done"
        return DefaultChain(value.n + 1)

    return chain


def differential_cases() -> list[Case]:
    return [
        # Literals and numbers.
        Case("null", None),
        Case("true", True),
        Case("false", False),
        Case("int-zero", 0),
        Case("int-negative", -17),
        Case("int-int64-max", 2**63 - 1),
        Case("int-int64-min", -(2**63)),
        Case("float-zero", 0.0),
        Case("float-negative-zero", -0.0),
        Case("float-third", 1.0 / 3.0),
        Case("float-large", 1e300),
        Case("float-tiny", 1e-300),
        Case("float-integer-valued", 1.0),
        # Strings, escapes, and Unicode.
        Case("string-empty", ""),
        Case("string-ascii", "hello, world"),
        Case("string-unicode", "café ☃ 😀"),
        Case("string-quote", 'q"q'),
        Case("string-backslash", "a\\b"),
        Case("string-controls", "\u0000\u0001\b\t\n\f\r\u001f"),
        Case("string-del", "\u007f"),
        Case("string-line-separator", "\u2028\u2029"),
        Case("string-long", "ab\u00e9" * 20_000),
        Case("list-long-escaped", ["ab\u00e9" * 300 + "\n\"\\"]),
        # Arrays and tuples.
        Case("list-empty", []),
        Case("tuple-empty", ()),
        Case("list-mixed", [None, True, False, 0, -1, 2.5, "s", [], {}]),
        Case("tuple-mixed", (1, (2, 3), [4, 5])),
        Case("list-nested", [[[["deep"]]]]),
        # Objects, ordering, and repeated values.
        Case("dict-empty", {}),
        Case("dict-order", {"z": 1, "a": 2, "m": 3, "aa": 4}),
        Case("dict-unicode-keys", {"café": 1, "☃": 2, "": 3, 'q"q': 4}),
        Case("dict-nested", {"a": {"b": {"c": [1, 2, {"d": None}]}}}),
        Case(
            "dict-mixed-values",
            {
                "n": None,
                "b": True,
                "i": -5,
                "f": -2.25e-10,
                "s": "x",
                "l": [1],
                "d": {},
            },
        ),
        Case("dict-repeated-values", {"a": [1, 1, 1], "b": {"x": "same", "y": "same"}}),
        Case("dict-duplicate-collapsed", dict([("k", 1), ("k", 2)])),
        Case("nested-depth-16", _nested(16)),
        # Large values.
        Case("large-list", list(range(5000))),
        Case("large-dict", {f"k{i:04d}": i for i in range(1000)}),
        # Refusals.
        Case("error-cycle-list", _cycle_list(), ("ValueError", "TypeError")),
        Case("error-cycle-dict", _cycle_dict(), ("ValueError", "TypeError")),
        Case("error-cycle-mutual", _mutual_cycle(), ("ValueError", "TypeError")),
        Case("error-object", object(), ("TypeError",)),
        Case("error-set", {1, 2, 3}, ("TypeError",)),
        Case("error-frozenset", frozenset({1}), ("TypeError",)),
        Case("error-bytes", b"bytes", ("TypeError",)),
        Case("error-bytearray", bytearray(b"bytes"), ("TypeError",)),
        Case("error-complex", 1 + 2j, ("TypeError",)),
        Case("error-function", len, ("TypeError",)),
        Case("error-float-inf-list", [math.inf], ("ValueError",)),
        Case("error-float-nan-dict", {"k": math.nan}, ("ValueError",)),
        Case("error-float-nan-tuple", (1.0, math.nan), ("ValueError",)),
        # Extension adapters.
        Case(
            "adapter-date",
            datetime.date(2026, 1, 2),
            expected=b'"2026-01-02"',
        ),
        Case(
            "adapter-datetime",
            datetime.datetime(2026, 1, 2, 3, 4, 5),
            expected=b'"2026-01-02T03:04:05"',
        ),
        Case(
            "adapter-datetime-microsecond",
            datetime.datetime(2026, 1, 2, 3, 4, 5, 6),
            expected=b'"2026-01-02T03:04:05.000006"',
        ),
        Case(
            "adapter-datetime-utc",
            datetime.datetime(2026, 1, 2, 3, 4, 5, tzinfo=datetime.timezone.utc),
            expected=b'"2026-01-02T03:04:05+00:00"',
        ),
        Case(
            "adapter-datetime-offset",
            datetime.datetime(
                2026,
                1,
                2,
                3,
                4,
                5,
                tzinfo=datetime.timezone(
                    datetime.timedelta(hours=-3, minutes=-30)
                ),
            ),
            expected=b'"2026-01-02T03:04:05-03:30"',
        ),
        Case(
            "adapter-time",
            datetime.time(3, 4, 5),
            expected=b'"03:04:05"',
        ),
        Case(
            "adapter-time-microsecond",
            datetime.time(3, 4, 5, 6),
            expected=b'"03:04:05.000006"',
        ),
        Case(
            "adapter-uuid",
            uuid.UUID("12345678-1234-5678-1234-567812345678"),
            expected=b'"12345678-1234-5678-1234-567812345678"',
        ),
        Case("adapter-enum-int", _Colour.RED, expected=b"1"),
        Case("adapter-enum-str", _Colour.BLUE, expected=b'"blue"'),
        Case("adapter-int-enum", _Number.TWO, expected=b"2"),
        Case("adapter-str-enum", _Word.ALPHA, expected=b'"alpha"'),
        Case("adapter-dataclass", _Point(1, 2), expected=b'{"x":1,"y":2}'),
        Case(
            "adapter-dataclass-slots",
            _SlotPoint(1, 2),
            expected=b'{"x":1,"y":2}',
        ),
        Case(
            "default-object",
            _Thing("a"),
            default=_thing_default,
            expected=b'{"thing":"a"}',
        ),
        Case(
            "default-nested",
            [_Thing("a"), {"wrapped": _Thing("b")}],
            default=_thing_default,
            expected=b'[{"thing":"a"},{"wrapped":{"thing":"b"}}]',
        ),
        Case(
            "error-aware-time",
            datetime.time(1, tzinfo=datetime.timezone.utc),
            errors=("TypeError",),
        ),
        Case(
            "error-default-raises",
            _Thing("a"),
            default=_raising_default,
            errors=("TypeError",),
        ),
        Case(
            "error-default-depth",
            object(),
            default=lambda value: [value],
            errors=("TypeError",),
        ),
        Case(
            "default-chain-255-calls",
            DefaultChain(0),
            default=default_chain(254),
            expected=b'"done"',
        ),
        Case(
            "default-chain-256-calls",
            DefaultChain(0),
            default=default_chain(255),
            errors=("TypeError",),
        ),
    ]


@dataclass(frozen=True)
class OptionCase:
    """One `dumps` call with an option mask named by public constants."""

    name: str
    value: Any
    options: tuple[str, ...] = ()
    errors: tuple[str, ...] = ()
    default: Any = None


def option_cases() -> list[OptionCase]:
    return [
        # OPT_INDENT_2.
        OptionCase("indent-empty-list", [], ("OPT_INDENT_2",)),
        OptionCase("indent-empty-dict", {}, ("OPT_INDENT_2",)),
        OptionCase("indent-scalar", 1, ("OPT_INDENT_2",)),
        OptionCase("indent-list", [1, True, None, "x"], ("OPT_INDENT_2",)),
        OptionCase(
            "indent-empty-nested",
            {"a": [], "b": {}, "c": [1]},
            ("OPT_INDENT_2",),
        ),
        OptionCase(
            "indent-nested",
            {"a": [1, {"b": [2, 3]}], "c": {"d": None}},
            ("OPT_INDENT_2",),
        ),
        OptionCase("indent-unicode", {"é": ["☃", 1.5]}, ("OPT_INDENT_2",)),
        OptionCase("indent-deep", [[[[{"k": 0}]]]], ("OPT_INDENT_2",)),
        OptionCase("indent-tuple", (1, (2, 3)), ("OPT_INDENT_2",)),
        # OPT_SORT_KEYS.
        OptionCase(
            "sort-order",
            {"b": 1, "a": 2, "aa": 3, "A": 4, "é": 5},
            ("OPT_SORT_KEYS",),
        ),
        OptionCase(
            "sort-nested",
            {"b": {"z": 1, "y": 2}, "a": [{"d": 1, "c": 2}]},
            ("OPT_SORT_KEYS",),
        ),
        OptionCase(
            "sort-control", {"\u0001": 1, "!": 2, " ": 3}, ("OPT_SORT_KEYS",)
        ),
        OptionCase(
            "sort-int-keys",
            {2: "a", "10": "b", 1: "c"},
            ("OPT_SORT_KEYS", "OPT_NON_STR_KEYS"),
        ),
        OptionCase(
            "sort-tie",
            {1.5: 1, "1.5": 2},
            ("OPT_SORT_KEYS", "OPT_NON_STR_KEYS"),
        ),
        # OPT_APPEND_NEWLINE.
        OptionCase("newline-scalar", "x", ("OPT_APPEND_NEWLINE",)),
        OptionCase("newline-empty", [], ("OPT_APPEND_NEWLINE",)),
        OptionCase("newline-dict", {"a": 1}, ("OPT_APPEND_NEWLINE",)),
        # OPT_NON_STR_KEYS.
        OptionCase("nonstr-int", {1: 2, -3: 4, 0: 5}, ("OPT_NON_STR_KEYS",)),
        OptionCase(
            "nonstr-bool-none",
            {True: 1, False: 2, None: 3},
            ("OPT_NON_STR_KEYS",),
        ),
        OptionCase(
            "nonstr-float",
            {1.5: 1, 1.0: 2, -0.0: 3, 1e300: 4, 1e-5: 5, 5e-324: 6},
            ("OPT_NON_STR_KEYS",),
        ),
        OptionCase(
            "nonstr-float-nonfinite",
            {float("nan"): 1, float("inf"): 2},
            ("OPT_NON_STR_KEYS",),
        ),
        OptionCase(
            "nonstr-int64",
            {2**64 - 1: 1, -(2**63): 2, 2**63: 3},
            ("OPT_NON_STR_KEYS",),
        ),
        OptionCase(
            "nonstr-int-overflow",
            {2**64: 1},
            ("OPT_NON_STR_KEYS",),
            ("TypeError",),
        ),
        OptionCase(
            "nonstr-int-underflow",
            {-(2**63) - 1: 1},
            ("OPT_NON_STR_KEYS",),
            ("TypeError",),
        ),
        OptionCase(
            "nonstr-tuple-key", {(1, 2): 3}, ("OPT_NON_STR_KEYS",), ("TypeError",)
        ),
        OptionCase(
            "nonstr-bytes-key", {b"x": 1}, ("OPT_NON_STR_KEYS",), ("TypeError",)
        ),
        OptionCase("nonstr-without-flag", {1: 2}, (), ("TypeError",)),
        OptionCase(
            "nonstr-strict-key",
            {2**53: 1},
            ("OPT_NON_STR_KEYS", "OPT_STRICT_INTEGER"),
        ),
        # Extension adapters under options.
        OptionCase("adapter-dataclass-indent", _Point(1, 2), ("OPT_INDENT_2",)),
        OptionCase(
            "adapter-dataclass-sort",
            _Wrapped(1, {"b": 2, "a": 3}),
            ("OPT_SORT_KEYS",),
        ),
        OptionCase(
            "adapter-dataclass-nonstr-key",
            _nonstr_point(),
            ("OPT_NON_STR_KEYS",),
            ("TypeError",),
        ),
        OptionCase(
            "adapter-keys-nonstr",
            {
                datetime.date(2026, 1, 2): 1,
                datetime.datetime(2026, 1, 2, 3, 4, 5): 2,
                datetime.time(3, 4, 5): 3,
                uuid.UUID("12345678-1234-5678-1234-567812345678"): 4,
                _Colour.RED: 5,
            },
            ("OPT_NON_STR_KEYS",),
        ),
        OptionCase(
            "adapter-keys-nonstr-sort",
            {
                datetime.datetime(2026, 1, 2, 3, 4, 5): 1,
                datetime.datetime(2019, 1, 2, 3, 4, 5): 2,
            },
            ("OPT_SORT_KEYS", "OPT_NON_STR_KEYS"),
        ),
        OptionCase(
            "adapter-aware-time-key",
            {datetime.time(1, tzinfo=datetime.timezone.utc): 1},
            ("OPT_NON_STR_KEYS",),
            ("TypeError",),
        ),
        OptionCase(
            "adapter-default-indent",
            _Thing("a"),
            ("OPT_INDENT_2",),
            default=_thing_default,
        ),
        OptionCase(
            "adapter-default-sort",
            {"b": _Thing("a"), "a": 1},
            ("OPT_SORT_KEYS",),
            default=_thing_default,
        ),
        OptionCase(
            "adapter-default-newline",
            _Thing("a"),
            ("OPT_APPEND_NEWLINE",),
            default=_thing_default,
        ),
        # OPT_STRICT_INTEGER.
        OptionCase("strict-bound", 2**53 - 1, ("OPT_STRICT_INTEGER",)),
        OptionCase("strict-negative-bound", -(2**53) + 1, ("OPT_STRICT_INTEGER",)),
        OptionCase("strict-over", 2**53, ("OPT_STRICT_INTEGER",), ("TypeError",)),
        OptionCase("strict-under", -(2**53), ("OPT_STRICT_INTEGER",), ("TypeError",)),
        OptionCase(
            "strict-huge", 10**100, ("OPT_STRICT_INTEGER",), ("TypeError",)
        ),
        OptionCase(
            "strict-in-list", [1, 2**53], ("OPT_STRICT_INTEGER",), ("TypeError",)
        ),
        OptionCase(
            "strict-in-dict",
            {"k": -(2**53)},
            ("OPT_STRICT_INTEGER",),
            ("TypeError",),
        ),
        # Combinations.
        OptionCase(
            "indent-sort",
            {"b": [1, 2], "a": {"z": 1, "y": 2}},
            ("OPT_INDENT_2", "OPT_SORT_KEYS"),
        ),
        OptionCase(
            "indent-sort-newline",
            {"b": {"z": 1, "y": 2}, "a": [1]},
            ("OPT_INDENT_2", "OPT_SORT_KEYS", "OPT_APPEND_NEWLINE"),
        ),
        OptionCase(
            "nonstr-sort-indent",
            {2: "a", True: [1, 2], None: {}},
            ("OPT_NON_STR_KEYS", "OPT_SORT_KEYS", "OPT_INDENT_2"),
        ),
        OptionCase(
            "all-options",
            {2: "a", True: [1], None: {}},
            (
                "OPT_NON_STR_KEYS",
                "OPT_SORT_KEYS",
                "OPT_INDENT_2",
                "OPT_APPEND_NEWLINE",
            ),
        ),
        OptionCase(
            "strict-indent",
            {"a": [2**53 - 1]},
            ("OPT_STRICT_INTEGER", "OPT_INDENT_2"),
        ),
        OptionCase(
            "strict-indent-error",
            {"a": [2**53]},
            ("OPT_STRICT_INTEGER", "OPT_INDENT_2"),
            ("TypeError",),
        ),
    ]


def option_benchmark_workloads() -> list[tuple[str, Any]]:
    """The default workloads plus a wide object whose keys are integers."""
    workloads = dict(benchmark_workloads())
    workloads["int-keys"] = {index: f"value {index}" for index in range(2000)}
    return list(workloads.items())


def _record(index: int) -> dict[str, Any]:
    region = ("eu", "us", "ap")[index % 3]
    return {
        "id": 100_000 + index,
        "name": f"user {index}",
        "email": f"user{index}@example.com",
        "active": index % 3 != 0,
        "score": (index * 37 % 1000) / 10.0,
        "tags": ["alpha", "beta", f"group-{index % 10}"],
        "meta": {
            "created": f"2026-01-{index % 28 + 1:02d}T00:00:00Z",
            "region": region,
        },
    }


def benchmark_workloads() -> list[tuple[str, Any]]:
    return [
        (
            "small",
            {
                "id": 12345,
                "name": "Ada Lovelace",
                "active": True,
                "score": 98.5,
                "tags": ["math", "history"],
            },
        ),
        ("nested", _nested(20)),
        (
            "wide",
            {
                f"field_{index:04d}": (index, f"value {index}", index % 2 == 0)
                for index in range(2000)
            },
        ),
        ("large-array", list(range(20_000))),
        (
            "unicode-text",
            [f'café ☃ 😀 "quoted" \\ tab\t{index}' for index in range(1000)],
        ),
        ("records", [_record(index) for index in range(300)]),
    ]


def _default_record(value: Any) -> Any:
    if isinstance(value, _Thing):
        return {"thing": value.name, "length": len(value.name)}
    raise TypeError("no default")


def adapter_benchmark_workloads() -> list[tuple[str, Any, Any]]:
    """Adapter values, each with the `default` its candidate row needs."""
    return [
        (
            "datetime-aware",
            [
                datetime.datetime(
                    2026, 1, 1, 12, 0, 0, index % 1_000_000, tzinfo=datetime.timezone.utc
                )
                for index in range(1000)
            ],
            None,
        ),
        (
            "date",
            [
                datetime.date(2026, (index % 12) + 1, (index % 28) + 1)
                for index in range(2000)
            ],
            None,
        ),
        ("uuid", [uuid.UUID(int=index) for index in range(1000)], None),
        ("enum", [_Colour.RED, _Colour.BLUE] * 1000, None),
        ("dataclass", [_Point(index, index + 1) for index in range(1000)], None),
        (
            "default",
            [_Thing(f"name-{index}") for index in range(1000)],
            _default_record,
        ),
    ]
