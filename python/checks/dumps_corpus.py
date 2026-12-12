"""Deterministic values for the `zigolean_json.dumps` harness.

The differential cases are built from literals and fixed loops only: no clock,
random generator, network, or temporary file is read.  A case either must be
accepted (``errors`` is empty) or must be refused with one of the named
exception classes.  Cycles and non-JSON objects are the refusals; adapter
types (datetime, UUID, dataclasses, numpy) are deliberately absent because
those belong to a later work item.

Benchmark workloads are representative payload shapes rather than corpus edge
cases: a small object, a deeply nested value, a wide object, a large scalar
array, a text-heavy value, and a list of ordinary API records.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Case:
    name: str
    value: Any
    errors: tuple[str, ...] = ()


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
    ]


@dataclass(frozen=True)
class OptionCase:
    """One `dumps` call with an option mask named by public constants."""

    name: str
    value: Any
    options: tuple[str, ...] = ()
    errors: tuple[str, ...] = ()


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
