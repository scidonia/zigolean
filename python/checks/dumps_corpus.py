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
