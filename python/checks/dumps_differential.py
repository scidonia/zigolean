#!/usr/bin/env python3
"""Differential verification for the public `zigolean_json.dumps`.

The encoder is checked against the standard library (and, when importable,
``orjson``) on ``dumps_corpus.differential_cases()``.  Acceptance is semantic:
the emitted bytes must parse as strict JSON to the same typed value and in the
same key order as the input, and the package's ``loads`` must read its own
output back.  Refusals must be ``ValueError`` for cycles and ``TypeError`` for
non-JSON objects, matching the standard library.

The harness runs before ``dumps`` exists: it prints a ``SKIP`` line and exits
zero when the package is not importable or has no public ``dumps``.

Run with the interpreter that installed the wheel:

    python checks/dumps_differential.py
"""

from __future__ import annotations

import builtins
import json
import sys

from dumps_corpus import Case, differential_cases


class Pairs(list):
    """An object decoded as its ordered ``(key, value)`` pairs."""

    def __init__(self, items):
        super().__init__(items)
        keys = [key for key, _ in self]
        if len(keys) != len(set(keys)):
            raise AssertionError(f"duplicate object key(s) in emitted JSON: {keys!r}")


def _refuse_constant(text: str):
    raise AssertionError(f"non-JSON constant {text!r} in emitted bytes")


def typed(value):
    """A JSON-shaped value with Python types and object order kept explicit."""
    if isinstance(value, dict):
        return ("dict", [(key, typed(item)) for key, item in value.items()])
    if isinstance(value, list):
        return ("list", [typed(item) for item in value])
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


def ordered(value):
    """`typed`, with object pairs preserved even when a key repeats."""
    if isinstance(value, Pairs):
        return ("dict", [(key, ordered(item)) for key, item in value])
    if isinstance(value, dict):
        return ("dict", [(key, ordered(item)) for key, item in value.items()])
    if isinstance(value, list):
        return ("list", [ordered(item) for item in value])
    return typed(value)


def strict_loads(data):
    return json.loads(data, object_pairs_hook=Pairs, parse_constant=_refuse_constant)


def first_diff(got, want, path="root"):
    if isinstance(got, tuple) and isinstance(want, tuple) and got and want and got[0] == want[0]:
        if got[0] == "dict":
            gp, wp = got[1], want[1]
            if len(gp) != len(wp):
                return f"{path}: {len(gp)} keys != {len(wp)}"
            for (gk, gv), (wk, wv) in zip(gp, wp):
                if gk != wk:
                    return f"{path}: key {gk!r} != {wk!r}"
                if gv != wv:
                    return first_diff(gv, wv, f"{path}[{gk!r}]")
        elif got[0] == "list":
            gp, wp = got[1], want[1]
            if len(gp) != len(wp):
                return f"{path}: {len(gp)} items != {len(wp)}"
            for index, (gv, wv) in enumerate(zip(gp, wp)):
                if gv != wv:
                    return first_diff(gv, wv, f"{path}[{index}]")
    if got != want:
        return f"{path}: {got!r} != {want!r}"
    return path + ": equal"


def public_dumps():
    try:
        import zigolean_json
    except ImportError as exc:  # a wheel is not installed in this interpreter
        return None, f"zigolean_json is not importable: {exc}"
    dumps = getattr(zigolean_json, "dumps", None)
    if dumps is None:
        return None, "zigolean_json.dumps is not implemented yet"
    return dumps, None


def check_accepted(case: Case, dumps, loads, orjson, failures: list[str]) -> bool:
    try:
        encoded = dumps(case.value)
    except Exception as exc:  # noqa: BLE001 - the exact refusal is the failure
        failures.append(f"{case.name}: unexpected {type(exc).__name__}: {exc}")
        return False
    if not isinstance(encoded, bytes):
        failures.append(f"{case.name}: dumps returned {type(encoded).__name__}, expected bytes")
        return False
    try:
        got = ordered(strict_loads(encoded))
        want = ordered(strict_loads(json.dumps(case.value)))
    except Exception as exc:  # noqa: BLE001
        failures.append(f"{case.name}: emitted bytes are not strict JSON: {exc}")
        return False
    if got != want:
        failures.append(f"{case.name}: value/order mismatch: {first_diff(got, want)}")
        return False
    if loads is not None:
        try:
            via_loads = ordered(loads(encoded))
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{case.name}: package loads refused its own output: {exc}")
            return False
        if via_loads != want:
            failures.append(f"{case.name}: loads round trip mismatch: {first_diff(via_loads, want)}")
            return False
    if orjson is not None:
        try:
            via_orjson = ordered(orjson.loads(encoded))
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{case.name}: orjson refused the emitted bytes: {exc}")
            return False
        if via_orjson != want:
            failures.append(f"{case.name}: orjson value mismatch: {first_diff(via_orjson, want)}")
            return False
    return True


def check_refused(case: Case, dumps, failures: list[str]) -> bool:
    try:
        encoded = dumps(case.value)
    except Exception as exc:  # noqa: BLE001 - a refusal is the expected outcome
        expected = tuple(getattr(builtins, name) for name in case.errors)
        if not isinstance(exc, expected):
            failures.append(
                f"{case.name}: refused with {type(exc).__name__}: {exc}; "
                f"expected {' or '.join(case.errors)}"
            )
            return False
        return True
    failures.append(
        f"{case.name}: accepted and emitted {len(encoded)} bytes; "
        f"expected {' or '.join(case.errors)}"
    )
    return False


def main() -> int:
    dumps, reason = public_dumps()
    if dumps is None:
        print(f"SKIP: {reason}")
        return 0

    import zigolean_json

    loads = getattr(zigolean_json, "loads", None)
    try:
        import orjson
    except ImportError:
        orjson = None

    cases = differential_cases()
    accepted = 0
    refused = 0
    failures: list[str] = []
    for case in cases:
        if not case.errors:
            if check_accepted(case, dumps, loads, orjson, failures):
                accepted += 1
        elif check_refused(case, dumps, failures):
            refused += 1

    print(
        f"dumps differential: {len(cases)} cases, {accepted} accepted, {refused} refused; "
        f"orjson {'available' if orjson is not None else 'unavailable'}"
    )
    if failures:
        for failure in failures:
            print(f"FAIL: {failure}")
        print("dumps differential: FAIL")
        return 1
    print("dumps differential: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
