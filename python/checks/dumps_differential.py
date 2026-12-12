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

from dumps_corpus import (
    Case,
    DefaultChain,
    OptionCase,
    default_chain,
    differential_cases,
    option_cases,
)


class Pairs(list):
    """An object decoded as its ordered ``(key, value)`` pairs."""

    def __init__(self, items):
        super().__init__(items)
        keys = [key for key, _ in self]
        if len(keys) != len(set(keys)):
            raise AssertionError(f"duplicate object key(s) in emitted JSON: {keys!r}")


class AnyPairs(Pairs):
    """The same ordered pairs, allowing two serialized keys that coincide."""

    def __init__(self, items):
        list.__init__(self, items)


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


def ordered_loads(data):
    """Decode emitted bytes preserving order and repeated serialized keys."""
    return ordered(
        json.loads(data, object_pairs_hook=AnyPairs, parse_constant=_refuse_constant)
    )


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
        encoded = dumps(case.value, default=case.default)
    except Exception as exc:  # noqa: BLE001 - the exact refusal is the failure
        failures.append(f"{case.name}: unexpected {type(exc).__name__}: {exc}")
        return False
    if not isinstance(encoded, bytes):
        failures.append(f"{case.name}: dumps returned {type(encoded).__name__}, expected bytes")
        return False
    if case.expected is not None:
        # Adapter and `default` cases: the standard library cannot encode the
        # input, so the literal bytes are the oracle.  With orjson available
        # the same input must produce them byte for byte.
        if encoded != case.expected:
            failures.append(
                f"{case.name}: emitted {encoded!r}, expected {case.expected!r}"
            )
            return False
        try:
            got = ordered(strict_loads(encoded))
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{case.name}: emitted bytes are not strict JSON: {exc}")
            return False
        if loads is not None:
            try:
                via_loads = ordered(loads(encoded))
            except Exception as exc:  # noqa: BLE001
                failures.append(f"{case.name}: package loads refused its own output: {exc}")
                return False
            if via_loads != got:
                failures.append(f"{case.name}: loads round trip mismatch: {first_diff(via_loads, got)}")
                return False
        if orjson is not None:
            try:
                reference = orjson.dumps(case.value, default=case.default)
            except Exception as exc:  # noqa: BLE001
                failures.append(
                    f"{case.name}: orjson refused with {type(exc).__name__}: {exc}"
                )
                return False
            if reference != encoded:
                failures.append(
                    f"{case.name}: emitted {encoded!r} != orjson {reference!r}"
                )
                return False
        return True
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
        encoded = dumps(case.value, default=case.default)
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


def option_mask(module, names) -> int:
    mask = 0
    for name in names:
        mask |= getattr(module, name)
    return mask


def check_option_case(
    case: OptionCase,
    dumps,
    loads,
    orjson,
    zigolean_json,
    failures: list[str],
) -> tuple[bool, bool]:
    """Check one option case; return (passed, byte-identical to orjson)."""
    mask = option_mask(zigolean_json, case.options)
    reference = None
    reference_error = None
    if orjson is not None:
        orjson_mask = option_mask(orjson, case.options)
        if orjson_mask != mask:
            failures.append(
                f"{case.name}: option mask {mask} != orjson {orjson_mask}"
            )
            return False, False
        try:
            reference = orjson.dumps(
                case.value, default=case.default, option=orjson_mask
            )
        except Exception as exc:  # noqa: BLE001 - a refusal is a possible outcome
            reference_error = exc

    encoded = None
    error = None
    try:
        encoded = dumps(case.value, default=case.default, option=mask)
    except Exception as exc:  # noqa: BLE001
        error = exc

    if case.errors:
        expected = tuple(getattr(builtins, name) for name in case.errors)
        if error is None:
            failures.append(
                f"{case.name}: accepted and emitted {len(encoded)} bytes; "
                f"expected {' or '.join(case.errors)}"
            )
            return False, False
        if not isinstance(error, expected):
            failures.append(
                f"{case.name}: refused with {type(error).__name__}: {error}; "
                f"expected {' or '.join(case.errors)}"
            )
            return False, False
        if orjson is not None and reference_error is None:
            failures.append(f"{case.name}: orjson accepted but the option case refuses")
            return False, False
        return True, False

    if error is not None:
        failures.append(f"{case.name}: unexpected {type(error).__name__}: {error}")
        return False, False
    if orjson is not None and reference_error is not None:
        failures.append(
            f"{case.name}: orjson refused with {type(reference_error).__name__}: "
            f"{reference_error}"
        )
        return False, False
    if not isinstance(encoded, bytes):
        failures.append(
            f"{case.name}: dumps returned {type(encoded).__name__}, expected bytes"
        )
        return False, False
    try:
        got = ordered_loads(encoded)
    except Exception as exc:  # noqa: BLE001
        failures.append(f"{case.name}: emitted bytes are not strict JSON: {exc}")
        return False, False

    identical = False
    if reference is not None:
        try:
            want = ordered_loads(reference)
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{case.name}: orjson bytes are not strict JSON: {exc}")
            return False, False
        if got != want:
            failures.append(
                f"{case.name}: value/order mismatch vs orjson: {first_diff(got, want)}"
            )
            return False, False
        identical = encoded == reference

    try:
        via_package = loads(encoded)
    except Exception as exc:  # noqa: BLE001
        failures.append(f"{case.name}: package loads refused its own output: {exc}")
        return False, False
    try:
        via_stdlib = json.loads(encoded)
    except Exception as exc:  # noqa: BLE001
        failures.append(f"{case.name}: stdlib json refused the bytes: {exc}")
        return False, False
    if typed(via_package) != typed(via_stdlib):
        failures.append(
            f"{case.name}: package loads disagrees with json.loads: "
            f"{first_diff(typed(via_package), typed(via_stdlib))}"
        )
        return False, False
    return True, identical


def check_default_boundary(dumps, orjson, failures: list[str]) -> int:
    """Compare the exact `default` chain limit with orjson's own limit."""

    def outcome(fn, limit):
        try:
            return ("ok", fn(DefaultChain(0), default=default_chain(limit)))
        except Exception as exc:  # noqa: BLE001 - the refusal is the comparison
            return ("err", type(exc).__name__, str(exc))

    checked = 0
    for limit in (1, 253, 254, 255):
        ours = outcome(dumps, limit)
        theirs = outcome(orjson.dumps, limit)
        if ours[0] != theirs[0]:
            failures.append(
                f"default depth {limit}: {ours[0]} != orjson {theirs[0]} "
                f"({ours!r} vs {theirs!r})"
            )
        elif ours[0] == "ok":
            if ours[1] != theirs[1]:
                failures.append(
                    f"default depth {limit}: bytes {ours[1]!r} != orjson {theirs[1]!r}"
                )
        elif ours[1:] != theirs[1:]:
            failures.append(
                f"default depth {limit}: refusal {ours[1:]!r} != orjson {theirs[1:]!r}"
            )
        checked += 1
    return checked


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
    option_stats: dict[str, dict[str, int]] = {}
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
    if orjson is not None:
        for case in option_cases():
            group = "+".join(case.options) if case.options else "none"
            stats = option_stats.setdefault(
                group, {"cases": 0, "accepted": 0, "refused": 0, "identical": 0}
            )
            stats["cases"] += 1
            passed, identical = check_option_case(
                case, dumps, loads, orjson, zigolean_json, failures
            )
            if passed:
                if case.errors:
                    stats["refused"] += 1
                else:
                    stats["accepted"] += 1
            stats["identical"] += int(identical)
        total_identical = sum(row["identical"] for row in option_stats.values())
        print(
            f"dumps options differential: {sum(row['cases'] for row in option_stats.values())} "
            f"cases; {total_identical} byte-identical to orjson"
        )
        for group, row in option_stats.items():
            print(
                f"  {group}: {row['cases']} cases, {row['accepted']} accepted, "
                f"{row['refused']} refused, {row['identical']} byte-identical"
            )
        boundary = check_default_boundary(dumps, orjson, failures)
        print(f"dumps default boundary: {boundary} chain limits compared with orjson")
    if failures:
        for failure in failures:
            print(f"FAIL: {failure}")
        print("dumps differential: FAIL")
        return 1
    print("dumps differential: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
