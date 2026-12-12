#!/usr/bin/env python3
"""Behavior checks for the encoder's extension adapters and `default`.

The subject is the installed public ``zigolean_json.dumps`` builtin.  A
Python caller passes one object, an optional ``default`` callable and an
optional ``option`` integer, and receives JSON ``bytes`` or a ``TypeError``
/ ``ValueError``.  Inputs are literals built below; no file, clock, network,
model or environment is read and no stand-in is used.  Expected bytes and
expected ``(type name, message)`` pairs are literal.
"""

from __future__ import annotations

import datetime
import enum
import subprocess
import sys
import uuid
from dataclasses import dataclass, field

import zigolean_json
from zigolean_json import dumps

INDENT = zigolean_json.OPT_INDENT_2
NON_STR = zigolean_json.OPT_NON_STR_KEYS
SORT = zigolean_json.OPT_SORT_KEYS


def outcome(*args, **kwargs):
    """One public call, reduced to an ordinary value or the exact refusal."""
    try:
        return ("ok", dumps(*args, **kwargs))
    except Exception as exc:  # the class and message are part of the outcome
        return ("err", type(exc).__name__, str(exc))


def da1_signature_and_arguments() -> None:
    """One to three positional arguments and the two keyword names."""
    assert outcome(1) == ("ok", b"1")
    assert outcome(1, None) == ("ok", b"1")
    assert outcome(1, None, 0) == ("ok", b"1")
    assert outcome(1, None, INDENT) == ("ok", b"1")
    assert outcome(1, default=None) == ("ok", b"1")
    assert outcome(1, option=0) == ("ok", b"1")
    assert outcome(1, default=None, option=0) == ("ok", b"1")
    assert outcome(1, None, option=0) == ("ok", b"1")
    assert outcome(1, lambda value: 0) == ("ok", b"1")
    assert outcome() == (
        "err",
        "TypeError",
        "dumps() missing 1 required positional argument: 'obj'",
    )
    assert outcome(1, extra=1) == (
        "err",
        "TypeError",
        "dumps() got an unexpected keyword argument 'extra'",
    )
    assert outcome(1, None, None, None) == (
        "err",
        "TypeError",
        "dumps() takes from 1 to 3 positional arguments but 4 were given",
    )
    assert outcome(1, None, default=lambda value: 0) == (
        "err",
        "TypeError",
        "dumps() got multiple values for argument 'default'",
    )
    assert outcome(1, None, None, option=0) == (
        "err",
        "TypeError",
        "dumps() got multiple values for argument 'option'",
    )


def da2_default_callable() -> None:
    """`default` claims only objects no native type and no adapter claims."""

    class Thing:
        def __init__(self, name):
            self.name = name

    def describe(value):
        return {"kind": type(value).__name__}

    def raising(value):
        raise RuntimeError("boom")

    calls = []

    def record(value):
        calls.append(value)
        return 0

    assert outcome(Thing("a"), default=describe) == ("ok", b'{"kind":"Thing"}')
    assert outcome(
        [Thing("a"), {"x": Thing("b")}], default=describe
    ) == ("ok", b'[{"kind":"Thing"},{"x":{"kind":"Thing"}}]')
    assert outcome(Thing("a"), default=raising) == (
        "err",
        "TypeError",
        "Object of type Thing is not JSON serializable",
    )
    assert outcome(Thing("a")) == (
        "err",
        "TypeError",
        "Object of type Thing is not JSON serializable",
    )
    assert outcome(Thing("a"), default=42) == (
        "err",
        "TypeError",
        "Object of type Thing is not JSON serializable",
    )
    assert outcome(Thing("a"), None) == (
        "err",
        "TypeError",
        "Object of type Thing is not JSON serializable",
    )
    probe = Thing("probe")
    assert outcome(probe, default=record) == ("ok", b"0")
    assert calls == [probe]
    calls.clear()
    assert outcome(1, default=record) == ("ok", b"1")
    assert outcome(datetime.date(2026, 1, 2), default=record) == (
        "ok",
        b'"2026-01-02"',
    )
    assert outcome({1: 2}, option=NON_STR, default=record) == ("ok", b'{"1":2}')
    # An adapter's own refusal is not handed to `default` either.
    assert outcome(datetime.time(1, tzinfo=datetime.timezone.utc), default=record) == (
        "err",
        "TypeError",
        "datetime.time must not have tzinfo set",
    )
    assert calls == []
    siblings = [Thing(str(index)) for index in range(300)]
    assert outcome(siblings, default=lambda value: 1) == (
        "ok",
        b"[" + b",".join([b"1"] * 300) + b"]",
    )
    assert outcome(object(), default=lambda value: [value]) == (
        "err",
        "TypeError",
        "default serializer exceeds recursion limit",
    )
    assert outcome(Thing("a"), default=lambda value: datetime.date(2026, 1, 2)) == (
        "ok",
        b'"2026-01-02"',
    )


def da3_datetime_date_time() -> None:
    """Exact temporal types encode the documented text form."""

    class FixedOffset(datetime.tzinfo):
        def __init__(self, delta):
            self.delta = delta

        def utcoffset(self, value):
            return self.delta

        def dst(self, value):
            return None

        def tzname(self, value):
            return None

    def moment(**kwargs):
        return datetime.datetime(2026, 1, 2, 3, 4, 5, **kwargs)

    class MyDate(datetime.date):
        pass

    class MyDateTime(datetime.datetime):
        pass

    class MyTime(datetime.time):
        pass

    assert outcome(datetime.date(2026, 1, 2)) == ("ok", b'"2026-01-02"')
    assert outcome(datetime.date(1, 1, 1)) == ("ok", b'"0001-01-01"')
    assert outcome(moment()) == ("ok", b'"2026-01-02T03:04:05"')
    assert outcome(
        datetime.datetime(9999, 12, 31, 23, 59, 59, 999999)
    ) == ("ok", b'"9999-12-31T23:59:59.999999"')
    assert outcome(moment(microsecond=6)) == (
        "ok",
        b'"2026-01-02T03:04:05.000006"',
    )
    assert outcome(moment(tzinfo=datetime.timezone.utc)) == (
        "ok",
        b'"2026-01-02T03:04:05+00:00"',
    )
    assert outcome(
        moment(tzinfo=datetime.timezone(datetime.timedelta(hours=5, minutes=30)))
    ) == ("ok", b'"2026-01-02T03:04:05+05:30"')
    assert outcome(
        moment(tzinfo=datetime.timezone(-datetime.timedelta(hours=3, minutes=30)))
    ) == ("ok", b'"2026-01-02T03:04:05-03:30"')
    assert outcome(moment(tzinfo=FixedOffset(datetime.timedelta(seconds=29)))) == (
        "ok",
        b'"2026-01-02T03:04:05+00:00"',
    )
    assert outcome(moment(tzinfo=FixedOffset(datetime.timedelta(seconds=30)))) == (
        "ok",
        b'"2026-01-02T03:04:05+00:01"',
    )
    assert outcome(moment(tzinfo=FixedOffset(datetime.timedelta(seconds=90)))) == (
        "ok",
        b'"2026-01-02T03:04:05+00:02"',
    )
    assert outcome(moment(tzinfo=FixedOffset(datetime.timedelta(seconds=-1)))) == (
        "ok",
        b'"2026-01-02T03:04:05-00:00"',
    )
    assert outcome(moment(tzinfo=FixedOffset(datetime.timedelta(seconds=-90)))) == (
        "ok",
        b'"2026-01-02T03:04:05-00:02"',
    )
    assert outcome(moment(tzinfo=FixedOffset(None))) == (
        "ok",
        b'"2026-01-02T03:04:05"',
    )
    assert outcome(datetime.time(3, 4, 5)) == ("ok", b'"03:04:05"')
    assert outcome(datetime.time(3, 4, 5, 6)) == ("ok", b'"03:04:05.000006"')
    assert outcome(datetime.time(1, tzinfo=datetime.timezone.utc)) == (
        "err",
        "TypeError",
        "datetime.time must not have tzinfo set",
    )
    assert outcome(MyDateTime(2026, 1, 2)) == (
        "err",
        "TypeError",
        "Object of type MyDateTime is not JSON serializable",
    )
    assert outcome(MyDate(2026, 1, 2)) == (
        "err",
        "TypeError",
        "Object of type MyDate is not JSON serializable",
    )
    assert outcome(MyTime(3, 4, 5)) == (
        "err",
        "TypeError",
        "Object of type MyTime is not JSON serializable",
    )


def da4_uuid() -> None:
    """An exact UUID encodes its canonical 36-character text."""

    class MyUUID(uuid.UUID):
        pass

    assert outcome(uuid.UUID("12345678-1234-5678-1234-567812345678")) == (
        "ok",
        b'"12345678-1234-5678-1234-567812345678"',
    )
    assert outcome(uuid.UUID(int=0)) == (
        "ok",
        b'"00000000-0000-0000-0000-000000000000"',
    )
    assert outcome(uuid.UUID(int=(1 << 128) - 1)) == (
        "ok",
        b'"ffffffff-ffff-ffff-ffff-ffffffffffff"',
    )
    assert outcome(MyUUID("12345678-1234-5678-1234-567812345678")) == (
        "err",
        "TypeError",
        "Object of type MyUUID is not JSON serializable",
    )


def da5_enum() -> None:
    """An Enum member encodes its value under the same walk and guard."""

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

    class Moment(enum.Enum):
        START = datetime.datetime(2026, 1, 2, 3, 4, 5)

    class Bad(enum.Enum):
        VALUE = object()

    class Loop(enum.Enum):
        A = 1

    Loop.A._value_ = Loop.A

    assert outcome(Colour.RED) == ("ok", b"1")
    assert outcome(Colour.BLUE) == ("ok", b'"blue"')
    assert outcome(Number.TWO) == ("ok", b"2")
    assert outcome(Word.ALPHA) == ("ok", b'"alpha"')
    assert outcome(Bit.A | Bit.B) == ("ok", b"3")
    assert outcome(Moment.START) == ("ok", b'"2026-01-02T03:04:05"')
    assert outcome(Bad.VALUE) == (
        "err",
        "TypeError",
        "Object of type object is not JSON serializable",
    )
    assert outcome(Bad.VALUE, default=lambda value: "claimed") == ("ok", b'"claimed"')
    assert outcome(Loop.A) == ("err", "ValueError", "Circular reference detected")
    assert outcome({Loop.A: 1}, option=NON_STR) == (
        "err",
        "ValueError",
        "Circular reference detected",
    )


def da6_dataclass() -> None:
    """A dataclass instance encodes its set instance attributes as an object."""

    @dataclass
    class Point:
        x: int
        y: int = 0

    @dataclass
    class Hidden:
        shown: int
        hidden: int = field(init=False)

    @dataclass(slots=True)
    class SlotPoint:
        x: int
        y: int

    @dataclass(slots=True)
    class SlotHidden:
        shown: int
        hidden: int = field(init=False)

    @dataclass
    class Ordered:
        z: int
        a: int

    @dataclass
    class Holder:
        data: dict

    @dataclass
    class Node:
        child: object = None

    @dataclass
    class Base:
        x: int

    class Plain(Base):
        pass

    point = Point(1, 2)
    assert outcome(point) == ("ok", b'{"x":1,"y":2}')
    point.extra = 3
    assert outcome(point) == ("ok", b'{"x":1,"y":2,"extra":3}')
    del point.extra
    assert outcome(point) == ("ok", b'{"x":1,"y":2}')

    hidden = Hidden(1)
    assert outcome(hidden) == ("ok", b'{"shown":1}')
    hidden.hidden = 5
    assert outcome(hidden) == ("ok", b'{"shown":1,"hidden":5}')
    del hidden.shown
    assert outcome(hidden) == ("ok", b'{"hidden":5}')

    assert outcome(SlotPoint(1, 2)) == ("ok", b'{"x":1,"y":2}')
    assert outcome(SlotHidden(1)) == ("ok", b'{"shown":1}')

    node = Node()
    node.child = node
    assert outcome(node) == ("err", "ValueError", "Circular reference detected")

    assert outcome(Point(1, 2), option=INDENT) == (
        "ok",
        b'{\n  "x": 1,\n  "y": 2\n}',
    )
    assert outcome(Ordered(1, 2), option=SORT) == ("ok", b'{"z":1,"a":2}')
    assert outcome(Holder({"b": 1, "a": 2}), option=SORT) == (
        "ok",
        b'{"data":{"a":2,"b":1}}',
    )

    nonstr = Point(1, 2)
    nonstr.__dict__[1] = 3
    assert outcome(nonstr, option=NON_STR) == (
        "err",
        "TypeError",
        "Dict keys must be str, not int",
    )
    assert outcome(Holder({1: 2}), option=NON_STR) == ("ok", b'{"data":{"1":2}}')

    assert outcome(Plain(1)) == (
        "err",
        "TypeError",
        "Object of type Plain is not JSON serializable",
    )


def da7_adapter_keys() -> None:
    """The adapter types are object keys under `OPT_NON_STR_KEYS`."""

    class Colour(enum.Enum):
        RED = 1
        BLUE = "blue"

    class Bad(enum.Enum):
        VALUE = object()

    class Loop(enum.Enum):
        A = 1

    Loop.A._value_ = Loop.A

    day = datetime.date(2026, 1, 2)
    moment = datetime.datetime(2026, 1, 2, 3, 4, 5)
    clock = datetime.time(3, 4, 5)
    ident = uuid.UUID("12345678-1234-5678-1234-567812345678")
    aware = datetime.datetime(
        2026,
        1,
        2,
        tzinfo=datetime.timezone(datetime.timedelta(hours=5, minutes=30)),
    )
    low = uuid.UUID(int=0)
    high = uuid.UUID(int=(1 << 128) - 1)

    assert outcome({day: 1}, option=NON_STR) == ("ok", b'{"2026-01-02":1}')
    assert outcome({moment: 1}, option=NON_STR) == (
        "ok",
        b'{"2026-01-02T03:04:05":1}',
    )
    assert outcome({clock: 1}, option=NON_STR) == ("ok", b'{"03:04:05":1}')
    assert outcome({ident: 1}, option=NON_STR) == (
        "ok",
        b'{"12345678-1234-5678-1234-567812345678":1}',
    )
    assert outcome({Colour.RED: 1, Colour.BLUE: 2}, option=NON_STR) == (
        "ok",
        b'{"1":1,"blue":2}',
    )
    assert outcome({aware: 1}, option=NON_STR) == (
        "ok",
        b'{"2026-01-02T00:00:00+05:30":1}',
    )
    assert outcome(
        {
            datetime.datetime(2026, 1, 2, 3, 4, 5): 1,
            datetime.datetime(2025, 12, 31, 23, 59, 59): 2,
            "a": 3,
        },
        option=NON_STR | SORT,
    ) == (
        "ok",
        b'{"2025-12-31T23:59:59":2,"2026-01-02T03:04:05":1,"a":3}',
    )
    assert outcome({high: 1, low: 2, ident: 3, "m": 4}, option=NON_STR | SORT) == (
        "ok",
        b'{"00000000-0000-0000-0000-000000000000":2,'
        b'"12345678-1234-5678-1234-567812345678":3,'
        b'"ffffffff-ffff-ffff-ffff-ffffffffffff":1,'
        b'"m":4}',
    )
    assert outcome(
        {datetime.time(1, tzinfo=datetime.timezone.utc): 1}, option=NON_STR
    ) == ("err", "TypeError", "datetime.time must not have tzinfo set")
    assert outcome({Bad.VALUE: 1}, option=NON_STR) == (
        "err",
        "TypeError",
        "Dict key must be a type serializable with OPT_NON_STR_KEYS",
    )
    assert outcome({day: 1}) == (
        "err",
        "TypeError",
        "Dict keys must be str, not datetime.date",
    )
    assert outcome({Loop.A: 1}, option=NON_STR) == (
        "err",
        "ValueError",
        "Circular reference detected",
    )

    calls = []

    def record(value):
        calls.append(value)
        return 0

    probe = object()
    assert outcome([probe], default=record) == ("ok", b"[0]")
    assert calls == [probe]
    calls.clear()
    assert outcome({day: 1}, option=NON_STR, default=record) == (
        "ok",
        b'{"2026-01-02":1}',
    )
    assert calls == []


def da8_snapshot_mutation() -> None:
    """A callback mutation cannot change the open container or its ancestors."""

    class Thing:
        pass

    mapping = {"a": Thing(), "b": 2}

    def clear_mapping(value):
        mapping.clear()
        mapping["z"] = 9
        return 0

    assert outcome(mapping, default=clear_mapping) == ("ok", b'{"a":0,"b":2}')

    sequence = [Thing(), 2]

    def replace_item(value):
        sequence[1] = 5
        return 0

    assert outcome(sequence, default=replace_item) == ("ok", b"[0,2]")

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
    assert outcome(adapter_sequence) == (
        "ok",
        b'["2026-01-02T03:04:05+00:00",2]',
    )

    # A dropped member must stay alive for the walk, not just keep its bytes.
    freed = []

    class Tracked:
        def __del__(self):
            freed.append(1)

    # Dataclass __dict__ rewrite from a member's callback.
    @dataclass
    class Point:
        x: int
        y: int

    freed.clear()
    point = Point(1, 2)
    point.extra = Thing()
    point.gone = Tracked()

    def rewrite_point(value):
        point.__dict__.clear()
        assert freed == []
        point.y = 99
        return 0

    assert outcome(point, default=rewrite_point) == (
        "ok",
        b'{"x":1,"y":2,"extra":0,"gone":0}',
    )

    # The dropped-member row runs in a subprocess.  The member stays alive
    # through the outer binding, so the walk's owned reference is observed by
    # its refcount instead of by a crash: pre-snapshot the count drops by one,
    # with the snapshot it rises by exactly one.
    script = r"""
import sys
from zigolean_json import dumps
class Thing:
    pass
victim = object()
mapping = {"a": Thing(), "b": victim}
baseline = sys.getrefcount(victim)
seen = []
def clear(value):
    mapping.clear()
    seen.append(sys.getrefcount(victim) - baseline)
    return 0
out = dumps(mapping, default=clear)
if seen != [0, 1] or out != b'{"a":0,"b":0}':
    sys.exit(3)
"""
    completed = subprocess.run(
        [sys.executable, "-c", script], capture_output=True, text=True
    )
    assert completed.returncode == 0, completed.stderr

    sorted_freed = []

    class SortedTracked:
        def __del__(self):
            sorted_freed.append(1)

    sorted_map = {"b": SortedTracked(), "a": Thing()}

    def mutate_sorted(value):
        sorted_map.clear()
        # The sorted slots were read before the callback; the member must live.
        assert sorted_freed == []
        return 0

    assert outcome(sorted_map, default=mutate_sorted, option=SORT) == (
        "ok",
        b'{"a":0,"b":0}',
    )


def main() -> None:
    da1_signature_and_arguments()
    da2_default_callable()
    da3_datetime_date_time()
    da4_uuid()
    da5_enum()
    da6_dataclass()
    da7_adapter_keys()
    da8_snapshot_mutation()
    print("DA1 DA2 DA3 DA4 DA5 DA6 DA7 DA8: adapters and default behave as documented")


if __name__ == "__main__":
    main()
