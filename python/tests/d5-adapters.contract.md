# Extension adapters and `default`: behavior checks

The subject is the installed public `zigolean_json.dumps` builtin. The
executable checks live in `python/tests/d5_adapters_contract.py`; this page
states what each check promises.

## Shared setup

- **Actor.** A Python caller invoking the installed `zigolean_json.dumps`.
- **Boundary.** The public builtin call: `dumps(obj, /, default=None,
  option=None)`. The result is `bytes`, or the call raises the encoder's
  `TypeError`/`ValueError`.
- **Outcome capture.** Every call goes through one helper that returns
  `("ok", result)` or `("err", type(exc).__name__, str(exc))`, so a refusal is
  compared by class and exact message and an unexpected exception is a
  failing assertion rather than an escaping error.
- **Oracle.** Literal expected bytes and literal expected `(type name,
  message)` pairs. orjson is not consulted.
- **Fixtures.** Values built from literals in the check: standard-library
  `datetime`, `uuid` and `enum` values, and dataclasses decorated in the file.
  No file, clock, network, model or environment is read.
- **Mocks.** None.
- **Options.** `OPT_INDENT_2`, `OPT_NON_STR_KEYS` and `OPT_SORT_KEYS` are
  read from `zigolean_json` and used by bitwise-or.

## DA1 — signature and argument handling

- **When.** The caller passes one object; one object and a positional
  `default`; one object, `default` and `option` positionally; one object with a
  positional `default` and the `option=` keyword; the `default=` and `option=`
  keywords; and both keywords together.
- **Then.** Each call returns the JSON bytes of the object; a non-callable
  positional `default` is ignored and the native object still encodes.
- **When.** The caller passes no arguments; an unknown keyword; four
  positional arguments; a positional `default` plus the `default` keyword;
  and three positional arguments plus the `option` keyword.
- **Then.** The refusals are `TypeError` with the exact messages
  `dumps() missing 1 required positional argument: 'obj'`,
  `dumps() got an unexpected keyword argument 'extra'`,
  `dumps() takes from 1 to 3 positional arguments but 4 were given`,
  `dumps() got multiple values for argument 'default'`, and
  `dumps() got multiple values for argument 'option'`.

## DA2 — the `default` callable

- **When.** The caller passes an object of no native or adapter type with a
  callable `default` that returns an object, at the root and nested inside a
  list and a dict.
- **Then.** The callback's result is encoded with the same walk and options.
- **When.** The callback raises, or no callable is supplied, or the supplied
  `default` is `None` or a non-callable.
- **Then.** The refusal is `TypeError: Object of type Thing is not JSON
  serializable`; the callback's own exception is swallowed and the original
  type is named.
- **When.** The caller encodes a probe object with a recording `default`, then
  clears the record, then encodes a native int, an exact `date`, an `int` dict
  key under `OPT_NON_STR_KEYS`, and a `time` carrying `tzinfo` with the same
  recorder.
- **Then.** The probe is recorded and encodes as the callback's result, so the
  recorder is shown recording before absence is claimed; the four later calls
  leave the record empty. The callback is never called for a native type, an
  adapter-claimed type, a dict key, or an adapter's own refusal: the aware
  `time` is refused with `TypeError: datetime.time must not have tzinfo set`
  rather than handed to `default`.
- **When.** The caller encodes 300 sibling objects with a callable `default`,
  and separately an object whose `default` returns a list containing the same
  object.
- **Then.** The 300 siblings each encode as `1` (depth is per chain), and the
  self-returning chain is refused with `TypeError: default serializer exceeds
  recursion limit`.
- **When.** The callback returns an exact `date`.
- **Then.** The result is encoded by the temporal adapter, not refused.

## DA3 — `datetime`, `date` and `time`

- **When.** The caller encodes an exact `date`; the minimum date `0001-01-01`;
  naive `datetime` values with and without microseconds; the widest datetime
  `9999-12-31T23:59:59.999999`; aware `datetime` values at UTC, at `+05:30`
  and at `-03:30`; and aware values whose `utcoffset()` is 29 s, 30 s, 90 s,
  -1 s and -90 s.
- **Then.** The text is `YYYY-MM-DD` or `YYYY-MM-DDTHH:MM:SS`, with the year
  zero-padded to four digits, `.ffffff` only when the microsecond is nonzero,
  and an aware datetime appends a minute-rounded `±HH:MM` offset, half away
  from zero with the exact offset's sign kept (`-1 s` is `-00:00`).
- **When.** `utcoffset()` returns `None`.
- **Then.** The offset suffix is omitted and the naive text is produced.
- **When.** The caller encodes an exact naive `time`, with and without
  microseconds, and an exact `time` carrying `tzinfo`.
- **Then.** The naive forms are `HH:MM:SS` and `HH:MM:SS.ffffff`; the aware
  form is refused with `TypeError: datetime.time must not have tzinfo set`.
- **When.** The caller encodes subclasses of `datetime.datetime`,
  `datetime.date` and `datetime.time`.
- **Then.** Each is refused with `TypeError: Object of type <name> is not JSON
  serializable`; exact-type dispatch does not claim subclasses.

## DA4 — `uuid.UUID`

- **When.** The caller encodes an exact `uuid.UUID` with a mixed hex text, the
  all-zero UUID and the all-ones UUID.
- **Then.** The result is the JSON string of the canonical lowercase
  36-character text.
- **When.** The caller encodes a `uuid.UUID` subclass.
- **Then.** It is refused with `TypeError: Object of type MyUUID is not JSON
  serializable`.

## DA5 — `enum.Enum`

- **When.** The caller encodes a plain `Enum` member with an int value and one
  with a str value, an `IntEnum` member, a `StrEnum` member, a combined `Flag`
  member, and an `Enum` member whose value is a `datetime`.
- **Then.** Each encodes as its `.value` under the same walk: `1`, `"blue"`,
  `2`, `"alpha"`, `3`, and the datetime text.
- **When.** The caller encodes a member whose value no native type or adapter
  claims.
- **Then.** Without a `default` it is refused with `TypeError: Object of type
  object is not JSON serializable`; with a callable `default` the callback
  claims the value.
- **When.** A member's own `_value_` is the member itself (a cycle through the
  value), encoded as a value and as an object key under `OPT_NON_STR_KEYS`.
- **Then.** Both refusals are `ValueError: Circular reference detected`; the
  key route takes the encoder's cycle guard as well.

## DA6 — dataclass instances

- **When.** The caller encodes a dataclass instance with two set fields, then
  adds an extra attribute, then deletes it.
- **Then.** The object bytes follow the instance `__dict__` insertion order
  and include the extra attribute while it is set.
- **When.** A field declared `init=False` is unset, then set, and a set field
  is deleted.
- **Then.** The unset field and the deleted field are absent from the bytes.
- **When.** The caller encodes a `slots=True` dataclass with all fields set,
  and one with an unset `init=False` slot.
- **Then.** The set fields appear as an object and the unset slot is skipped.
- **When.** An instance's field refers back to the instance.
- **Then.** The refusal is `ValueError: Circular reference detected`.
- **When.** The caller applies `OPT_INDENT_2` to a dataclass.
- **Then.** The newline and `": "` layout is the same as for a dict.
- **When.** The caller applies `OPT_SORT_KEYS` to a dataclass whose own keys
  are out of order, and to a dataclass holding a dict value with out-of-order
  keys.
- **Then.** The dataclass's own keys keep insertion order, while the nested
  dict's keys are sorted.
- **When.** The caller applies `OPT_NON_STR_KEYS` to a dataclass whose
  instance `__dict__` has an `int` key, and to a dataclass holding a dict with
  an `int` key.
- **Then.** The dataclass's own non-str key is refused with `TypeError: Dict
  keys must be str, not int`, while the nested dict admits its non-str key.
- **When.** The caller encodes an undecorated subclass of a dataclass.
- **Then.** It is refused with `TypeError: Object of type Plain is not JSON
  serializable`; the exact type must own `__dataclass_fields__`.

## DA7 — adapter types as object keys

- **When.** Under `OPT_NON_STR_KEYS`, the caller uses an exact `date`, naive
  `datetime`, `time` and `uuid.UUID` as dict keys, and enum members with int
  and str values.
- **Then.** Each key is written as its adapter text: `"2026-01-02"`,
  `"2026-01-02T03:04:05"`, `"03:04:05"`, the 36-character UUID text, `"1"`
  and `"blue"`.
- **When.** An aware datetime is used as a key.
- **Then.** Its minute-rounded offset appears in the key text.
- **When.** `OPT_SORT_KEYS` is combined with `OPT_NON_STR_KEYS` over datetime
  keys and over 36-character UUID keys mixed with a `str` key.
- **Then.** The keys are ordered by their text, including the full
  36-character UUID text, which the key cap accommodates.
- **When.** An exact `time` carrying `tzinfo` is used as a key.
- **Then.** The refusal is `TypeError: datetime.time must not have tzinfo
  set`.
- **When.** A member whose value no adapter claims is used as a key.
- **Then.** The refusal is `TypeError: Dict key must be a type serializable
  with OPT_NON_STR_KEYS`.
- **When.** A member whose own `_value_` is the member itself is used as a key
  under `OPT_NON_STR_KEYS`.
- **Then.** The refusal is `ValueError: Circular reference detected`; the key
  route takes the encoder's cycle guard.
- **When.** An exact `date` is used as a key without `OPT_NON_STR_KEYS`.
- **Then.** The refusal is `TypeError: Dict keys must be str, not
  datetime.date`.
- **When.** A recording `default` is passed with a probe object in a list, then
  the record is cleared and the same recorder is passed alongside an adapter
  key.
- **Then.** The probe is recorded and encodes as `[0]`, so the recorder is
  shown recording before absence is claimed; the adapter key then encodes and
  the callback is never called for a key.

## DA8 — callback mutation during encoding

- **When.** A callable `default` clears and repopulates the `dict` being
  encoded; replaces an item of the `list` being encoded; an aware datetime's
  `utcoffset()` clears the enclosing list with no `default` present; a
  dataclass member's callback rewrites the instance `__dict__`; a callback
  drops the only reference to a member; or a callback updates a sorted `dict`.
- **Then.** The emitted bytes are the open container as it stood when its walk
  began: `{"a":0,"b":2}`, `[0,2]`,
  `["2026-01-02T03:04:05+00:00",2]`, `{"x":1,"y":2,"extra":0,"gone":0}`,
  `{"a":0,"b":0}` and `{"a":0,"b":0}`. A dropped member is still owned by
  the walk, and the dropped-member row runs in a subprocess that observes the
  member's refcount rise by the snapshot's one reference; it exits non-zero
  pre-snapshot instead of crashing, so the walk never reads freed memory.
- **Scope.** The promise covers the open container and its ancestors. A sibling
  container not yet entered is copied when its own walk begins.

## Running

From the repository root, with the built extension installed:

```bash
python python/tests/d5_adapters_contract.py
```

A clean run executes DA1 through DA8 in order and exits 0 after printing
`DA1 DA2 DA3 DA4 DA5 DA6 DA7 DA8: adapters and default behave as documented`. A
failure is the first failing assertion.
