# Direct parser sink: behavior checks

The subject is the installed CPython extension attribute
`zigolean_json._zigolean_json._loads_dom_direct`. The executable checks live in
`python/tests/zp3_direct_sink_contract.py`; this page states what each check
promises.

## Shared setup

- **Actor.** A Python caller invoking the installed extension attribute
  `zigolean_json._zigolean_json._loads_dom_direct(doc)`.
- **Boundary.** The CPython extension module attribute. The input is one
  immutable `bytes` document; the output is a Python object or the extension's
  `DecodeError`. No other module, file, process, clock, network or model is
  reached.
- **Oracle.** `zigolean_json.loads` on the same `doc`. Both entries are read
  from the same installed package; stdlib `json` and orjson are not used.
- **Typed projection.** The check carries its own `typed()`: a dict becomes an
  ordered list of key/value pairs, and an int, a float (`repr`), a bool, `None`
  and a str each keep a distinct tag, so `True` never equals `1` and a float
  never equals an equal int.
- **Mocks.** None. No external system is contacted and no stand-in is used.
- **Fixtures.** Generated in the check from literals, the tracked corpus
  `Zigolean/ReleaseFast/Differential/corpus/*.json` and
  `Zigolean/ParserProof/Consumer/corpus/*.json` located from
  `Path(__file__).resolve().parents[2]`, and a fixed-seed generated set (seed
  `20261210`: 200 valid documents from the `python/checks/dom_differential.py`
  generator, and one single-byte mutation of each using that script's mutation
  alphabet).
- **Absent hook.** `_loads_dom_direct` is a measurement hook, not the package's
  decode path. On a build where the attribute is absent, the first assertion
  `assert hasattr(_zigolean_json, "_loads_dom_direct"), "direct hook is absent"`
  raises `AssertionError: direct hook is absent`, before any document is
  decoded.

## ZPS1 — accepted documents agree with `loads`

- **When.** The caller decodes each accepted fixture: the literal set
  (nested object/array, empty containers, escaped and raw non-ASCII strings, a
  surrogate pair, an escaped control character, ints, floats, literals,
  duplicate keys, surrounding whitespace), every tracked-corpus document the
  oracle accepts, and the 200 generated valid documents.
- **Then.** For each document, `typed(_loads_dom_direct(doc)) ==
  typed(loads(doc))`. The relation is structure-and-value equality, both
  operands bound to their own entry and to the same `doc`. Dict order is part
  of the projection, so a reordered object fails.
- **Fixtures absent.** The tracked corpus must be present and contribute at
  least one accepted document.
- **Absent hook.** The guarded `hasattr` assertion above fails first.

## ZPS2 — refusals match `loads` exactly

- **When.** The caller decodes each refusal fixture: byte-order mark, invalid
  UTF-8, a lone surrogate escape, a raw noncharacter (U+FDD0), an escaped
  noncharacter, a raw control character, trailing data, a truncated document,
  an expected colon, an expected comma, a bad number, a bad literal, depth 1025,
  and every generated mutation that the oracle refuses.
- **Then.** For each document, `outcome(_loads_dom_direct, doc) ==
  outcome(loads, doc)`, where `outcome` is `("err", type(exc).__name__,
  str(exc))` for a refusal. The exception class and the exact
  `<reason> at byte <offset>` message agree, with both operands bound to the
  same `doc`.
- **Given.** Each literal fixture is refused by the oracle, so the refusal
  relation is actually exercised rather than skipped.
- **Absent hook.** The guarded `hasattr` assertion in ZPS1 fails first.

## ZPS3 — numeric typing and dict order

- **When.** The caller decodes the numeric boundaries `0`, `-0`, `1`, `-1`,
  int64 minimum and maximum and their neighbours, uint64 maximum and its
  neighbour, a 30-digit integer, `1.5`, `-2.25e3`, `-0.0`, `1e999`, `-1e999`,
  `1e-999`, and a 5000-digit integer; then objects with duplicate keys written
  literally and as an escape of the same key.
- **Then.** For each accepted numeric document,
  `type(_loads_dom_direct(doc)) is type(loads(doc))` and
  `typed(_loads_dom_direct(doc)) == typed(loads(doc))`: `-0` is the integer
  zero, an overflow float is `inf` with the same `repr`, and a fraction or
  exponent stays a float. The 5000-digit integer raises the same `ValueError`
  as the oracle from the interpreter's int-string limit.
- **Then (duplicate keys).** `list(result)` equals `list(loads(doc))` and the
  values are the last decoded ones, so an escaped spelling and a literal
  spelling of one key are one key in the first insertion position.
- **Absent hook.** The guarded `hasattr` assertion in ZPS1 fails first.

## ZPS4 — the depth boundary

- **When.** The caller decodes a document of 1024 nested arrays with
  `loads` and with `_loads_dom_direct`.
- **Then.** Both return 1024 nested one-element lists ending in `0`.
- **When.** The caller decodes a document of 1025 nested arrays.
- **Then.** Both refuse it with `DecodeError: depth_exceeded at byte 1024`;
  the boundary is the producer's 1024-container nesting limit.

## Running

From the repository root, with the built extension installed:

```bash
dist/zp3/venv/bin/python python/tests/zp3_direct_sink_contract.py
```

A clean run runs the four groups in order and exits 0 after printing
`ZPS1 ZPS2 ZPS3 ZPS4: the direct sink agrees with loads`. A failure is the first
failing assertion, with its document printed.
