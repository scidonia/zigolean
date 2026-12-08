# Python JSON spike, P0: frozen API, ownership and target types

Status: specification and target types. Nothing here is proved, and the wheel is
P1. Source pin: Zigolean `78e89777f156973534a9df19e5dc9d61dc3ff913`. The targets
live in `Zigolean/Python/` and build; the value and ownership rules below are the
contract P1 implements and P3 proves against.

The spike asks for one CPython extension written in Zig that decodes one complete
document into ordinary Python values, with construction driven by a Zig builder.
P0 freezes the surface and the obligations; it does not choose between folding
the tape (candidate A) and constructing during the walk (candidate B), and it does
not implement either.

## 1. Frozen Python surface

```python
from zigolean_json import loads
value = loads(b'{"items":[1,true,null]}')
```

| Item | Frozen decision |
| --- | --- |
| Function | `zigolean_json.loads(data, /)` — one positional-only argument |
| Accepted input | exact `bytes`, checked with `PyBytes_CheckExact`; `bytes` subclasses, `str`, `bytearray`, `memoryview`, `None` and every other type raise `TypeError` (plain `PyBytes_AsStringAndSize` would accept subclasses, so the exact check is required) |
| Input lifetime | the caller's `bytes` object is borrowed for the call and its pointer is not retained; the extension adds no copy (the producer still memcpys the document into its own padded staging window) |
| Return | one owned Python object, exact built-ins only |
| GIL | held for the whole call; no Python callbacks and no per-token Python loop |
| Limits | the pinned defaults: `maxInput = 1048576`, `maxDepth = 128`, `maxTokens = 1048576` |
| Extra keywords | none at P1; adding one is a versioned surface change, not an implementation detail |
| Exceptions | `JSONDecodeError` (a `ValueError`), `LimitError` (a `JSONDecodeError`), `MemoryError`, `TypeError`, and the plain `ValueError` from the integer digit limit |
| Threads / global state | no Python-level mutable state; module initializer allocates nothing. The linked producer has lazily filled process-global tables (`entry_table_ready`/`entry_table_fill`, `pos8_ready`) guarded by atomic acquire/release flags; the fill writes the same bytes on a race, and the held GIL serializes P1 calls |

`loads` accepts a complete document only. Incremental input from a socket or file
is a separate capability with separate span-lifetime rules, and the name
`loads` does not promise it.

## 2. Frozen value semantics

Exactly these built-ins are constructed. `type(result) is dict`, `type(...) is
list`, `result is None`, `result is True`, `result is False`; no subclasses, no
tuples, no `OrderedDict`, no `Decimal`, no `Fraction`.

| JSON input | Frozen Python result |
| --- | --- |
| object | exact `dict` |
| array | exact `list` |
| null | `None` |
| true / false | `True` / `False` (the singletons) |
| string | exact `str` |
| integer syntax | exact `int`, arbitrary precision |
| fraction or exponent syntax | exact `float`, IEEE 754 binary64 |

### 2.1 Objects, duplicate keys and order

Members are inserted in document order. A repeated decoded key uses the last
value and keeps the first insertion position: `{"a":1,"b":2,"a":3}` is
`[("a", 3), ("b", 2)]`, and `{"a":1,"\u0061":2}` is `[("a", 2)]` because the
decoded keys are equal. This is CPython's `dict.__setitem__` behaviour and the
rule `PyDict.insert` states in `Zigolean/Python/Value.lean`.

### 2.2 Strings

Strings are decoded once, into code points, and constructed length-aware. The
pinned producer has already validated the document, so the builder re-applies the
pinned escape rules and must not accept anything the producer would not have:

| Case | Result |
| --- | --- |
| plain ASCII | the same code points |
| BMP escape `\uXXXX` | the code point |
| surrogate pair `\uD83D\uDE00` | the single code point U+1F600 |
| unpaired surrogate escape | refused by the producer: `invalid` / `unpairedSurrogate` |
| raw invalid UTF-8 | refused: `invalid` / `badUTF8` |
| raw control byte below `0x20` | refused: `invalid` / `controlCharacter` |
| escaped control `\u0000`, `\u001F` | the code point, including NUL |
| raw noncharacter | refused: `invalid` / `noncharacter`, byte offset in the body |
| escaped noncharacter `\uFFFE`, `\uFDD0` | refused: `invalid` / `noncharacter` |
| BOM prefix `EF BB BF` | refused: `invalid` / `byteOrderMark` |

The noncharacter and surrogate rules are stricter than CPython's `json`: that
module accepts raw noncharacters, and accepts lone-surrogate escapes into a
`str`. `zigolean_json.loads` follows the pinned Zigolean policy, and every
returned string is scalar-only.

The differential record's `refuse-unpaired-high`/`refuse-unpaired-low`
(`invalid/unpairedSurrogate/2`), `raw-noncharacter-*` and
`refuse-escaped-noncharacter` (`invalid/noncharacter/…`), and
`stage-raw-surrogate` (`invalid/badUtf8/5`) rows are the corpus evidence for
these string rows.

Constructor rule: build from the decoded code points with a length-aware API
(`PyUnicode_FromKindAndData(PyUnicode_4BYTE_KIND, cps, n)` or, after an unescape
that is known to yield UTF-8, `PyUnicode_DecodeUTF8(s, n, "strict")`). Never call
`strlen` and never route the value through a NUL-terminated buffer.

### 2.3 Numbers

The syntax class is decided from the source span: a `.`, `e` or `E` makes it a
float; otherwise it is an integer. The parser has already fixed the grammar.

| Input | Result |
| --- | --- |
| `-0` | `int` 0 |
| `-0.0` | `float` -0.0 |
| `0.1` | `float` 0.1 |
| `1E+2` | `float` 100.0 |
| `1e400` / `-1e400` | `inf` / `-inf` (no overflow exception) |
| decimal fraction such as `0.1` | the correctly rounded binary64 value, round-to-nearest-even; no decimal intermediate and no double rounding |
| integer with more digits than the reference limit | `ValueError` from the conversion, propagated |
| any accepted integer | `int`, no intermediate machine integer |

Reference policy for the integer digit limit is CPython 3.12's `int` conversion:
`PyLong_FromString` on a decimal lexeme enforces `sys.get_int_max_str_digits()`
(default 4300, minimum 640) and raises `ValueError`. The materializer passes the
lexeme straight to `PyLong_FromString` (after a NUL-terminated copy on the Zig
side) and does not catch that `ValueError`; it is the same failure `json.loads`
reports, not a syntax refusal and not a `JSONDecodeError`. It is also why the
large-integer path has no machine-integer intermediate.

Float conversion is `PyOS_string_to_double(lexeme, &end, NULL)`. `NULL` makes
overflow yield `±inf` rather than an exception, matching Python's `float`.
The builder requires `*end == '\0'`; the parser's accepted grammar makes a
shorter parse unreachable, and a shorter parse is an internal invariant
violation, not a user refusal. The double becomes an object with
`PyFloat_FromDouble`.

### 2.4 Refusals, limits and allocation failure

The native outcome maps to Python as follows. `offset` is the producer's byte
offset; `n` is the input length.

| Native status | Python result |
| --- | --- |
| 0 success | the decoded value |
| 1 invalid | `JSONDecodeError(reason, offset)`, a `ValueError` |
| 2 inputTooLong | `LimitError("inputTooLong", offset)` where the producer sets `offset = n` |
| 3 depthExceeded | `LimitError("depthExceeded", offset)` |
| 4 outOfCapacity | `LimitError("outOfCapacity", offset)` |
| 5 noMemory | `MemoryError` |

`JSONDecodeError` for status 1 carries `.reason` (the canonical `Reject` name
below), `.offset` (an `int`) and, where the header has them, `.found` (an `int`
byte) and `.literal` (`"null"`, `"true"` or `"false"`). Its message is
`"<reason> at byte <offset>"`. `LimitError` is a `JSONDecodeError` whose
`.reason` is the limit name (`inputTooLong`, `depthExceeded` or
`outOfCapacity`), not a `Reject` constructor. `MemoryError` is raised with no arguments for both
producer status 5 and a Python-side allocation that returns `NULL` without an
exception set.

Every failure path releases the invocation's temporaries, publishes no root and
leaves exactly one active exception. A refusal that is only discovered after
nested values have been built (candidate B, or a late materialization failure)
unwinds them; a reachable shared or immortal Python object may survive.

At these caps the token limit is not enforceable: the flat walk is passed
`max_tokens` but does not count tokens against it, and `cap = n` with
`n <= maxInput` makes status 4 unreachable for this integration. The
`outOfCapacity` row and the `LimitError` class are frozen for completeness and
for a future caps change, not as a current outcome.

The canonical `Reject` names, in the producer's `reason` numbering, are the
pinned reference's constructor names: `unexpectedEnd` (1), `unexpectedByte` (2),
`badLiteral` (3), `badNumber` (4), `unterminatedString` (5), `badEscape` (6),
`badUTF8` (7), `unpairedSurrogate` (8), `noncharacter` (9), `controlCharacter`
(10), `expectedColon` (11), `expectedComma` (12), `expectedCloseBracket` (13),
`expectedCloseBrace` (14), `trailingData` (15), `byteOrderMark` (16). `found` is
meaningful only for `unexpectedByte`; `literal` only for `badLiteral`.

## 3. Frozen native entry contract

P1 links below the Lean adapter, at the ordinary Zig staging entry. It does not
link the Lean runtime and does not call `leanllvm_json_tape_native`.

### 3.1 Call and ABI

```zig
leanllvm_json_tape_flat_zig(
    data: [*]const u8, n: u64,
    max_input: u64, max_depth: u64, max_tokens: u64,
    rec: [*]u64, cap: u64,
    out: *TapeOutcome) u64;
```

```zig
TapeOutcome = extern struct {
    status: u64, reason: u64, found: u64, lit: u64, offset: u64, count: u64,
}; // 48 bytes, six 64-bit words, layout asserted at compile time
```

* `data` is borrowed for the duration of the call. The producer copies the
  document into its own padded window for staging, but the packed records' spans
  index `data`; the materializer must keep the caller's `bytes` object alive
  until the last span is read. Candidate A therefore holds the input reference
  through materialization; nothing keeps a second copy.
* `rec` is `cap` 64-bit words, 8-byte aligned, owned by the caller. The producer
  writes at most `n` records.
* The Python extension calls with `cap = n` and the pinned limits. When
  `cap >= n` and `max_tokens >= n`, the flat staging run is taken; otherwise the
  entry delegates to the general producer `leanllvm_json_tape`. With
  `maxTokens = maxInput = 1048576` and `n <= maxInput`, the delegation condition
  `max_tokens < n` is false, so an in-limit call is always the flat run.
* `n > max_input` or `n > 2^30 - 1` is reported as status 2 with `offset = n`.
  The delegation test runs first, so at the pinned limits
  (`max_tokens = maxInput`) every `n > maxInput` delegates before the flat
  entry's own bound check, and the general producer applies the same check
  before its staging. For `n <= maxInput` the flat check cannot fire, because
  `input_bound = 2^30 - 1 > maxInput`. The flat entry's own status-2 return is
  therefore reachable only when the caller passes `max_tokens >= n` with
  `n > max_input`, or `n > 2^30 - 1`; at the pinned limits the refusal is
  always the delegated producer's. The observable outcome is the same:
  status 2, `offset = n`, `rec` untouched.
* The return value is `out.status`; the fields are the result. On success
  `count` records are valid and `reason = found = lit = offset = 0`. On refusal
  `count = 0` (the producer initializes all fields first).
* Status 5 is the producer's single staging `malloc` failing (or an impossible
  extent overflow). It is not a refusal; the Python entry turns it into
  `MemoryError`.
* `max_depth` and `max_tokens` are passed through; `max_input` is the pinned
  `Limits.default.maxInput`. A length limit is status 2; a depth or capacity
  limit is status 3 or 4; a syntax refusal is status 1 and never a limit.

### 3.2 Record encoding

One little-endian 64-bit word per token, in document order:

```
bits  0..3   kind
bits  4..33  start byte offset
bits 34..63  stop byte offset
```

The input bound (< 2^30) guarantees no span truncates. Kinds and spans:

| kind | token | span |
| --- | --- | --- |
| 0 | `[` | punctuation span |
| 1 | `]` | punctuation span |
| 2 | `{` | punctuation span |
| 3 | `}` | punctuation span |
| 4 | `,` | punctuation span |
| 5 | `:` | punctuation span |
| 6 | null | keyword span |
| 7 | true | keyword span |
| 8 | false | keyword span |
| 9 | number | number lexeme span |
| 10 | string | span including the quotes |

The record is punctuation and scalar structure only. A string span covers both
quotes, so its body is `start + 1 .. stop - 1`; a punctuation span is one byte;
a number span is exactly the lexeme. Strings still need unescaping and numbers
still need conversion; the builder does both from the source span. A record
outside 0..10 is a producer invariant violation and is never produced by this
pin.

### 3.3 Source revision and build composition

The pin is `78e89777f156973534a9df19e5dc9d61dc3ff913` (full commit id; `HEAD` of
the specification worktree). The extension compiles these units from the
checkout, plus the walk unit from the pinned kernel tree, with the pinned Zig
build flags:

| Unit | Symbol(s) it must define |
| --- | --- |
| `Zigolean/ReleaseFast/Export/tape_flat.zig` | `leanllvm_json_tape_flat_zig` |
| `Zigolean/ReleaseFast/Export/tape_s1.zig` | `leanllvm_json_s1_masks` |
| `Zigolean/ReleaseFast/Export/tape_escape.zig` | `leanllvm_json_escape_list` |
| `Zigolean/ReleaseFast/Export/tape_utf8.zig` | `leanllvm_json_utf8` |
| `Zigolean/ReleaseFast/Export/tape_helpers.zig` | the walk's three helpers |
| `Zigolean/ReleaseFast/Export/tape_fallback.zig` | `leanllvm_json_tape` (the delegation target) |
| `Zigolean/ReleaseFast/Export/tape_entry.zig` | `leanllvm_json_entry_*` |
| pinned `kernel/json/zig/walk_matched.zig` (imports `walk.zig`) | `leanllvm_json_zig_walk_val_nopol`, `leanllvm_json_zig_walk_val_pol`, `leanllvm_json_zig_walk_empty` |

The walk unit is the one build input not in this checkout. The pinned Lean-LLVM
kernel tree is the `89250da` tree, and `source-verification/SHA256SUMS` pins
`kernel/json/zig/walk.zig` at `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845`
and `kernel/json/zig/walk_matched.zig` at
`0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5`. The build
scripts compile it from that tree with `-I <pinned kernel>/kernel/json`, and its
object defines the three symbols `tape_flat.zig` calls. The tracked copy under
`json-surface/checks/kernel/json/zig/` is not the build input and cannot stand
in for it: its `walk.zig` is the `beb66c7` model revision at
`7dd566c280a58ea7a8c3f677353ddd9a1ee5a82b494ccd7edc5b61800baa4c1b`, not the
pinned `586c1711…`, while its `walk_matched.zig` alone matches at
`0f1b2283…`. Zig resolves `@import("walk.zig")` from the importing file's
directory, so compiling the tracked `walk_matched.zig` would silently pull the
wrong core. Only the pinned tree's pair is a build input.

`tape_native.zig` and the pinned C adapter are **not** part of the extension:
they exist to bind the Zig producer to the Lean runtime. The module initializer
is the extension's own C or Zig entry, not `tape_abi.c`.

Build flags for each object are the pinned release configuration:

```
zig build-obj <unit> -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul \
  -O ReleaseFast -fPIC -fcompiler-rt
```

The target is x86-64-v3 with PCLMUL. A baseline-x86-64 wheel is not claimed at
P0/P1; it needs either a portable baseline or guarded runtime dispatch and is a
P4 distribution decision. The per-file blob identities at this pin are:

| File | Git blob |
| --- | --- |
| `tape_flat.zig` | `07364389530d851bb23d3141a5df0cc7368bb5d5` |
| `tape_native.zig` | `29e10833ca8280f8ed9d208e80bd1ee423f5e72c` |
| `tape_entry.zig` | `5f7429bc4f1e76e602cc189cb565560be489e6e2` |
| `tape_s1.zig` | `5e5ab22d85eb0f83153ae79a75a0b2f4e837390e` |
| `tape_escape.zig` | `1664c4011f7c4b75bb5af612276cc33c6330ba57` |
| `tape_utf8.zig` | `4d7efb11be9c914da209e9259ad68a79842c3f1f` |
| `tape_fallback.zig` | `8ec6098f26d460813035fb63827c62b9c0d36e27` |
| `tape_helpers.zig` | `5075e7b0e0fc2baf20233de23012ed55069f375f` |
| `vendor/.../ParseNative.lean` | `25a8e04ccd0ac6d86d05b7ea7bcd75e8e1c39779` |
| `vendor/.../Parse.lean` | `9cb37b5dbd92f53752921f6d9240cfeb37f2b184` |

The Lean vocabulary the target types use (`Token`, `Tape`, `ParseError`,
`Limits`, `NativeTape`, `parseBytesNativeTape`, `NativeTape.tokens`) is at the
same pin. The producer's own rationale and the measured flags are in
`Zigolean/ReleaseFast/Export/tape_flat.zig` and
`Zigolean/ReleaseFast/Benchmark/RECORD.md`.

### 3.4 The Python entry's promise versus exact Lean diagnostics

Two different statements are easy to conflate, so P0 freezes both:

1. **The Python entry's promise.** On refusal `loads` reports the *producer's*
   `(status, reason, offset, found, lit)` from the header, translated by the
   table above. This is a claim about the Zig producer's own outcome.
2. **Exact Lean diagnostic parity.** The Lean entry `parseBytesNativeTape`
   replays `parseBytes` on a refusal and returns the reference `ParseError`
   verbatim (`decodeNativeOut`). Its reason, payload, offset and the precedence
   between a syntax refusal and a limit outcome are the reference's by
   construction. That parity is *not* implied by using the raw header.

The Python entry therefore makes no exact-Lean-parity claim. A future P-Δ
theorem would need: for every input at these limits, if the producer refuses,
then the replay refuses, and the reference's `ParseError` (its `Reject`
constructor, payload and offset) equals the header's `(status, reason, offset,
found, lit)` under the table above. If the replay *accepts* on a producer
refusal, `decodeNativeOut` falls back to `producerRefusal`, so P-Δ must also
exclude that case or account for the fallback. The existing differential is
evidence for this on its corpus; it is not a theorem. If P1 later links the
Lean adapter instead, statement 1 would be replaced by statement 2, and the
no-Lean-runtime packaging constraint would have to be revisited.

## 4. CPython API ownership table

The binding is stated per call. "Borrowed" arguments are not consumed; "owned"
is a reference this invocation holds; "stolen" is the caller's reference passing
to CPython in every outcome. `success` and `error` describe what the caller must
do with *its* references after the call.

| API | Success | Error | Exception on error | Caller action after success | Caller action after error |
| --- | --- | --- | --- | --- | --- |
| `int PyList_Append(list, item)` | list retains a new reference to `item`; returns 0 | returns -1; list unchanged | yes (`MemoryError` on growth) | release the `item` temporary | release the `item` temporary |
| `int PyDict_SetItem(dict, key, value)` | dict retains new references to both; duplicate key replaces the value in place; returns 0 | returns -1; dict unchanged | yes | release both the `key` and `value` temporaries | release both temporaries |
| `PyObject *PyList_New(n)` | new list, n `NULL` slots, refcount 1 | returns `NULL` | yes (`MemoryError`) | fill every slot before exposing the list | nothing to release |
| `int PyList_SetItem(list, i, item)` | slot `i` holds `item`; returns 0 | returns -1; **`item` is stolen even on error** | yes for out-of-range; allocation cannot fail here | do **not** release `item` | do **not** release `item` |
| `void PyList_SET_ITEM(list, i, item)` (macro) | stores `item`, steals it, does not release the old slot | no result; no error checking; caller must have a valid slot | n/a | do **not** release `item` | n/a |
| `PyObject *PyDict_New()` | new empty dict, refcount 1 | returns `NULL` | yes (`MemoryError`) | own it | nothing to release |
| `PyObject *PyUnicode_FromKindAndData(kind, data, n)` | new `str`, refcount 1 | returns `NULL` | yes (`MemoryError`) | own it | nothing to release |
| `PyObject *PyLong_FromString(s, end, 10)` | new `int`, refcount 1 | returns `NULL` | yes; digit limit is `ValueError` | own it | nothing to release |
| `double PyOS_string_to_double(s, end, NULL)` | the parsed double; no object, no reference | with `NULL`, overflow returns `±HUGE_VAL` (`±inf`) and sets no exception; when no conversion is possible it returns -1.0 and sets `ValueError`; a partial conversion returns the parsed prefix and leaves `end` at the first unconsumed byte | only the no-conversion case | require `*end == '\0'`, then wrap with `PyFloat_FromDouble` | release temporaries |
| `PyObject *PyFloat_FromDouble(d)` | new `float`, refcount 1 | returns `NULL` | yes | own it | nothing to release |
| `PyBytes_AsStringAndSize(obj, &s, &n)` | borrowed pointer valid while `obj` is alive | returns -1; sets `TypeError` | yes | none | none |
| `PyErr_Fetch` / `PyErr_Restore` | takes/returns owned exception triple | n/a | n/a | restore exactly once | restore exactly once |
| `PyErr_SetString` / `PyErr_NoMemory` | sets the indicator | n/a | n/a | n/a | n/a |
| `Py_INCREF` / `Py_DECREF` / `Py_XDECREF` | refcount mutation, no result | n/a | n/a | n/a | n/a |

Derived rules the builder must obey:

* **Two temporary conventions, two wrapper signatures.** A retaining call
  (`PyList_Append`, `PyDict_SetItem`) leaves the caller owning its argument
  references, so the step releases them after the call. A stealing call
  (`PyList_SetItem`, `PyList_SET_ITEM`) takes them even on failure, so the step
  must not release them. The Zig wrappers are distinct types, not one
  `call(comptime api, ...)` with a boolean: the ownership obligation is in the
  signature.
* **Exact-size lists stay private until full.** `PyList_New(n)` leaves `NULL`
  slots. If any fill or child construction fails, the list is never exposed;
  the failure path releases it with `Py_DECREF`, and list deallocation handles
  the unfilled slots with `Py_XDECREF`.
* **Dict replacement releases the old value.** `PyDict_SetItem` drops the dict's
  reference to the previous value of a duplicate key; the caller's key and value
  references are unaffected.
* **Exception preservation around cleanup.** The refcount calls (`Py_DECREF`,
  `Py_XDECREF`) can run arbitrary deallocators and must not be assumed not to
  touch the error indicator; `PyObject_Free` only releases raw memory and runs
  none. Before cleanup the active exception
  is fetched with `PyErr_Fetch`; after cleanup it is restored with
  `PyErr_Restore`. A failure with no active exception becomes `MemoryError` only
  where the failed call is an allocation.
* **Borrowed input, owned output.** The input reference belongs to the caller;
  `loads` holds the argument reference for the call and never returns a view into
  the input. The returned root is one new reference, transferred to the Python
  caller.
* **Ownership is logical, not a count observation.** Cached, interned and
  immortal objects may have counts the model never predicts; the obligations
  above are about whether *this invocation* owns a reference and must release
  it.

## 5. Builder obligations

The builder keeps an explicit stack of private container frames, innermost at
the head:

* an array frame names its list object and denotes the sequence built so far;
* an object frame names its dict and holds the pending decoded key as an owned
  temporary until `PyDict_SetItem` retains it.

A completed child is inserted into the parent; the root is transferred only at
commit. An owned temporary remains the invocation's until it is explicitly
released: after a retaining call the value is briefly both in the container and
in the temporary set, and the release step removes the second reference. A
stealing call removes it from the temporary set at once. Candidate A builds
after the tape is
complete; candidate B builds during the walk. Both use the same frame stack,
the same temporary registry and the same unwind; only the timing differs.

Exact-size allocation is allowed only when the child count is known from the
record stream before the container is built. Such a list uses
`PyList_New(count)` and `PyList_SetItem`, obeys the steal convention, and charges
its counting pass to that variant. The growing-list path uses `PyList_Append`
and the retain convention.

## 6. Lean target types

Three declaration modules plus the axiom report, no proofs, no `sorry`, no new
axioms. The target declarations are
`def : Prop` in the repository's existing target style
(`ReleaseFast/Public/Target.lean`); `Value.lean` and `Ownership.lean` define the
value and state types those targets mention, and `ParserPremises` is the one
premise structure.

| Module | Contents |
| --- | --- |
| `Zigolean/Python/Value.lean` | `PyStr` (code points), `PyValue` (`none`, `bool`, `int`, `float`, `str`, `list`, `dict`), `PyDict.insert` (last value, first position), `numberHasFloatSyntax` |
| `Zigolean/Python/Ownership.lean` | `PyErr`/`PyErrKind`, `ObjId`, `Heap` and its views, `Frame`, `State` (heap, frame stack, temporaries, exception, root), `CallerFrame.framed` |
| `Zigolean/Python/Target.lean` | `ParserPremises`, `ParserTarget`; `ArrayAppendSuccess`/`Failure`; `ExactListSetSuccess`/`Failure`; `DictSetSuccess`/`Failure`; `AllocSuccess`/`Failure`; `NestedAppendSuccess`, `NestedUnwind`; `DocumentSuccess`/`Failure` |
| `Zigolean/Python/Checks.lean` | the `#print axioms` report for the twenty-two selected declarations above and their supporting values |

The array-append targets quantify over two states, the caller frame, the array
and child identities, the old element sequence and the child denotation.

* `ArrayAppendSuccess` requires the child to be an owned temporary in the
  pre-state, the list's denotation to be `before ++ [v]`, the temporary set to
  become `s.temps.erase child`, the exception clear, the frame stack and
  unpublished root unchanged, and the caller's sentinel framed.
* `ArrayAppendFailure` requires the same list denotation, the child's temporary
  to be in the pre-state and erased in the post-state, the failing call's
  exception active, and frames, root and caller frame untouched.
* `ExactListSetSuccess`/`Failure` differ only in that the child leaves the
  temporary set in both outcomes, encoding the steal-on-error convention.
* `DictSetSuccess` replaces `before` by `before.insert k v` and releases both
  argument temporaries; `DictSetFailure` leaves the dict unchanged and releases
  both.
* `AllocSuccess` adds a fresh id with the new denotation to the heap and the
  temporary set; `AllocFailure` leaves heap and temporaries unchanged with
  `MemoryError` active.
* `NestedAppendSuccess` fixes frames `[list inner, object outer (some pending)]`
  with the innermost frame at the head, requires the pending key's object id to
  denote the given string, to be an owned temporary and to differ from the
  child, preserves both `outer`'s and the pending key's denotations, and erases
  only the child temporary.
  `NestedUnwind` releases every frame and temporary and publishes no root.
* `DocumentSuccess`/`DocumentFailure` are the commit rule: one owned root with
  no temporaries, or no root with every temporary released.

`ParserPremises` restates the accepted native tape, the reference `Tape`, the
identity of both with the input bytes, token and count agreement and the
`16 + 8 * count` extent, using the frozen vocabulary. `ParserTarget` aliases
`Zigolean.ReleaseFast.Public.publicTargetAt`. A builder composition takes the
premises as hypotheses; it neither reproves nor weakens them, and it does not
reopen the parser projection.

The CPython API behaviour above is **assumed** by the later theorem; the
obligation shapes are the Lean definitions in `Target.lean`. `State`
deliberately models logical ownership only.

## 7. Second-client falsification plan

The reuse claim is tested outside JSON, against a client with no JSON syntax,
tape or parser: a Zig/Python extension routine that turns a sequence of typed
key/value pairs into a Python dict, including repeated keys and injected
failures. Its only foreign operations are the same selected CPython calls.

### 7.1 Falsification cases

| Case | What must be reused unchanged |
| --- | --- |
| Two pairs with equal decoded keys | `PyDict.insert`: first position, last value |
| Key bytes from a caller-owned buffer | borrowed-view rule: read while the owner is live and the range valid |
| Failure after the key is constructed, before dict set | owned-reference rule plus unwind; key temporary released, exception preserved |
| Failure after the value is constructed | both key and value temporaries released, dict unchanged |
| Failure at dict set (non-dict handle, `SystemError`) | retain convention: both temporaries stay the caller's, then released by cleanup |
| Failure at key allocation | `MemoryError` with no temporaries added |
| Same child object inserted into two dictionaries | owned-reference model permits sharing; the frame rule must not claim exclusive ownership of a child's denotation |
| Caller sentinel across success and failure; caller keeps the input alive | sentinel frame preservation and the input-lifetime premise |

If a case needs a different signature, a new rule, or a weakened frame, the
shared law fails and the result is recorded as a falsification, not patched into
the JSON client.

### 7.2 Proof-cost ledger

Three rows are reported separately. The **client ledger** is the second
client's own proof body (lines after `:= by`, and tokens), its new rules and its
transitive helpers. The **control** is the independent helper-lemma re-proof.
The **total ledger** is the deduplicated framework and adapter cost, counted
once, as a maintenance and trust metric. A one-client
break-even is not a veto; a law earns a place in the shared layer only when the
second client uses it with unchanged semantics.

| Law | Second-client use | Client body lines | Client tokens | New rules | Transitive helpers | One-time soundness cost | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Borrowed span view | key bytes read while the caller's buffer lives | not measured (P3) | not measured | expect 0 | `Heap.lookup`/`preserves` | none beyond the existing frame laws | open |
| Owned reference: retain vs steal | append, dict set, replacement | not measured (P3) | not measured | expect 0 | `State.temps`, release step | target types already separate the two conventions | open |
| Private partial construction commits or unwinds | key-then-value; injected failures | not measured (P3) | not measured | expect 0 | `NestedUnwind`, `DocumentFailure` | unwind preserves the exception and frame | open |
| Framed caller resource | sentinel framed; caller keeps the input alive across nested construction | not measured (P3) | not measured | expect 0 | `CallerFrame.framed` | frame is part of every target today | open |

**Control arm.** A second author re-proves the same postcondition with ordinary
helper lemmas and no shared law. Its client proof body is the baseline; the
difference against the shared-law proof is the law's measured payoff, or cost.
The control is textually independent and may not call the target predicates.

**Total ledger.** The deduplicated transitive dependency closure of the second
client's proof and its runtime adapter (shared framework, contract records,
imported modules), counted once, is a separate artifact. It is a maintenance
and trust metric and is not charged to the client.

| Ledger | Artifact | Metric |
| --- | --- | --- |
| Client | second client's own proof bodies | lines after `:= by`, tokens, new rules |
| Control | independent helper-lemma re-proof | the same metrics |
| Total | deduplicated dependency closure | declarations, lines and tokens counted once |

Counting rules: body lines count from `:= by` to the end of the declaration;
tokens count the same range; duplicate helper pairs inside the named scope are
counted once; term-mode aliases count as zero body lines. The P3 measurement
fills the rows and the control from the second client's actual proof, records
the total-ledger artifact, and records any rule that had to change. Domain facts
that must stay client-local, not shared: Unicode unescaping, number grammar and
the digit limit, JSON key decoding and equality, JSON member order, and parser
refusal names and offsets. The CPython dict insertion rule (`PyDict.insert`,
first position and last value) is the shared definition both clients must use
unchanged; it is not one of the four measured laws.

## 8. Evidence at P0

* `git rev-parse HEAD` in the specification worktree:
  `78e89777f156973534a9df19e5dc9d61dc3ff913`, matching the brief's pin; the
  checkout is detached, has no tracked modifications, and carries the five
  deliverables as untracked files.
* Remote kernel work on the Python-spike worker, on the final bytes recorded
  below: `nix develop -c lake build Zigolean.Python.Checks` exit 0,
  `Build completed successfully (146 jobs)`, with `Zigolean.Python.Target`
  rebuilt as a dependency; `nix develop -c lake env lean
  Zigolean/Python/Target.lean` exit 0 with no diagnostics. An earlier 145-job
  build of `Zigolean.Python.Target` preceded the final `NestedAppendSuccess` and
  `AllocSuccess` conjuncts and is not the final-bytes run.
* Final Lean file sha256: `Value.lean` `f2b5dd3a…`, `Ownership.lean`
  `0c0f720a…`, `Target.lean` `954da251…`, `Checks.lean` `0da9add7…`.
* `lake build Zigolean.Python.Checks` (the untracked
  `Zigolean/Python/Checks.lean`, which `#print axioms` the twenty-two selected
  declarations) completed with 146 jobs and printed: `PyStr`, `PyValue`,
  `PyDict.insert`, `PyErr.memory`, `Heap.lookup`, `Heap.set`,
  `CallerFrame.framed`, `AllocSuccess`, `AllocFailure`, `NestedUnwind`,
  `DocumentSuccess` and `DocumentFailure` depend on no axioms;
  `numberHasFloatSyntax` depends on `propext`, `Classical.choice` and
  `Quot.sound`; `ParserPremises` and `ParserTarget` depend on `propext` and
  `Quot.sound`; the remaining `Prop` targets depend on `propext`. All are
  inside the repository's allowed set, and no declaration introduces an axiom of
  its own.
* No local build was run.

## 9. Open items and non-claims

* Exact Lean diagnostic parity is not claimed; it is the separate P-Δ statement
  in §3.4.
* The wheel, symbol audit and clean-environment install are P1.
* The exact-size variant and candidate B are target types and a plan only; no
  implementation is frozen here.
* Baseline-CPU portability, other Python versions and the Limited API/abi3 are
  P4 decisions.
* The proof of any target, and the CPython contracts as assumptions, are P3.
* The second client's measured ledger is P3; P0 supplies the cases and the
  counting rules.
