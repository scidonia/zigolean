# A distributable Python JSON decoder written in Zig

## Decision and first deliverable

Build a CPython extension whose parsing and object-construction code is written in Zig. A single Python call accepts immutable UTF-8 bytes and returns ordinary Python values. Zig decides when to construct each value and calls the public CPython C API directly; CPython supplies the storage, reference-counting and destruction conventions for its built-in objects. Zig owns the temporary parser buffers and construction stack. No Python loop or callback runs per token.

Deliver a wheel, a benchmark of that installed wheel, and one Lean theorem about a real construction path. The engineering question is whether streaming construction improves end-to-end decoding. The proof question is which laws about acquiring, transferring, framing and releasing resources pay for themselves in a second client.

Proposed Python surface (working package name):

```python
from zigolean_json import loads
value = loads(b'{"items":[1,true,null]}')
assert type(value) is dict and value["items"] == [1, True, None]
```

## 1. Reuse the parser below the Lean adapter

Pin the first experiment to Zigolean `78e8977` and record the actual build revision with each result. The current Lean adapter constructs a Lean object, calls `leanllvm_json_tape_flat_zig`, and invokes a Lean panic for native OOM. Link the Python extension at the ordinary Zig staging/parser interface below that adapter. Pass input pointer, length, capacity and limits and receive status, diagnostic, count and ordered records. Route an allocation failure to Python's `MemoryError`. Audit link symbols from the wheel for unexpected Lean runtime and legacy parser dependencies.

The existing records are 64-bit words containing a kind and two 30-bit source offsets. They describe punctuation and scalar spans in document order. Strings and numbers still need conversion. Freeze the span conventions, string unescaping, numeric policy and error behavior at this boundary. In particular, the Lean public parser can replay a refusal to obtain a precise diagnostic. Explicitly specify what the Python entry promises from the Zig outcome; exact Lean error parity would require its own correspondence.

[Zig staging entry](https://github.com/scidonia/zigolean/blob/78e8977/Zigolean/ReleaseFast/Export/tape_flat.zig) · [Lean adapter](https://github.com/scidonia/zigolean/blob/78e8977/Zigolean/ReleaseFast/Export/tape_native.zig) · [Record vocabulary and order](https://github.com/scidonia/zigolean/blob/78e8977/vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean)

## 2. Compare two construction paths

| Candidate | Implementation | What it measures |
|---|---|---|
| A · fold the tape | Parse one document with the current Zig producer. On success, scan the packed records once and allocate Python values as each record is consumed. Hold the input bytes alive through the last span access. | Fastest route to a working wheel; isolates materialization costs from parsing and avoids an intermediate Zig DOM or Python token list. |
| B · construct during the walk | Add a compile-time-selected Zig consumer at the existing record-emission sites. Send events directly to the same builder, including reachable fallback paths. Keep the tape consumer as a reference. | Measures the effect of eliminating the complete intermediate tape against the cost of constructing objects before the final verdict. |

Both candidates accept a complete input document. Candidate B streams **object construction** while the existing staging pass can still use whole-document scratch. Both return the root only after final acceptance. The returned graph necessarily occupies memory proportional to its contents. Incremental input from a socket or file is a separate capability: it needs parser state and span lifetime rules across chunks, including splits inside a UTF-8 sequence, escape or number. Keep those claims separate in the benchmark and package description.

Start with an explicit stack of private container frames. Each object frame holds a dict and possibly a pending decoded key. Each array frame holds a list. A completed child is inserted into its parent, with a single root transferred to the caller at commit. Use growing lists in the first streaming implementation. Try exact-size allocation only when a reliable child count is available; charge any counting pass to that variant. A list allocated with unfilled slots must stay private until all slots have been initialized. Keep the GIL for Python object operations. Start with exact immutable bytes to keep borrowed input stable. Independently time any later GIL release around pure Zig parsing.

## 3. Freeze Python value semantics and ownership

| JSON input | Proposed Python behavior |
|---|---|
| Object, array, null and booleans | Produce exact built-in dict and list, None, True and False. Duplicate decoded keys use the last value and preserve the original insertion position. Test escaped and literal spellings of the same key. |
| String | Decode JSON escapes and UTF-8, including surrogate pairs, once into the Python string value. Test embedded NUL, malformed sequences, lone surrogates, and the parser's raw-noncharacter policy explicitly. Use length-aware constructors. |
| Number | Produce a Python int for integer syntax and float for fraction/exponent syntax. Test large integers, the configured digit limit, negative zero, rounding and exponent overflow. Freeze overflow behavior against a named reference policy before timing. Avoid an intermediate machine integer on the large-integer path. |
| Refusal, limits, allocation failure | Specify a decode exception with documented reason and byte offset where available, a documented limit outcome, and MemoryError on allocation failure. Include trailing garbage and late refusal after building nested values. |

Model the handful of foreign operations actually selected. Constructors return an owned reference or signal an error. On successful `PyList_Append`, the list retains the child and the caller releases its temporary owned reference; on failure the caller still owns that temporary. `PyDict_SetItem` likewise leaves the caller responsible for its key and value references, including replacement. If an exact-size variant uses `PyList_SetItem`, that API steals the item even on error. Use distinct Zig wrapper signatures for these conventions. Model logical ownership obligations, rather than a numeric reference-count observation for cached or immortal values. Every failure path must clean up temporaries while preserving the active Python exception. Python values that escape the call own their data independently of Zig scratch and the input lifetime.

[CPython lists](https://docs.python.org/3/c-api/list.html) · [Dictionaries](https://docs.python.org/3/c-api/dict.html) · [Object allocation domains](https://docs.python.org/3/c-api/memory.html)

## 4. Ship and measure before expanding the proof

1. **Build one real wheel first.** Proposed first target: regular GIL-enabled CPython 3.12, Linux x86-64, a version-specific wheel. Use a PEP 517 build backend that invokes the pinned Zig build and bundles the extension with its CPython module initializer. Build against a declared manylinux platform, inspect external symbols and dynamic dependencies with auditwheel, and install with pip into a fresh environment without Lean, Zig or a compiler. Exercise import, nested decode and failure from outside the checkout.
2. **Make the CPU contract distributable.** The current performance build targets x86-64-v3 with PCLMUL. A generic x86-64 wheel needs a portable baseline or guarded runtime dispatch to supported specializations. Test on a baseline CPU as well as the benchmark host. Expand platforms and Python versions once the first wheel passes. Consider abi3 after auditing all selected APIs and measuring the Limited API build.
3. **Run an end-to-end comparison.** On the same machine and input bytes, time installed A and B against Python's `json.loads` and a pinned fast native decoder such as `orjson.loads` on their shared policy subset. Also measure parse-to-tape only, construction from a prebuilt tape, and the fused path. Report bytes/s, latency/stability, peak process RSS in fresh workers, tape and scratch bytes, and counted constructor calls or allocations with the metric labeled. Run allocation instrumentation separately from timed builds. Measure object destruction consistently, either inside every timed loop or as a separate phase for all contenders.
4. **Use inputs that distinguish the designs.** Run the repo corpus plus deeply nested arrays, wide objects, repeated keys, escaped strings, long numbers and documents that fail near the end. Compare typed results recursively, including dict order, so Python's equality of True and 1 cannot mask errors. Record full errors on policy cases. Record wheel hash, flags, CPU, interpreter, corpus and repetitions. Adopt B if it improves the declared throughput or memory objective beyond run-to-run noise at acceptable latency; otherwise ship A as the candidate and report what dominates. The earlier parser-only performance gate measures a different operation.

[Python binary extension packaging](https://packaging.python.org/en/latest/guides/packaging-binary-extensions/) · [CPython ABI choices](https://docs.python.org/3/c-api/stable.html) · [Existing build flags](https://github.com/scidonia/zigolean/blob/78e8977/Zigolean/ReleaseFast/Release/RELEASE.md)

## 5. Proof spike · can the next foreign-runtime client reuse the laws?

**First theorem.** Freeze a Lean type for the Zig builder's array-append path with an already constructed child, then its use inside a nested document. Quantify over admissible initial states, child values, disjoint caller resources, and permitted foreign-call outcomes. On success the array denotes the old sequence extended by exactly that child. On failure the builder discharges its temporary ownership obligations, preserves the exception and the caller's framed resources, and publishes no root. Relate the theorem to the selected Zig body. Treat CPython's API contracts as explicit assumptions. Preserve the existing parser premises when composing with the producer.

| Candidate reusable law | Second application that can falsify the abstraction |
|---|---|
| A borrowed view can be read while its owner remains live and the accessed range stays valid. | Source bytes for a numeric span, then a different span for a key or string. |
| Creating an owned reference introduces one obligation; an operation that retains a reference and an operation that steals it have distinct success and failure rules. | List append, followed by dict insertion and duplicate-key replacement. The caller must track both key and value temporaries. |
| Private partial construction can commit one owned result or unwind its registry of owned resources. | Inject failure after a key has been decoded and again after a nested child has been built. |
| A resource outside the operation's footprint survives composition. | Frame a caller-owned sentinel and the immutable input across nested construction and unwind. Use an owned-reference model that permits shared children. |

Give the failure model a nondeterministic failure choice at each fallible foreign call, subject to that API's contract. Specify cleanup in terms of references owned by this invocation and temporary Zig allocations. A reachable Python object or shared singleton may legitimately survive cleanup. Keep domain-specific laws for Unicode decoding, numbers, dict order and duplicate keys in the client.

**Test reuse outside JSON.** Freeze the rules after list construction. Give a second author a small Zig/Python extension routine that turns a sequence of typed key/value pairs into a Python dict, including repeated keys and injected failures. Its input has no JSON syntax, tape or parser. Re-prove the same postcondition with ordinary helper lemmas as a control. Count client proof lines/tokens, new rules, transitive helpers and one-time soundness cost. A law earns a place in Zigolean's shared layer when a second client actually uses it with unchanged semantics. CPython-specific reference rules belong in a runtime adapter until a second backend demonstrates wider reuse.

**Integration target.** For every admitted byte string and resource-sufficient run, the selected Zig path terminates and returns one owned Python root denoting the specified JSON-to-Python mapping, or the specified refusal. For modeled resource failures, prove cleanup and the corresponding exception. No partial root escapes. For the fused variant, prove that its event sequence on accepted input agrees with the existing ordered tape and that late refusal unwinds. If a target is false, record a minimal counterexample before revising it. Distinguish the checked Zig source theorem, trusted CPython contracts/compiler fidelity, and tests on the exact wheel.

## Handoff sequence

| Milestone | Evidence to hand over |
|---|---|
| P0 · API and ownership | Frozen value/error policy, native entry and source revision, API ownership table, and Lean target types. |
| P1 · usable package | Installable wheel for the declared platform, Python usability tests, parse-only and materialization timings. |
| P2 · streaming decision | Candidate A/B comparison, invalid-input cleanup tests, memory profile and chosen path. |
| P3 · proof result | Kernel-checked success/failure theorem on a pinned Zig body, assumptions, held-out client and proof-cost comparison. |
| P4 · distribution candidate | Rebuild and install the chosen wheel in clean CI, re-run the corpus and performance measurements against its hash, and document supported Python/CPU/platform combinations. |

Packaging and benchmark setup can proceed alongside the ownership signatures. Do the substantial proof after measuring P1/P2. The spike succeeds if it produces a usable wheel and a defensible decision about which laws to share, even if tape folding wins or the reusable law set is small.
