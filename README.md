# Zigolean

![Zigolean](assets/zigolean.png)

**A Lean model of a practical Zig subset: executable semantics, contracts, and machine-checked proofs for code you also run with stock Zig.**

The subject of this repository is the model, not the JSON parser. You write a
small systems kernel in real Zig spelling, state its contract in Lean, and prove
the contract from the model’s operational semantics. The JSON parser is a worked
example that drives the model at scale and is benchmarked separately.

## A Zig function and its Lean contract

[`examples/zig/kernels/packNonzero.zig`](examples/zig/kernels/packNonzero.zig):

```zig
pub fn packNonzero(src: []const u8, dst: []u8) usize {
    var i: usize = 0;
    var k: usize = 0;
    while (i < src.len) {
        const b = src[i];
        if (b != 0) {
            dst[k] = b;
            k = k + 1;
        }
        i = i + 1;
    }
    return k;
}
```

The contract in [`Zigolean/Theory/Source/PackNonzero.lean`](Zigolean/Theory/Source/PackNonzero.lean)
is ordinary Lean (abridged here):

```lean
structure PackPre (srcId dstId srcLen dstLen : Nat) : Prop where
  distinct : srcId ≠ dstId
  capacity : srcLen ≤ dstLen
  srcLenLt : srcLen < 2 ^ 64
  dstLenLt : dstLen < 2 ^ 64

/-- Loop invariant, indexed by the variant `srcLen - i`. -/
def PackInv ... (n : Nat) (l : Env) (h : Heap) : Prop :=
  ∃ i k, i ≤ srcLen ∧ k = countNZ f i ∧ k ≤ dstLen ∧
    l = env k i ... ∧ h = heapAt ... i k ... ∧ n = srcLen - i

/-- Return, written prefix, untouched suffix, and source frame. -/
def PackPost ... (v : Value) (h : Heap) : Prop :=
  v = .scalar (.usize (UInt64.ofNat (countNZ f srcLen))) ∧ ...

def packNonzeroContract ... : SourceContract where
  pre := fun l h =>
    PackPre ... ∧ l = kernelEnv ... ∧ h = heapAt ... 0 0 base
  post := fun v h => PackPost ... v h
  frame := R

theorem packNonzero_triple ... :
    SourceTriple (packNonzeroContract ...) packNonzeroBody

theorem packNonzero_satisfied ... :
    (packNonzeroContract ...).Satisfied start :=
  sourceTotalCorrect_of_sourceTriple
    (packNonzero_triple ...) ...
```

The public contract is the `SourceContract`; `SourceTriple` is bridged to
`SourceTotalCorrect` by `sourceTotalCorrect_of_sourceTriple`. `PackInv` is the
loop invariant used inside the proof, not the contract precondition. The proof
establishes return value, final heap, the untouched source allocation, and
existence of a finite execution together.

## A real pointer-arithmetic kernel

This is not a toy: it is the pinned JSON writer from `kernel/json/zig/walk.zig`,
parsed and resolved by the model (`Zigolean/Writer/PushRecSource.lean`):

```zig
inline fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {
    rec[@intCast(count.*)] = tag | (start << 4) | (stop << 34);
    count.* += 1;
}
```

The contract is about pointer arithmetic and aliasing, not just values
(abridged from `Zigolean/Writer/PushRecDefs.lean`):

```lean
structure PushRecPre ... where
  recMany : rec.many = true
  recWritable : rec.isConst = false
  countValue : Ptr.read? cnt h 0 = .ok k
  roomBound : room k capacity
  tapeExtent : ∃ a, h.lookup rec.alloc = some a ∧
    rec.offset + capacity * rec.elem.bytes ≤ a.extent
  prefix : TapePrefix h rec ws
  slotDisjointCount : ElemDisjoint rec k cnt 0
  prefixDisjointCount : PrefixDisjoint rec cnt k
  tagFits : tag < 2 ^ 4
  startFits : start < 2 ^ 30
  stopFits : stop < 2 ^ 30

structure PushRecPost ... where
  countAdvanced : Ptr.read? cnt h' 0 = .ok (k + 1)
  prefixRecords : TapePrefix h' rec (ws ++ [packedWord tag start stop])
  frame : HeapFrame h h'
    (fun id off => InElem rec k id off ∨ InElem cnt 0 id off)
```

`pushRec_total_correct` proves the parsed `pushRec` denotes this body and that
every state satisfying `PushRecPre` reaches a normal void completion with
`PushRecPost`: the record is written at `rec[k]`, the count advances, and every
byte outside that slot and count cell is unchanged. This is where pointer
arithmetic, allocation extents, disjointness, and frame reasoning meet. The
writer example is on the extended writer machine and carries its own pre/post;
it is not a core `SourceContract`.

*Infographic: [the same Zig source and abridged Lean contract](assets/pushrec-zig-lean-dark.png).*

## What the model lets you do

- **Model Zig code.** The supported surface is pinned in
  [`docs/spec/zig-surface.md`](docs/spec/zig-surface.md): local variables,
  pointers and slices, integer arithmetic, branches, counted loops, loads,
  stores, and calls in the supported fragment.
- **State a contract.** Preconditions, invariants, a variant for termination, an
  exit relation, and a postcondition are ordinary Lean propositions.
- **Prove total correctness.** Return value, final heap, unaffected allocations,
  and termination in a bounded number of steps are proved together, not assumed.
- **Compose proofs.** A proved function becomes a contract that callers use.
  Writer contracts, for example, state the exact bytes written and the frame
  condition preserved around them.
- **Watch it run.** The same kernels are ordinary Zig files under
  [`examples/zig`](examples/zig), and the differential harness compares recorded
  model behavior with stock Zig.

## How the model is built

| Layer | Role |
| --- | --- |
| Surface syntax | Zig-spelling AST with source spans and a pinned grammar |
| Elaboration | Names, types, coercions, and rejection of unsupported forms, yielding a typed core |
| Core | Explicit locals, heap, pointers, slices, and structured statements |
| Executable semantics | Small-step machine over configurations, frames, continuation resumption, and fuel |
| Heap/slice model | Allocations, access validity, byte-level writes, slice descriptors, and the generic byte/store/read and `HeapFrame` laws in `Zigolean/Semantics/Model/StoreFacts.lean` |
| Source proof calculus | Composition rules for sequence, branch, load, store, and the counted loop |
| Source contracts | First-class `SourceContract` pre/post/frame and the `SourceTriple` → `SourceTotalCorrect` bridge in `Zigolean/Theory/Source/Contract.lean` |
| Spatial frame core | `HeapFrame.mono` and the disjointness overlap witnesses in `Zigolean/Theory/Hoare/Spatial.lean` |
| Statement triples | Continuation-indexed `SSpec`/`STriple` with sequence, branch, loop, consequence, and frame rules in `Zigolean/Theory/Hoare/Triple.lean` |
| Denotational layer | IR machine and simulation lemmas connecting surface denotation to core evaluation |
| Writer contracts | Byte-level append/write contracts with frame preservation |

The proof style is deliberately ordinary: invariants over the machine state,
a decreasing variant for loops, case analysis at each language rule, and
composition of proved callers. The model is independent of LLVM. The paused
compilation path in `Zigolean/Lowering` is separate from the source semantics.

## Worked example: the JSON parser

The JSON parser is the largest application of the model, not the repository’s
purpose. Its Zig walk validates the document and emits a packed tape of token
kinds, spans, and count; the Lean reference parser defines what an accepted
document means and what refusals are exact.

- **Model and proof record:** [`RELEASE.md`](Zigolean/ReleaseFast/Release/RELEASE.md)
- **Public theorem:** `publicTarget_of_realization : NativeObjectRealization -> publicTarget`
- **Conditional assembly:** `publicTarget_of_sourceRealization` proves the same
  target per input under `SourceRealizationAt`: the failing branch uses
  `NativeObjectModeledAt`, the common branch uses `CommonProducerAt` with
  `ProducerResultAt`, and `AdapterReturns` is derived. It does not claim
  unconditional `NativeObjectRealization`; the remaining first gap is a total
  producer result read from `producedExecution`.
- **Result:** per-input soundness, bounded completeness, exact refusal, ordered
  tokens, and the `16 + 8 * count` extent, under the stated native-object
  realization and compiler-fidelity boundary.
- **Parser sources:** [`Zigolean/ReleaseFast`](Zigolean/ReleaseFast)
- **Surface specification:** [`json-surface/spec/zig-surface-json.md`](json-surface/spec/zig-surface-json.md)
- **Differential evidence:** [`Zigolean/ReleaseFast/Differential/RECORD.md`](Zigolean/ReleaseFast/Differential/RECORD.md)

### Performance, as the worked example

The comparison is against simdjson 5.0.5 and yyjson 0.13.0 on the same
ten-document corpus. The chart shows per-workload **parse+digest** ratios and
their geometric means. Lower is faster; `1.00×` is parity.

![Zigolean performance against simdjson and yyjson](assets/zigolean-vs-simdjson-yyjson-dark.png)

*Parse-only arms are omitted from the chart because they emit no summary.
Parse+digest builds a DOM and folds a 64-bit digest; Zigolean emits an ordered
token tape with spans. Outputs differ, so this is not a matched-output claim.
The geometric means are computed from the recorded per-workload ratios; the
tabulated medians and per-document rows are in
[`COMPETITORS.md`](Zigolean/ReleaseFast/Benchmark/COMPETITORS.md).*

## Python distribution: zjson

The Python distribution lives in [`scidonia/zjson`](https://github.com/scidonia/zjson).
That repository compiles the CPython extension sources in [`python/src/`](python/src)
here with the pinned Zig toolchain and publishes the `zjson` package:

```python
from zjson import loads, dumps, OPT_INDENT_2

value = loads(b'{"a":[1,true,null]}')       # bytes, bytearray, memoryview or str
data = dumps(value)                          # compact UTF-8 JSON bytes
pretty = dumps(value, option=OPT_INDENT_2)
```

`loads` uses the fused direct parser for every document size. It accepts
`bytes`, `bytearray`, `memoryview` and `str`, enforces depth 1024, rejects
invalid UTF-8/surrogates, and has no 1 GiB document cut-off; the 30-bit tape
span remains an internal bound of the proof/legacy path. `dumps` supports
`default`, `OPT_INDENT_2`, `OPT_SORT_KEYS`, `OPT_APPEND_NEWLINE`,
`OPT_NON_STR_KEYS`, `OPT_STRICT_INTEGER`, and adapters for datetime/date/time,
UUID, enum and dataclass values.

The wheel packaging, release build, and Python distribution tests live in
`zjson`; the CPython extension implementation and its development checks remain
in this repository as the source of the library and its Lean anchors.

Benchmarks are same-process, byte-for-byte inputs. On the real documents used
for the parser work, public `loads` measured **280.3 MB/s** on NYC 311,
**308.0 MB/s** on GHArchive, and **338.7 MB/s** on USGS GeoJSON, against
`orjson` 3.13.0 at 262.5, 284.0 and 247.7 MB/s. Synthetic equal-weight and
aggregate results are recorded in `docs/planning/python-zig-fast-dag.md`.
`dumps` is correct and differential-tested. On the paired benchmark every
plain workload is at or below orjson (nested is a tie at 1.03 exact within
run-to-run noise); the adapter rows are 1.2-3.5x. Those residual adapter gaps
are recorded rather than hidden.

Known limits: numpy values are unsupported and require `default`; non-string
keys are only available through `OPT_NON_STR_KEYS`; and the Python fast path is
validated by differential/fuzz/leak evidence, not by the Lean model. The Lean
proof surface remains the parser/source semantics and tape path.

## What is proved, and what is trusted

- **Proved in Lean:** the supported-fragment semantics, heap/slice access rules,
  source proof rules, the worked kernels, and the conditional public JSON
  theorem.
- **Trusted, not proved:** the surface parser/elaborator against the Zig
  compiler; the native-object realization for the optimized parser; and stock
  Zig compilation fidelity. These are named in the relevant releases and
  differential records rather than hidden.
- **Not claimed:** full Zig compatibility, compiler correctness, or that the
  benchmark ratios are matched-output comparisons.

## Memory safety

- **Proved in Lean:** `ENoMemFault` for the modelled `pushRec` body under
  `PushRecPre` (`pushRec_noMemFault`), with the call-site corollaries
  `openObject_noMemFault` and `objectLoop_noMemFault`; tape extent and
  record-offset bounds (`objectExtent_fitsU64`,
  `recordOffset_add_eight_le_objectExtent`); and per-model walk access bounds in
  the pointer audit.
- **Not proved:** a `NoMemFault` for the whole-walk or whole-parser path, any
  correspondence between the separate models, C staging, the five `llzig_*`
  externs, the raw native walk, or the compiled executable.
- **Native evidence, not proof:** no ASan report appeared in the corpus or
  mutation runs, and UBSan records a `ctz(0)` contract risk; this is runtime
  evidence, not a proof.
- **Record:** [`docs/planning/json-memory-guarantee.md`](docs/planning/json-memory-guarantee.md)

## Build

The development shell pins Lean, Zig, and the resolved packages.

```bash
nix develop -c lake build
```

Repository checks are plain bash:

```bash
bash tools/checks/z1-devshell.sh
bash tests/checks/z7-compare.sh
```

The offline form is useful when every input resolves from the store:

```bash
nix develop --offline -c lake build
```

## Repository map

| Path | Contents |
| --- | --- |
| `Zigolean/Core` | typed core syntax and well-formedness |
| `Zigolean/Semantics` | executable machine, heap/slice model, access rules, and generic byte/store/read and `HeapFrame` laws |
| `Zigolean/Theory/Source` | source proof calculus and worked kernel proofs |
| `Zigolean/Theory/Hoare` | spatial frame core and continuation-indexed statement triples |
| `Zigolean/JsonSurface` | surface-denotation machine and simulation lemmas |
| `Zigolean/Writer` | writer contracts, `TapePrefix`/`PrefixDisjoint` vocabulary, and caller proofs |
| `Zigolean/ReleaseFast` | JSON parser, proof record, differential and benchmark evidence |
| `python` | CPython 3.12 extension implementation (`python/src`), tests, and Lean-anchored development checks; distribution build is in `zjson` |
| `examples/zig` | Zig kernels used in the examples |
| `docs/spec/zig-surface.md` | pinned supported Zig surface |
| `differential`, `perf` | stock-Zig differential and benchmark harnesses |

## Status

The model is usable for the supported fragment; the JSON parser proof is
conditional on the documented native-object realization and compiler-fidelity
rows. The returned-object assembly is now per input: `publicTarget_of_sourceRealization`
uses `SourceRealizationAt`, with the failing branch and common branch proved and
the staged-success `ProducerResultAt` link still explicit. There is no
unconditional `NativeObjectRealization`. See
[`Zigolean/ReleaseFast/Release/RELEASE.md`](Zigolean/ReleaseFast/Release/RELEASE.md)
for the release record.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
