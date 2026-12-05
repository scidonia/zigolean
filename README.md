# Zigolean

![Zigolean](assets/zigolean.png)

**Reason about Zig programs in Lean. Run them with stock Zig.**

Zigolean gives a supported fragment of Zig an executable semantics in [Lean](https://lean-lang.org/). You write systems code in Zig and state its contract in Lean. The semantics lets you prove what the code returns, which memory it changes, and whether it terminates under the contract’s preconditions. You can then use that contract when proving properties of code that calls it.

The goal is to make it practical to build fast applications whose critical behavior has a precise specification. A program can use ordinary Zig for the application and concentrate proof effort on the code that interprets inputs, updates shared data structures, or passes results across an interface.

## A fast JSON parser with a precise contract

JSON is the first substantial application. The Zig walk validates the document and emits a **packed tape** of token kinds and byte spans. Downstream code can use those spans to identify values in the original input. The reference parser in Lean specifies what an accepted document means, which tokens the tape should contain, and how refusals are classified. [Pinned Zig walk](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/zig/walk.zig) · [Lean reference agreement](Zigolean/ParserProof/ReferenceFull/Agreement.lean)

A concrete example is the tape writer. Its Lean contract says that, given a valid writer with room for one more record, appending a token writes the packed tag and offsets, advances the count by one, and preserves unrelated memory. Parser code can use that contract at each call site. The same pattern works for an application’s own components: specify the operation at the boundary, prove it against the Zig semantics, and use the result in callers. [Writer proofs and callers](Zigolean/Writer/Callers)

## Performance

The relevant comparison is against **simdjson** and **yyjson**. On the same AMD EPYC 9B45 host and the same ten-document corpus, the ReleaseFast Zig walk measures as follows (ratio = Zigolean walk median ÷ competitor median; lower is faster):

| Comparison | simdjson 5.0.5 | yyjson 0.13.0 |
| --- | ---: | ---: |
| **Parse only** (no summary produced) | **1.11×** | **1.29×** |
| **Parse + digest** (DOM walk + 64-bit digest) | **0.68×** | **0.70×** |

Against a parse-only comparator the Zig walk is slower, because it also emits the packed token tape. Against a comparator that additionally builds a DOM and folds a digest it is faster, but the outputs still differ: Zigolean emits ordered token kinds, spans and count, not one hash. This is therefore **not a matched-output claim**: no comparison yet gives both sides the same tape (or both the same digest). Per-document rows and the work caveat are in [Competitor benchmark](Zigolean/ReleaseFast/Benchmark/COMPETITORS.md); the walk harness and its own ratios are in [Benchmark method and data](Zigolean/ReleaseFast/Benchmark/RECORD.md).

## What is proved today

- **Zig semantics.** The supported source fragment elaborates into a typed core with an executable step semantics. The surface-to-core simulation lets Lean proofs use that model for the supported operations. [Surface fragment](json-surface/spec/zig-surface-json.md) · [Simulation](Zigolean/JsonSurface/DenoteExt/Simulation.lean)
- **Parser model.** Under the stated staging and string-body assumptions, the ReleaseFast model accepts exactly when the pinned reference accepts. On success it produces the same ordered packed tape and count. Rejection classes agree on the covered domain, and exact diagnostics are proved on the separately stated token-aligned domain. [Public-boundary theorem](Zigolean/ReleaseFast/Boundary/Entry.lean) · [Release record](Zigolean/ReleaseFast/Release/RELEASE.md)
- **Native evidence.** The pinned stock-Zig differential records **30 agreements, three known divergences and four cases resolved during staging**. In the three divergences, stock Zig rejects a raw Unicode noncharacter in a string while the Lean model accepts it. The release roadmap tracks that policy gap and the remaining connection from the public adapter and native entry to the model. The intended delivery path trusts the pinned compiler for defined executions and uses differential testing to check the model against native behavior. [Differential record](Zigolean/ReleaseFast/Differential/RECORD.md) · [Release roadmap](ROADMAP.md)

## Try it

The preview described here is on `dag/zigolean-subset` at `e5d0331`. The development shell pins Lean 4.35.0 and Zig 0.17.1.

```bash
git clone https://github.com/scidonia/zigolean.git
cd zigolean
git checkout e5d0331
nix develop -c lake build
bash Zigolean/ReleaseFast/Release/checks/release-record.sh
bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh
```

Start with [the byte-compaction example](examples/zig/kernels/packNonzero.zig) and [its total-correctness proof](Zigolean/Theory/Source/PackNonzero.lean) for a small example of the workflow. See [the differential record](Zigolean/ReleaseFast/Differential/RECORD.md) and [the benchmark record](Zigolean/ReleaseFast/Benchmark/RECORD.md) for reproduction instructions and source pins.

## License

[Apache License 2.0](LICENSE).
