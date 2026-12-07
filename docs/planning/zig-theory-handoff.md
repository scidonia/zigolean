# A Zig subset with verified lowering to Lean-LLVM

**Implementation handoff · 1 December 2026**

Build a Lean theory for a small subset of real Zig source. Parse and type-check the subset, give it an independent execution semantics, and implement a lowering to the LLVM AST in `scidonia/lean-llvm`. Prove the lowering once so that a property proved about a Zig function can become a contract on its generated LLVM function. The first demonstration should carry that contract through a composition with a hand-authored LLVM region.

Baseline for the LLVM interface is [Lean-LLVM at dcfcb07](https://github.com/scidonia/lean-llvm/tree/dcfcb07491d200cde9179b59e044a0f49a3db722). Identifiers introduced below describe proposed interfaces.

## 1. Freeze a small source language

Use real Zig spelling for the source and a typed core in Lean for the execution and compilation theorems. Pin a Zig compiler release in the project manifest before making compatibility claims. Use its language reference and test admitted programs with that release. Publish the exact surface grammar and elaboration rules alongside the implementation.

| Area | First supported subset |
| --- | --- |
| Units and values | Functions with explicit parameter and result types. `bool`, `u8`, `u32`, `u64`, `usize`, `[]const u8` and `[]u8`. Pin an x86-64 target with 64-bit `usize`. |
| Expressions | Typed literals, local variables, equality and unsigned order, wrapping addition, ordinary unsigned addition and subtraction, byte loads, `.len`, explicit coercions used by the examples, and subslicing of dynamic byte slices. Elaboration checks Zig's rules for the admitted coercions. |
| Statements | `const` and `var`, local assignment, byte stores, blocks, `if/else`, `while`, and scalar `return`. Give the compiler a static call graph when first-order calls are added. |
| Memory | Caller-provided live byte buffers. Read-only and writable slices can refer to the same allocation. Disjointness is a precondition when a kernel needs it. Return scalars initially. |

Keep general `comptime`, arbitrary builtins and imports, raw pointer casts, allocation and deallocation, error unions, floating point, SIMD, volatile access, and concurrency outside the first grammar. Add features when a kernel supplies a concrete need and a test. Keep specifications, loop invariants and variants in adjacent Lean declarations so that the Zig files remain valid stock Zig. A byte source span should survive parsing and elaboration for error reporting and proof obligations.

Represent source syntax separately from the typed core. Resolve names to locals, record mutability, resolve types and coercions, and reject unsupported forms at elaboration. Start with constructors for the typed core so development of the compiler and proofs can proceed while the surface parser is built. The first release requires the complete text-to-core route. State the main theorem on the actual elaborated core and state explicitly how the parser and elaborator are trusted or verified.

References for the subset include the Zig [language reference](https://ziglang.org/documentation/master/), in particular the operator table, slices, integer coercion and Illegal Behavior.

## 2. Define source execution independently

Use a sequential transition semantics over typed locals and a logical heap. An allocation has an identity, extent and a byte map with separate initialization information. A slice is an allocation identity, offset, length and access mode. Slicing keeps the allocation identity. Aliasing is equality or overlap of the underlying storage, so a store through one slice is visible through any overlapping readable slice. `[]const u8` limits writes through that view.

A byte read requires a live readable initialized element. A write requires a live writable element and initializes that byte. Reading, writing and subslicing must check the relevant logical bounds, including equal endpoints for an empty slice. Do not dereference an empty slice. Use a single agreed representation for its ABI pointer, with no dereferenceability promise. Keep ownership and permission premises explicit in the contract and enforce access through the active execution context. Avoid interpreting mutable slices as unique references.

Define normal steps, normal scalar returns, and semantic faults. Ordinary unsigned arithmetic is defined on non-overflowing inputs. `+%` wraps modulo the operand width. Bounds violations, uninitialized reads and overflowing ordinary arithmetic are faults in the verification semantics. A Zig reference executable used in testing may panic or exhibit build-mode-dependent behavior outside the admitted domain. Explicit application refusals, such as a caller-visible status, are ordinary results with their own postconditions.

Give the transition system an executable interpreter with fuel for testing. Define termination using a finite derivation to a return. Fuel exhaustion is an interpreter result and provides no evidence of either a source fault or semantic divergence. Prove the interpreter agrees with the transition relation at sufficient fuel.

A source total-correctness certificate should establish, for every input and heap satisfying the precondition:

- A finite, defined execution to a return.
- The result, heap and initialization postcondition for that execution.
- Preservation of the caller's retained frame. If claiming access confinement, record the reads and writes of the execution and check each access against its grant. Final heap equality cannot show that no out-of-range read or write-then-restore occurred.

Begin with explicit proof lemmas for sequencing, branches, loads and stores, and one rule for loops with invariants and decreasing variants. Add verification-condition generation after those rules are in use. Generate arithmetic and slice obligations at the corresponding source spans.

## 3. Lower to LLVM regions and functions

The compiler is a Lean function over the typed core. Emit the existing Lean-LLVM AST and use its printer to produce `.ll`. The pinned Zig executable serves as a compatibility check for admitted examples. Production objects compile from the generated LLVM using the established direct IR route. See the [Lean-LLVM install example](https://github.com/scidonia/lean-llvm/blob/dcfcb07/probes/install/README.md) and [LLVM's llc documentation](https://llvm.org/docs/CommandGuide/llc.html).

| Zig core form | LLVM lowering |
| --- | --- |
| Unsigned value, boolean | Same-width integer, `i1` for bool. Pin the data layout, pointer width and pointer index width. |
| Slice | Pointer and length as separate SSA values. Use this representation in the private kernel ABI. A public adapter must separately justify that ABI and keep buffers live. |
| Indexing and subslicing | Byte GEP and, for indexing, load or store with byte alignment. Prove allocation-relative offsets are representable at the target index width, pointer arithmetic stays within the related allocation for accesses, and accessed byte ranges and permissions agree. An unused one-past pointer is allowed where justified. |
| Arithmetic | Use unflagged fixed-width operations for wrapping arithmetic. For ordinary arithmetic, show at each reachable operation that the source range rules justify the same word result. Lower unsigned comparisons with unsigned predicates. |
| Conditionals and loops | Generate branches and carry mutable locals through typed edge arguments. When assembling the CFG, resolve those arguments to LLVM SSA values and `phi` nodes where required. Preserve the predecessor used by each incoming value. |
| Return | Emit the matching scalar `ret`. The region interface exposes outputs and named exits. Closing the function resolves the exits to the enclosing continuation or function return. |

Explicitly restrict emitted IR to the fragment required for the theorem. Avoid emitting `inbounds`, overflow flags or aliasing attributes until a specific rule justifies them. Emitting plain instructions still requires the correspondence for LLVM pointer and memory behavior on the admitted fragment. Run LLVM's verifier as a structural check and check that printing and parsing the emitted fragment agree. Pin the artifact compiled into the object. Track any optimizer passes and native adapter assumptions in the build manifest.

Start with acyclic regions and the loop required by the demo. Keep source syntax, elaboration and execution independent of LLVM. Put lowering, placement and simulation in the modules that import Lean-LLVM, with the mixed-kernel example using their public interfaces. Use [BlockSemantics and BlockEval](https://github.com/scidonia/lean-llvm/tree/dcfcb07/LeanLLVM/Refinement) for primitive instruction facts and [Path.append, Path.runFuel and the bounded-loop interfaces](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/Refinement/LoopFuel.lean#L392) for counted continuations. Reuse these after checking that they carry the particular state facts the simulation needs. Generate the labels and join structure so the functional correctness proof contains no dependencies on chosen SSA names.

## 4. Prove lowering and transport contracts

Define an entry and execution-state relation indexed by a placement map. Placement maps each live source allocation to its target byte extent. Related states agree on scalar locals and slice descriptors at the corresponding control points, and on the bytes visible in initialized live storage. Placement preserves both intended aliasing and separation across distinct allocations. Account for physical target bytes that may exist in logically uninitialized areas. A theorem about writing a prefix should grant readability only for the initialized prefix. Phrase framing over an arbitrary compatible retained caller resource so the same certificate can be reused in larger programs.

The central simulation starts from related states. Each defined source transition matches a finite target path to the appropriate next control point, with the related resulting state and justified accesses. A source return matches a target return carrying the encoded value and related heap. Prove adequate target fuel from the costs of these path segments. For a bounded loop use a bound derived from the source variant and a cost bound per iteration, or a more precise bound from the source certificate. Enforce progress by proving a bound for the actual emitted execution. A plain inclusion of returned behaviors would accept a target that never returns.

The public theorem should have the following shape. Names and notation here are schematic.

```text
elaborate text = ok core
lower core = ok ir
SourceTotalCorrect core pre post
BudgetSound core ir B under pre and placement
---------------------------------------------------------------
Satisfies noCalls ir (liftContract pre post B)
```

`liftContract` uses the existing [MemContract and Satisfies](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/Refinement/Relation.lean#L158). Its precondition relates the initial arguments, memory and allocator base to a source input and heap satisfying `pre`. Its postcondition rejects `ub` and requires the actual returned value and memory to be related to a source final state satisfying `post`, with the promised frame. In the initial deterministic model, the finite simulation establishes the actual return and the existing run-outcome uniqueness lemma covers every other modeled outcome. State the underlying simulation universally over every related admitted source input and placement. When the lifted contract hides those witnesses, require its target post to hold for every witness admitted at that entry, or expose the witnesses through a contract indexed by them. This preserves facts about the caller's chosen abstract input even when several source heaps represent the same concrete bytes.

The current `MemContract.budget` takes only arguments and memory. Derive a bound in that shape, initially from lengths in the ABI and a fixed cost per iteration. If a later proved bound depends on inputs unavailable to that field, expose the bounded-execution theorem separately until the contract interface is extended. Pair the returned-outcome theorem with an access-confinement theorem over instruction steps or a proved trace projection if claiming that property. When adding calls, discharge the modeled call environment against the selected callees, including their memory and allocator effects.

Export two consequences:

1. **Property transport.** Prove a new source contract and apply the generic theorem to obtain an LLVM contract for the generated function. Source postconditions may constrain results, exact written payload, initialized extents, and caller-observable frame. Runtime bounds, panic policy and machine-code correspondence have their own obligations.
2. **Region composition.** Prove that an exit's contract establishes the next entry's contract for its actual values and heap under a common placement. Make that implication sufficient to join the pieces and retain their execution, framing and access guarantees. The same rule should accept a hand-authored LLVM region with a proof against that interface. Its guarantee must cover the code that is actually assembled into the function.

## 5. First demonstration and merge criteria

Use this source kernel. The input must be initialized and readable, the output writable with capacity at least the input length, and the extents disjoint.

```zig
fn packNonzero(src: []const u8, dst: []u8) usize {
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

The loop invariant includes `k ≤ i ≤ src.len`, and at the loop head `dst[0..k]` is the stable compaction of `src[0..i]`. The variant is `src.len - i`. The version with ordinary increments exercises the proof that they cannot overflow. The postcondition gives `k` equal to the filtered input length, the exact initialized output prefix, and preservation of the input and retained frame. Keep the suffix's original initialization and contents when claiming the stronger write footprint.

| Milestone | Evidence required to merge |
| --- | --- |
| **A. Source theory** | Parse and elaborate the sample. Reject examples using unsupported syntax or ill-typed writes. Run the independent interpreter on empty, all-zero, all-nonzero and mixed inputs. Compare those defined executions with a fixture run by the pinned stock Zig compiler. |
| **B. First lowering theorem** | Prove simulation for scalar arguments, byte loads and stores, branch joins and the demo loop. Obtain an inhabited `Satisfies` contract on exactly the generated body from the source proof. Exercise aliasing in a separate read-after-write fixture and reject the compaction contract on overlapping extents. |
| **C. Mixed composition** | Put compaction and a hand-authored LLVM `sumBytes` region in one emitted function. Use the actual `k` and same destination address. Prove the sum modulo 2⁶⁴, the frame, and the consumer's read footprint. A variant requiring `k+1` readable bytes must fail at the interface. Check the same case after workspace reuse with an all-zero input. |
| **D. Artifact and maintenance** | Verify and compile the emitted IR directly. Compare the linked Lean entry against a reference on identical inputs. Swap in an unrolled sum region with the same contract and rebuild the caller proof. Record manual semantic proof work and Lean checking time separately. Benchmark against a direct native baseline with the same ABI and observable outputs. |

Make A and B the first delivery. C tests the reason for adding the theory. D tests whether it pays off in native execution and routine proof maintenance. Keep the first fast path scalar until the interface passes C. SIMD can then be added behind the same contract, with whole-vector bounds or a scalar tail and measurements on the linked call.

Distinguish three claims in reports. Zig compatibility concerns the accepted surface and defined source behavior. The Lean theorem concerns lowering to the modeled LLVM AST. Native execution additionally relies on the stated correspondence to real LLVM, the selected backend and the ABI adapter. The artifact manifest should identify the exact program at each boundary.
