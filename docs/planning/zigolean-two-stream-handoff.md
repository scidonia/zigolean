# Zigolean JSON · two parallel workstreams

Baseline: scidonia/zigolean main at `a478f70`. Both streams can start from this revision. The goal is a fast whole-document parser implemented in Zig, callable directly from Lean, with a source-level proof of its JSON behavior and memory safety. The native claim uses the agreed compiler-fidelity assumption and an explicit Lean runtime/ABI boundary.

## Shared contract

Preserve the Lean-facing declaration and ABI of `nativeTapeRun`, whose extern symbol is `leanllvm_json_tape_native`. Derive the parameter types, ownership conventions, result header, record order, and error mapping from the pinned declaration and adapter. The ordinary Zig core should take a byte slice and work buffers. Keep Lean objects and their lifetimes at the outer export.

Use the entry-index buffer `ep` as the first shared example. Agree on element type (`u32`), capacity in elements, meaning of the published count, and any sentinel or padding the chosen consumer actually reads. Record which slots the producer can physically write and which slots the consumer can read. A working hypothesis about padding or sentinels must be justified by the source before it becomes part of the contract.

## Stream A · prove one real access across a producer and consumer

**First commit.** Add a Lean goal for an arbitrary entry-buffer producer followed by the chosen Zig `ep[k]` read. Pin the source operations used by the experiment. Stream A may use a small Zig producer of its own until Stream B supplies the production source. Record that distinction.

1. Define `EntriesRep h buf xs` over the existing allocation-based heap. It relates the initialized prefix to the logical entries and accounts for lifetime, alignment, access width, and capacity. Retain the list representation used by the parser proofs.
2. Prove that the producer's writes fit, including any physical writes beyond its published count. Prove that it establishes the representation for the specified entries. Prove that the actual modeled consumer load succeeds and decodes the specified entry for every valid index.
3. Compose the proofs from the caller's legitimate buffer premises. An initialized output array or a successful load may not be supplied by the caller as a premise. Prove preservation under a disjoint write if needed, reusing the existing writer/frame lemmas.
4. Use a wrong-stride consumer and a producer publishing an extra slot as negative controls. Supply a witness exposing each faulty variant. Kernel-check the positive theorem and inspect its axioms.

**Spike exit.** Deliver the checked declaration, covered source locations, assumptions and missing semantic constructs. If the theorem appears false, escalate with the failing obligation and smallest available witness. If source semantics are missing, identify the exact Zig operation. Generalize the framework after a second client, such as a padded-window load, shows what can be reused.

## Stream B · give Lean a direct whole-document Zig entry

**First commit.** Build a candidate in which Zig defines `leanllvm_json_tape_native`. Invoke it through the ordinary Lean public parser. Capture the link map or object-level symbol provenance and the input/output of the Lean caller. Preserve the existing release executable as the comparison baseline.

1. Isolate input borrowing, output allocation/ownership, header construction, and failure handling in the Zig export. The first candidate may delegate to the old staging implementation. Record every reachable parser-specific C dependency at that milestone.
2. Move entry production, remaining staging, and reachable parser helpers behind the ordinary Zig core. Use the actual build's reachable call graph to choose the order. Reuse the production walk. Give Stream A the entry producer, consumer, build flags, and exact source revision as soon as the pair exists.
3. Measure early. Compare the direct export against the baseline as soon as it runs. Measure again after hot-path substitutions. Use the existing frozen corpus, flags, aggregation and performance gate. Exercise the normal Lean entry, compare exact errors and output bytes, and record executable hashes. Label walk-only timings separately.
4. For the all-Zig milestone, link the candidate with the legacy parser objects omitted. Run the Lean-entry differential against the separately built baseline. Verify symbol provenance for the whole path, including policy and error arms. Lean runtime and allocator services belong in the explicit FFI contract.

**Entry repair exit.** The ordinary Lean caller reaches the Zig whole-document parser, release behavior matches on the pinned differential, performance satisfies the existing gate, and the linked path has no remaining parser-specific C dependency. Keep the candidate experimental if a gate fails. Report the first divergent input, symbol, or timing row.

## Integration and North Star

The first integration result is a kernel-checked theorem about **Stream B's pinned producer and consumer**, for arbitrary admissible buffers and inputs. It derives the internal representation and proves that every permitted consumer index reads the specified entry without a modeled memory fault. A spike over a stand-in remains a spike until this substitution checks.

Whole-parser completion subsequently requires the same coverage for every reachable parser access and extern, including early exits, plus composition with the existing public JSON specification. State safety over executions of the selected source entry, including executions returning errors. Connect the opaque Lean extern to that source through the declared ABI and compiler/runtime assumptions. Link identity, differential tests, and performance evidence establish separate facts and should be reported separately.

## Baseline references

- [Frozen entry chain and helper mapping](https://github.com/scidonia/zigolean/blob/a478f70/Zigolean/ReleaseFast/Public/FREEZE.md)
- [Existing public theorem type](https://github.com/scidonia/zigolean/blob/a478f70/Zigolean/ReleaseFast/Public/Target.lean)
- [Memory audit and existing Lean facts](https://github.com/scidonia/zigolean/blob/a478f70/docs/planning/json-surface-memory-audit.md)
- [Hoare and separation plan](https://github.com/scidonia/zigolean/blob/a478f70/docs/planning/hoare-separation-plan.md)
- [Pinned release evidence](https://github.com/scidonia/zigolean/blob/a478f70/Zigolean/ReleaseFast/Release/RELEASE.md)
