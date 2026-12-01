# Zigolean handoff — Lean-LLVM dependency and first refinement proof

**1 December 2026 · Zigolean collector [4822117](https://github.com/scidonia/zigolean/tree/482211769f87ce781e613be0725366eb4cd5e8ce)**

Keep Lean-LLVM as an external dependency pinned by full commit SHA. Start the refinement work on [`dcfcb07491d200cde9179b59e044a0f49a3db722`](https://github.com/scidonia/lean-llvm/tree/dcfcb07491d200cde9179b59e044a0f49a3db722). The existing Nix archive is the mechanism for taking that source to offline builders. The first deliverable is a proof tied to an emitted LLVM function, using the same Lean-LLVM source in local and remote builds.

## 1. Put each theorem with its semantics

| Location | Responsibility |
| --- | --- |
| **Lean-LLVM** | LLVM syntax, execution semantics, `MemContract`, `Satisfies`, and reusable lemmas about LLVM loads, stores, paths, fuel and frames. |
| **Zigolean** | Zig elaboration and execution, logical heap and initialization, layout and placement into LLVM memory, lowering, and the theorem lifting a Zig contract to the generated LLVM function. |
| **Zigolean build and artifact checks** | Resolve the exact dependency revision, check the exact generated LLVM body, and record which IR and native object were used for a linked demonstration. |

A lemma stated entirely in Lean-LLVM vocabulary belongs upstream. A lemma relating Zig allocation identities or initialized bytes to an LLVM memory state belongs in Zigolean, near the placement relation. If a Lean-LLVM change is needed before it can land on main, use a reachable Scidonia branch commit and pin its full SHA. Keep all LLVM semantics used by Zigolean in that upstream revision.

Start with direct imports of the Lean-LLVM modules that define the interfaces above. The placement relation is where we translate between models. Preserve access to the exact LLVM `Function` in the public theorem, so the emitter and the proof refer to the same body.

## 2. First proof over the pinned backend

Implement this as an early checkpoint within the roadmap's lowering and placement work. A typed-core fixture is sufficient while the elaborator is still in progress. Route the same fixture through real Zig source once elaboration lands.

1. Make two slice descriptors share one allocation and offset. One view permits writes and the other permits reads. Give the caller a separate retained byte. Let the shared byte start logically uninitialized.
2. Write a supplied byte through the writable view, then read the same address through the read-only view. Prove that the write initializes the byte, the read returns the written value, and the retained byte and other storage are preserved. The read-only view restricts writes through that view and still observes updates through an alias.
3. Lower the fixture to one LLVM function. Prove placement maps both views to the same address. Use the existing LLVM load/store and counted execution lemmas to prove that the emitted function returns within a concrete fuel bound from every admitted entry state. Give it a `Satisfies` postcondition about the actual return and memory, excluding `.ub`. If claiming an access footprint, check the address and width of each load and store as part of the proof.
4. Exercise a failing proof case by removing the write that initializes the byte, or by making the reader request another byte while granting it only the first. Then use the same memory relation for the mixed-region checkpoint, where a hand-authored LLVM reader consumes the generated writer's postcondition.

The write/read proof tests the memory bridge before loop invariants and bound arithmetic enter the picture. Keep the general region-composition theorem and `packNonzero → sumBytes` as the next tests of reuse. Use an arbitrary compatible retained frame in the proof so the same result works in a caller with more live memory.

## 3. Procedure for moving the pin

1. Land the required semantic or API change in Lean-LLVM, or identify the reachable upstream branch commit that carries it. Record the old and new SHAs and the theorem or semantic behavior the update needs.
2. Move the Lake and Nix pins together in a dedicated Zigolean change. At the inspected revision the SHA is present in `lakefile.toml`, the Lean-LLVM flake input and `leanllvmRev` in `flake.nix`, and `tools/gen-lake-manifest.sh`. Update `flake.lock` and regenerate `lake-manifest.json` with that script inside the dev shell resolved from the new flake. Account for any Lean toolchain or transitive dependency changes. Update pin assertions and documentation to match the verified new values. The existing build deliberately avoids `lake update`.
3. Rerun the existing offline scenario and the affected refinement checks. Report the resolved Lean-LLVM SHA, Lean version and the theorem's axiom footprint. If the update changes the target semantics, review the statement and assumptions of the lifted contract even when the proof still builds.

```bash
nix develop -c lake build
bash tools/checks/z1-devshell.sh
```

For offline remote builders, use the repository's existing flake archive procedure before the build. Lake materializing the pinned source from the archive is expected. No repository-local source copy is required.

## Acceptance

- The fresh offline build resolves one Lean-LLVM revision across the manifest and flake, and uses the existing package override.
- The write/read theorem covers the `Function` returned by the lowering, establishes a defined return, and preserves caller memory outside the write. Check the axiom footprint under the repository's existing rules and exercise the failing case.
- Once the native path is wired up, check that the printed IR corresponds to the covered AST and bind the checked IR to the linked object. Retain the target, compiler flags and relevant hashes. The modeled refinement theorem and artifact identity are separate pieces of evidence. A native claim additionally depends on the stated LLVM backend and ABI assumptions.

See [Zigolean build and offline archive](https://github.com/scidonia/zigolean/blob/4822117/README.md) · [Roadmap](https://github.com/scidonia/zigolean/blob/4822117/ROADMAP.md) · [Lean-LLVM contract definitions](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/Refinement/Relation.lean#L158)
