# North Star pivot: verify the stock-Zig source

Recorded 3 December 2026 from `zigolean-stock-zig-verification-handoff.md`.
It supersedes the surface-coverage goal as the active North Star; the Phase L
surface semantics remains the meaning it is proved against.

## Decision

- **Active North Star**: prove total correctness of the actual kernel Zig source
  against Zigolean's Lean semantics, and differentially test that semantics
  against the pinned stock Zig compiler on the same defined inputs.
- **Pinned start**: Zigolean pointer/call semantics at `b112bc8`; measured JSON walk
  at Lean-LLVM `89250da`.
- **First milestone**: `pushRec` and its two callers, `valueAtToken` (opening-object
  path) and `objectLoop` (close/separator path).
- **Trust boundary**: stock Zig is assumed to preserve intended source semantics for
  defined executions at the pinned target/build mode; the differential suite is
  evidence on tested cases, not a universal equivalence proof.
- **Superseded**: the claim that surface coverage alone is the goal. Phase L is now
  supporting infrastructure, and L6 is paused unless `pushRec`/callers require its
  forms.

## Consequences

- New roadmap phase S: source pin and harness, fragment support for the writer,
  the generic writer contract, the two caller proofs, and the differential suite.
- The existing performance result (`89250da`) is the build the source proof names.
- Re-run conformance and performance when only the backend changes; revisit the
  source proof when the source, semantics, or relied-on contracts change.
