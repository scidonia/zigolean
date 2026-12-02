# Native correspondence for the emitted reversal

This page records how the emitted reversal body becomes a native binary and how
that binary is compared with the kernel-side result. The native run is consumed
evidence: it is not a kernel theorem and does not refine the Lean AST to machine
code.

## Backend identity

| Component | Identity |
| --- | --- |
| Lean | 4.35.0 (`lean-toolchain`) |
| LeanLLVM | `dcfcb07491d200cde9179b59e044a0f49a3db722` (`lakefile.toml`) |
| Zig driver | 0.17.1 |
| clang | 22.1.8 |
| clang target | `x86_64-unknown-linux6.18.64-gnu2.44.0` |
| C mode | `zig cc -O2 -std=c11` |
| link mode | `zig cc -O2 -std=c11 -Wl,--build-id=none -s` |

`tests/native/manifest.tsv` records the exact Zig store path, the Zig version,
the clang target string, both command rows, the Lean version, the LeanLLVM
revision, and a SHA-256 for every input and artifact boundary. The gate
(`tools/checks/p9-native.sh`) compares the observed toolchain identity with the
recorded rows before it builds anything.

## Artifact boundaries

The program, the IR, the object and the binary are recorded as distinct
boundaries, each with its own hash:

| Boundary | Inputs | Output | Recorded rows |
| --- | --- | --- | --- |
| program → IR | `Zigolean/Lowering/Reverse/Basic.lean`, the three `Zigolean/Artifact/Pointer` modules, the IR driver | `p9-reverse.ll` | `program` source hashes, `ir` hash, backend rows |
| IR → object | `p9-reverse.ll` | `p9-reverse.o` | `ir` hash, `object` hash |
| object + harness → binary | `p9-reverse.o`, `tests/native/harness.c` | `p9-native` | `object` hash, `binary` hash, `harness` hash |

The IR is `Module.render` of `Zigolean.Artifact.Pointer.reverseModule`, a module
with no declarations and exactly the emitted body as its function list. The
driver prints only that text on stdout, so the redirect is the IR artifact.

The object is compiled from the rendered `.ll` with `zig cc -O2 -c`. The binary
links that object with the C harness under the recorded link mode; `-s` strips
symbols and `-Wl,--build-id=none` removes LLD's path-dependent build id, so the
same source, toolchain, flags and fixed relative names produce the same bytes.
The gate builds the object and binary twice in separate directories with the
relative names `p9-reverse.ll`, `p9-reverse.o`, `tests/native/harness.c` and
`p9-native`, requires the two builds to agree with each other and with the
manifest, and reports the first mismatch with both hashes instead of updating
the manifest.

## Kernel-to-native comparison

The four recorded fixtures supply the inputs and the post payload lists:
empty `[]`/`[]`, singleton `[42]`/`[42]`, repeated `[7, 7]`/`[7, 7]` and
noncontiguous `[7, 9]`/`[9, 7]`.

- The kernel reference driver (`tests/native/ReferenceDriver.lean`) restates
  those payloads because the fixture definitions are private. A compile-time
  guard requires every post payload list to equal `List.reverse` of its input.
  The manifest hashes the four fixture sources, so a fixture change fails the
  gate rather than letting the table drift silently.
- The C harness (`tests/native/harness.c`) constructs the same shapes at the
  recorded layout: a null head for the empty case, one allocation with payload
  42, one two-node allocation with payloads 7 and 7, and two separate heap
  allocations with payloads 7 and 9. It calls the natively linked `reverse` once
  per fixture, checks that the returned head is the expected reversed head, and
  traverses the result with a finite node bound so a cycle fails instead of
  hanging.
- The gate runs the native binary and the kernel reference driver and requires
  their stdout to be byte-identical. Both print `name input [..]` and
  `name reverse [..]` lines with the same list rendering.

The empty input needs a separate reading. `ReversalPre` contains
`ListEnc codec p (some head) xs ns`, and `ListEnc`'s fall-through is `False`, so
there is no `ReversalPre` instance at an empty node list and `reversalContract`
promises nothing at the empty shape. `reverse(NULL) -> NULL` and the
`empty reverse []` line are extra defined behavior of the emitted body and the
harness. The singleton, repeated and noncontiguous rows are the contract
instances.

## Negative controls

The gate includes two controls so the comparison is not vacuously green:

- substituting the one-token order-swapped noncontiguous post (`[7, 9]` in place
  of `[9, 7]`) must be rejected by the same byte comparator;
- a one-byte-mutated copy of the rendered IR must not match the recorded IR
  hash.

A control that passes fails the gate.

## Trust boundary and limits

- The kernel evidence is the reversal theorem `reverse_satisfies` in
  `Zigolean/Lowering/Reverse/Basic.lean` and the post-state payload read in the
  fixtures. `Zigolean/Artifact/Pointer/Module.lean` only packages the same body
  and cites that theorem for every function the printed module carries.
- The native run establishes that the pinned compiler, the linked body and the
  harness produce the same payload order and returned-head identity as the
  kernel reference on four concrete fixtures. It does not prove the C
  compiler, the Zig backend, the harness or the reference driver correct, and
  it establishes no refinement relation from the Lean semantics to machine
  code.
- Allocation addresses are arbitrary. The noncontiguous fixture means two
  separate allocations; it states no relation between their addresses.
- Padding bytes are outside the initialized fields and are never read.
- The hash records are byte-level evidence for the recorded toolchain and
  flags. A different compiler, target, optimization level or link mode is a
  different artifact, not a re-derivation of these hashes.
