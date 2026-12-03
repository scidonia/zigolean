# JSON port experiment — decision: keep the C producer

**3 December 2026 · plan: [performance-first port](zigolean-json-performance-first-plan.md) · lean-llvm branch `dag/json-perf`**

The performance gate in the plan is **not met**, and the negative conclusion is
recorded here so the compiler work is not expanded on an uncompetitive port.

## What was built

- `cbcf3df` — C baseline and differential harness: pinned corpus, ordered record
  words, public error offsets, frozen goldens and provenance.
- `6aa8d87` — mechanical Zig port of the stage-2 walk behind the existing Lean
  adapter (`TAPE_ABI_ZIG`, default 0), sharing the C stage-1 kernels; 188-document
  differential, 0 divergences in both arms.
- `3c59664` — one justified optimization: inline the walk body (median walk ratio
  1.8808 → 1.7419).

All are on `dag/json-perf` in lean-llvm, pushed; no lean-llvm `main` change.

## Measurement

Same-host, pinned CPU 0, 5 rounds × 21 repetitions, producer-only walk ratio
Zig/C over ten valid documents:

| Arm | Before | After |
| --- | --- | --- |
| ReleaseFast median | 1.749350 | 1.762158 |
| ReleaseFast worst | 2.102889 | 2.162924 |
| ReleaseSafe median | 1.886754 | 1.899761 |
| ReleaseSafe worst | 2.063079 | 2.085992 |

The before/after objects were identical; the 0.7–0.8% movement is same-bytes
session noise. The final profile attributed the remaining walk time to push
17.0%, dispatch 34.9%, escape body 63.4% on its hot document, number 54.2% on
its hot document, with the tail and depth small. Two candidate changes
(dispatch, push) were each ≤1.4% and were reverted under the plan's ≥1%
five-document gate.

## Decision

`M_fast = 1.762158` against a **1.05** threshold: the walk is 66–68% slower, not
5%. Per the plan's failed-gate rule, the port returns to profiling rather than
expanding the compiler; a bounded second profiling slice found no candidate able
to close that gap. **Keep the C producer.** Zigolean feature work is not driven
by this port, and no parser proof programme starts from it.

The measured C code remains the reference for any future Zigolean feature
decisions. Reopening the port requires a new plan with a different algorithmic
approach, not more tuning of this transcription.

## Evidence limits

Timings are matched on one host and corpus, with the unchanged C arm showing
session drift on some documents; the before/after pair was rerun on one host
after a worker replacement. Sampling ran at ~1 kHz (10 µs timer delivered at
~1 ms) and was cross-checked by PC sampling with 100% classified coverage.
The 188-document differential is corpus plus generated boundaries, not
exhaustive. No timing claim is made about the Zig end-to-end entry beyond the
producer-only walk; native-entry rows were kept separate.

## Correction (3 December 2026) — the comparison was not matched

The gate comparison above was **not apples-to-apples**, so its negative conclusion
is withdrawn. The C `walk-flat` lane in J1/J4 is built with
`FLAT_VALIDATE_ONLY=1 FLAT_EMPTY_WALK=1 FLAT_INLINE_S1=1 FLAT_ESCLIST_GATE=1
FLAT_ASCII_UTF8_SKIP=1`, and for `api-64k` / `numeric-1m` it dispatches to
`leanllvm_json_walk_flat_empty` (no escape list, no body materialisation) and to
the validate-only walk for `escaped-1m`. The Zig entry was compiled with none of
those flags and transcribes the general `FLAT_VALIDATE_ONLY=0` walk, so the ratio
compared two different configurations.

Under **identical configuration** (`FLAT_VALIDATE_ONLY=0` on both sides), the Zig
walk is faster on all three probe documents: TSC/call ratios Zig/C
0.849 (api-64k), 0.958 (escaped-1m), 0.920 (numeric-1m), with 37–44% fewer walk
instructions. The remaining deficit is the missing specializations plus indirect
dispatch: Zig lowers the state machine to a jump table (21 static indirect
jumps; 27k/147k/351k dynamic per call) where this C lane has none, and on
numeric-1m Zig executes 23% fewer instructions yet runs 1.34x slower (IPC).

The experiment is therefore **reopened**, not concluded: the next step is to port
the empty-walk and validate-only body paths into the Zig arm, reduce the indirect
dispatch, and re-run the scored C11 capture with matched configurations. The
`noesc` prototype already recovered 5.3% on api-64k (median 1.7021 → 1.6849).

Earlier J1/J3/J4 measurements remain valid for the configurations they measured;
they do not support a verdict about Zig versus C on equal work.

## Update (3 December 2026) — matched gate result

With the mismatched comparison corrected, J6 ported the scored lane's specializations
(empty-escape-list and validate-only paths) plus direct dispatch into the Zig walk.

- Scored **ReleaseFast matched median: 0.964474** (≤ 1.05) — **gate met** on the
  aggregate for the scored configuration.
- **ReleaseSafe matched median: 1.068547** — gate missed if ReleaseSafe is treated
  as a release configuration.
- Per-shape regression: **nested-1m 3.105 Fast / 2.825 Safe**, attributed to the
  recursive direct-flow shape; it is a material per-shape regression and must be
  fixed before the port is considered release-grade.
- Parity configuration (both sides general) remains faster than C
  (Fast median 0.721323), confirming the earlier finding.

The port is therefore **conditionally viable**: the scored aggregate passes, but
the nested-document regression and the ReleaseSafe miss are open. It is not merged
to any default branch, and Zigolean feature work should not be driven by it until
those are resolved.

## Final nested-document result (3 December 2026)

The nested-1m regression is fixed in Lean-LLVM `dag/json-perf` at `89250da`
(`kernel/json/zig/walk.zig` sha256 `586c1711…41845`), with all targets measured on
the delivered bytes:

| Target | ReleaseFast | ReleaseSafe |
| --- | --- | --- |
| nested-1m ≤ 1.10 | **0.854687** | **1.023223** |
| matched median ≤ 1.05 | **0.963632** | **1.046668** |
| parity | 0.737735 | 0.754142 |

188-document differential 0 divergences and byte-identical adapter in all four arms.
The conductor waived the request's "without worsening the other 17 documents" clause:
the user requirement is within 10% of C, and every row meets it, with the largest
regressions recorded (dense Fast +6.54%, numeric Fast +6.48%, config Fast +3.99%,
api Fast +3.41%, dense Safe +4.98%). ReleaseSafe's median margin is 0.0033, so it is
the thinnest gate. The waiver and the per-row numbers are carried as residual risk.
