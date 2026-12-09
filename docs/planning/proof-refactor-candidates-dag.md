# Proof-refactor candidate DAG

**Status:** active. Base `9a961bf` (proof-layer migration complete). This DAG measures and applies extraction/triples/spatial beyond the writer/entries client.

## Items

| ID | Work | Depends on |
|---|---|---|
| R0 | Measure normalized duplicate bodies across candidate families; rank extraction candidates | — |
| R5 | Apply Triple/Spatial to `Writer/Callers` (`openObject`, `objectLoop`) | landed Triple/Spatial |
| R6 | Test the Triple layer on core `Stmt`/`Config` via `packNonzero_correct`; smallest adapter | landed Triple |
| R1 | ReleaseFast walk/entry extraction | R0 selects |
| R2 | ModelFull/Agreement contract extraction | R0 selects |
| R3 | Reference/ReferenceFull gap/scan extraction | R0 selects |
| R4 | Lowering fuel/value extraction | R0 selects |
| R7 | DenoteSigned/Denote/DenoteKernel extraction | R0 selects |
| R8 | Integrate accepted items, final review and ledgers | R1-R7 |

## Gates

- R0 is a census only: same-short-name collisions are not duplicates; normalized body equality and measured lines/tokens decide.
- R1-R4/R7 start only for families R0 measures as genuinely duplicated.
- R5/R6 preserve all public statements; no target weakening; zero `sorryAx`; focused + whole remote builds.
- Generic layers stay free of Writer/TapePrefix/JSON; `TapePrefix` remains writer-side.
- No additive H1/H3 or cross-family savings without deduplication.
- R8 publishes one canonical ledger and a precise residual list.

## Current state

- R0, R5, R6 running in parallel on worker `proof-refactor-candidates-dag-01a23129`.
- R1-R4, R7 blocked on R0.
- R8 blocked on all.
- No local heavy work; all builds remote.
