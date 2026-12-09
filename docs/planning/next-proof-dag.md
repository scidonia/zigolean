# Next proof DAG: returned-object realization

**Status:** active. Base `86143e5`; recommendation
`docs/planning/zigolean-next-proof-recommendations-23674cd.md`.

## Items

| ID | Work | Depends on |
|---|---|---|
| P1 | Generic `Ptr.read?_storeBytes_self`; replace specialized u64/u32 bodies | none |
| M0 | Adapter memory/ABI model; input-too-long branch; OOM decision | none |
| M1 | Input-too-long branch theorem against `sourceImage` | M0 |
| M2 | Common return path; producer obligation; `16 + 8*count` publication | M0, M1 |
| M3 | OOM/returning-call premise or explicit outcome | M0 |
| M4 | General `NativeObjectRealization`; apply `publicTarget_of_realization` | M1-M3 |

## Gates

- No theorem may assume `nativeObject = sourceImage`; that is the obligation.
- The OOM path must be an explicit premise/outcome, not silently ignored.
- M4 records the compiler/ABI/allocator trust boundaries and the exact source pin.
- P1 must leave generic semantics free of ParserProof/Writer imports.
- Every item: remote focused + whole build, zero `sorryAx`, axiom census,
  public statements preserved.
- Whole-entry memory safety remains separate coverage work.

## Current state

- P1 and M0 running on `next-proof-dag-01a23129`.
- M1-M4 blocked.
- No local heavy work.
