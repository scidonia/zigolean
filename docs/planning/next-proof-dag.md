# Next proof DAG: returned-object realization

**Status:** closed. Base `86143e5`; final `main` `e4d041a`.
Recommendation: `docs/planning/zigolean-next-proof-recommendations-23674cd.md`.

## Items

| ID | Work | Result |
|---|---|---|
| P1 | Generic `Ptr.read?_storeBytes_self`; replace specialized u64/u32 bodies | done; all element widths; net -88 lines / -762 tokens |
| M0 | Adapter memory/ABI model; input-too-long branch; OOM decision | done; `AdapterModel.lean` |
| M1 | Input-too-long branch theorem against `sourceImage` | done; `InputTooLongImage.lean` |
| M2 | Common return path; producer obligation; `16 + 8*count` | done conditionally; `CommonReturnImage.lean` |
| M3 | Returning-call/OOM premise or explicit outcome | done; `ReturningCall.lean` |
| M4 | General `NativeObjectRealization`; apply `publicTarget_of_realization` | done conditionally; `RealizationAssembly.lean` |

## Result

M4 proves, per input, `NativeObjectResidual` -> `NativeObjectRealization` ->
`publicTarget` under `SourceRealizationAt`: the failing branch uses
`NativeObjectModeledAt`; the passing branch uses `CommonProducerAt` with
`ProducerResultAt`. `AdapterReturns` is derived, not assumed. The concrete
too-long package is inhabited.

**Not claimed:** unconditional `NativeObjectRealization`. The first missing
semantic operation is a total producer result read off `producedExecution bs`
(staging -> status/offset/count/records); until that is proved,
`ProducerResultAt` remains an explicit hypothesis, including the staged-success
records-to-walk-tape link. The OOM panic remains outside the returning premise.
Trust rows remain compiler fidelity, symbol selection, Lean runtime ABI, and the
producer/allocator contract.

## Gates

- No theorem assumes `nativeObject = sourceImage`.
- No silent OOM exclusion; M3 records the nondeterministic adapter relation and
  the returning premise.
- All builds remote; focused/whole green; zero `sorryAx`; axioms within
  `{propext, Classical.choice, Quot.sound}`.
- Final z1 and z7 checks green.
- Whole-entry memory safety remains separate coverage work.
