# Superseded: the definitional lowering equality for `packNonzero`

**2 December 2026 · collector `f32c5b2`**

The byte-loop item (P4) is blocked and does not land. Its bytes remain a design
record only: `Zigolean/Lowering/Pack/Loop.lean` (sha256
`2ea1ef88d3606150009417d62daed8cf403ede179c059504c459e13ecf2cc04a`) and
`Zigolean/Lowering/Pack/Equality.lean` (`88a2cf41b47a3abf9320f507803de41e34442ee6e9e8b070fe206e6af94d743c`).
Statements are frozen; the kernel never verified them.

## Measured shapes

| Shape | Peak RSS | Result |
| --- | --- | --- |
| Frozen proof, `maxSteps 4000000`, scoped 4M heartbeats | 61,543,988 KB (58.7 GiB) | BUILD=1: heartbeat timeout at the final `rfl` (`Equality.lean:72:19`) and kernel timeout at `:53:8` |
| Same proof, no `maxSteps` overrides | 10,348,748 KB (9.9 GiB) | BUILD=1: `simp_all` exceeded simp's default 100,000 step cap at `:71:2` |
| Compositional `StateT.run_*`/`Except.bind`/`lowerStmt.eq_*`, scoped 2M heartbeats, 32 GiB cgroup | 34,359,738,368 bytes cap | `oom-kill` after ~51 s |

A `trace_state` probe showed the cause: after `simp`, the goal is still a large
unreduced `StateT`/`Except` term (nested `match` on `get v.snd`, `List.find?`),
so the closing `rfl` tries to delta-reduce the whole lowering. That is not a
budgetable proof shape; adding memory only moves the wall.

## Decision

The lowering equality is not proved by definitional unfolding. It is replaced by:

- **P12** — per-constructor evaluation equations relating each admitted
  expression and statement to its emitted step, with explicit intermediate
  states, a composed loop simulation, and a plan-time elaboration budget
  (peak RSS under 32 GiB, no `maxHeartbeats 0`).
- **P13** — the frozen `packNonzero` statements proved from P12's equations.

No P4 or P13 bytes land until a kernel build is observed green and the item's
reviews and sign-off are complete.

## Provenance

Journal: `/home/gavin/.omp/journals/zigolean/P4.md` (J013–J021). Plan:
`/home/gavin/.omp/journals/zigolean/P4.plan.md` Rev 3. Artifacts:
`/home/gavin/.omp/journals/zigolean/artifacts/`.
