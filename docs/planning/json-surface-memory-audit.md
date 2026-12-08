# JSON memory-safety: escape-list, input and tape pointer audit

Companion to `docs/planning/json-memory-safety.md`. It records what
`Zigolean/JsonSurface/Memory.lean` proves about the inventory sites assigned
to the pointer audit, what it bounds, and what stays opaque; it makes no memory-safety claim of its own.

## 1. The three models, separately

The audited sites are modelled three ways, and facts are proved in each separately:

* **Tape and count.** `rec` and `cnt` are `PtrDesc` over a `Heap`
  (`Zigolean/Writer/PushRecDefs.lean`), and `PushRecPre` bounds the writer's own
  cursor.
* **Walk buffers.** `ep`, `xp`, `doc`, `win` and `scratch` are `List Nat` read
  through the total-index functions of `Zigolean/ParserProof`, and, separately,
  allocation extents plus a byte map in the snapshot `World`/`Layout`.
* **`loadByte`.** `EExpr.loadByte` is `Slice.read?` over a `Heap`
  (`Zigolean/JsonSurface/DenoteExt/Core.lean`).

No correspondence between the three models is proved here; the
snapshot-to-compiled-state correspondence remains the residual assumption in
`Zigolean/ParserProof/SourceModel/Layout.lean`.

## 2. Declarations and the sites they cover

Region arithmetic is `Region.within_trans`/`within_byte`/`within_word32`/
`within_word64`; layout permission monotonicity is `Layout.readable_mono`/`writable_mono`.

Walk-buffer sites. Each `World` fact is a `Mem` read or write permission on the
subregion the walk addresses, from `WorldWF.covers` and `Buf.minLen`; each
`PhasePre` fact is a list-length bound for the total-index reads, `getD_agree`
ties the document and window bytes, and `doc_lt`/`win_lt` also cover the
helper's `b[...]` reads.

| Source site | Buffer and direction | Fact | Status |
| --- | --- | --- | --- |
| `walk.zig:412,472,481,504,520,531,539,545,559,579,593,599,759` | `ep[k]`, read | `PhasePre.ep_slot_lt`, `PhasePre.epAt_of_slot`, `World.ep_readable_word32` | bounded in both models; opaque at the native boundary |
| `walk.zig:302,303,343,344` | `xp[xj]`, read | `PhasePre.xp_slot_lt`, `World.xp_readable_word32` | bounded in both models; opaque at the native boundary |
| `walk.zig:352` | `win[off]`, read | `PhasePre.win_lt`, `World.win_readable_byte` | bounded in both models; opaque at the native boundary |
| `walk.zig:211-276` | selected document or padded-window byte reads through the number, literal and skip helpers | `PhasePre.doc_lt`, `PhasePre.win_lt`, `PhasePre.getD_agree`, `World.doc_readable_byte`, `World.win_readable_byte` | bounded in both models; opaque at the native boundary |
| `walk.zig:448-699` | document or padded-window byte reads | `PhasePre.doc_lt`, `PhasePre.win_lt`, `PhasePre.getD_agree`, `World.doc_readable_byte`, `World.win_readable_byte` | bounded in both models; opaque at the native boundary |
| `walk.zig:162-168,708-717` | the `Ctx` and `walk` parameters naming those buffers | the facts above | bounded as index functions; opaque at the native boundary |
| `walk.zig:345,364,383,389` | `c.scratch`, read and written | `World.scratch_writable` | the snapshot write region is bounded; the extern body is opaque |

Flat-`Mem` containment for the extern preconditions: the inner regions those
preconditions read sit inside the outer regions they make readable. Containment
only — `Mem.readable`/`Mem.writable` have no monotonicity, so no inner-region
permission follows.

| Declaration | Contained region |
| --- | --- |
| `StringBodyPre.xp_word_within` | `⟨a.xp + 4 * k, 4⟩` inside `⟨a.xp, 4 * a.nxp⟩` |
| `StringBodyPre.body_within` | `⟨a.p, a.len⟩` inside `⟨a.base, a.n + 31⟩` |
| `ValidateBodyPre.xp_word_within` | `⟨a.xp + 4 * k, 4⟩` inside `⟨a.xp, 4 * a.nxp⟩` |
| `ValidateBodyPre.body_within` | `⟨a.win + a.quote + 1, a.close - a.quote - 1⟩` inside `⟨a.win, a.close⟩` |

Tape, count and `loadByte` source sites:

| Source site | Fact | Status |
| --- | --- | --- |
| `walk.zig:144,152,161-168,424` | `PushRecPre.checkedPtrWrite`: `PushRecPre` gives `CheckedPtrWrite rec h k` | modeled in `PtrDesc`; the walk's raw `[*]u64` is opaque at the native boundary |
| `walk.zig:425,473-478` | `PushRecPre.checkedPtrRead` and the `PushRecPre.countWritable` field: `CheckedPtrRead cnt h 0` for the count read | modeled for `cnt`; the walk's scalar count cell is opaque at the native boundary |
| `DenoteExt/Core.lean:619` | `evalE_loadByte_of_read`/`evalE_loadByte_of_checked`: a successful or checked `Slice.read?` is the `loadByte` result | proved for the `Slice` model; the extern byte work is opaque |

At the use site, `checkedPtrWrite_iff` and `checkedPtrRead_iff` turn those two
predicates into `∃ h', Ptr.write? rec h k v = .ok h'` and `∃ n, Ptr.read? cnt h 0 = .ok n`.

## Relation to the staged ReleaseFast results

`Zigolean/ReleaseFast/Safety/Access.lean` proves its results at the concrete
`stagedBase`/`stagedState` instances: `staged_entry_read_bound`/`staged_epAt_le`
supply the staged entry-value bound, `staged_readable_bytes`/`staged_epAt_byte`
the byte-value bound, proved from the `Staged`/`AdapterInput` fields, not from
this module. This module's `PhasePre.doc_lt`, `win_lt`, `getD_agree`,
`ep_slot_lt`, `epAt_of_slot` and the `World` permissions are the parallel
generic facts for the same access classes at the `PhaseState`/`WorldWF` layer.
This report cites them; the module neither imports nor re-proves them; no proof
dependency or cross-model composition is claimed.

## 3. Opaque boundary

The following are named, not proved, and no declaration above closes them:

* the five `llzig_*` bodies (`llzig_string_body`, `llzig_gap_recover`,
  `llzig_body_scan`, `llzig_source_offset`, `llzig_validate_body`), whose byte
  work is trusted C;
* the two `@ptrCast` word loads at `walk.zig:214` and `walk.zig:265`;
* the scalar out-parameter dereferences at `walk.zig:225-282,321-322,393-394`,
  the `count.*`/`k.*` cursor traffic at `walk.zig:425,452-468,473-478`, and the
  exit writes at `walk.zig:762-764` (the writer's own `rec`/`cnt` cursor is the
  `PtrDesc` pair above; the walk's `k.*`/`count.*` cells there are not modelled);
* the compiled/native path and the stock-Zig transcription;
* the C staging pass (`tape_flat.c`), which belongs to the capacity and offset
  audit;
* the snapshot-to-compiled-state correspondence.

## 4. Checks

In the pinned build environment, after the last edit to the module:

* `lake build Zigolean.JsonSurface.Memory` — success (71 jobs).
* `lake env lean Zigolean/JsonSurface/Memory.lean` — 25 `#print axioms` lines:
  `propext` and `Quot.sound` only, and six of the 25 report no axioms; no `sorryAx`.
* `lake build` — success (352 jobs), building the module as an imported library
  module (replayed from the focused build's artifact) and not only as a root.

The `xp_word_within` statements keep their `StringBodyPre`/`ValidateBodyPre`
hypothesis, unused by the proof; Lean reports the binder unused and the statement keeps it.

## 5. What may be composed

The facts may be cited as: region arithmetic, layout permission monotonicity,
`Mem` permissions on the named snapshot subregions, list-length bounds for the
total-index model, flat-`Mem` containment, the writer's checked tape write and
count read at its own cursor, and the `loadByte` checked-read bridge.

They may not be composed into one memory claim: the `List` bounds and the `Mem`
permissions live in models with no proved correspondence; the flat-`Mem`
containment carries no permission monotonicity; and no `NoMemFault`, whole-JSON,
whole-walk, whole-writer or compiled-program safety statement follows.
