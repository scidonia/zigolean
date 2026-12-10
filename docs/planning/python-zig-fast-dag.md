# Python fast path: Zig-only DAG

**Status:** active. Supersedes the removed C+yyjson prototype.

The fast Python path must use our parser and Zig. No C parser and no yyjson.

| ID | Work | State |
|---|---|---|
| ZP0 | Remove C+yyjson prototype; retain `python/` Zig extension as the base | done |
| ZP1 | Typed DOM in Zig over the existing parser output | next |
| ZP2 | Direct CPython builder in Zig: presized lists/dicts, known-hash inserts, key cache | blocked on ZP1 |
| ZP3 | Parser sink that emits typed nodes directly, removing the token tape from Python | blocked on ZP1 |
| ZP4 | Differential corpus and like-for-like performance medians | blocked on ZP2 |
| ZP5 | Wheel packaging and cutover | blocked on ZP4 |

## Constraints

- `python/` remains a Zig extension; no C extension, no yyjson.
- The Lean/tape path remains the proof path.
- The Python DOM/builder is performance code validated differentially; it is not a
  Lean proof target.
- No merge of a performance variant until it beats or matches the Zig baseline
  without semantic regressions.
