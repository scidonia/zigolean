# Parallel wall lanes

The wall manifests are split into per-family modules so disjoint families can
be reduced independently. Each manifest keeps one aggregator with the public
name, exact row order and content, count theorem, and anchor check:

- parser source walls: `Zigolean/ParserProof/FusedRefinement/SourceParser.lean`
  (`parserSourceWalls`, 28 rows)
- builder/input walls: `Zigolean/MemoryBridge/BuilderSourceWalls.lean`
  (`builderInputWalls`, 30 rows; `builderInputWallZ0Features`, 30 rows)
- Z0 source-closure walls: `Zigolean/Theory/ZigSubset/SourceClosure/Walls.lean`
  (`wallRows`, 50 rows)

A family reduction edits only that family's module; the aggregator changes only
when the concatenation order changes or a count theorem is retightened. Shared
types live beside each manifest in its `Types.lean`.

## Parser source walls

| Family module | Rows | Family | Owner lane |
|---|---:|---|---|
| `Zigolean/ParserProof/FusedRefinement/SourceWalls/ParserMethods.lean` | 12 | `Parser.*` entry and methods in `zigolean_fused_ext.zig` | `parser-methods` |
| `Zigolean/ParserProof/FusedRefinement/SourceWalls/FusedEntry.lean` | 3 | `validUtf8`, `materializeInner`, `materialize` | `parser-fused-entry` |
| `Zigolean/ParserProof/FusedRefinement/SourceWalls/SinkEntry.lean` | 6 | sink table, context, failure, token and adapter entries | `parser-sink-entry` |
| `Zigolean/ParserProof/FusedRefinement/SourceWalls/SinkWalk.lean` | 7 | sink walk, value loops and scalar walkers | `parser-sink-walk` |
| `Zigolean/ParserProof/FusedRefinement/SourceWalls/Types.lean` | — | shared `ParserSourceWall` | manifest owner |

## Builder/input source walls

| Family module | Rows | Family | Owner lane |
|---|---:|---|---|
| `Zigolean/MemoryBridge/BuilderSourceWalls/DomConstructors.lean` | 6 | `zigolean_dom.zig` constructor and encoder helpers | `builder-dom-constructors` |
| `Zigolean/MemoryBridge/BuilderSourceWalls/DomFused.lean` | 17 | `zigolean_dom.zig` `Fused` methods and `KeyCache` | `builder-dom-fused` |
| `Zigolean/MemoryBridge/BuilderSourceWalls/JsonExt.lean` | 6 | `zigolean_json_ext.zig` views, loads and boundary | `builder-json-ext` |
| `Zigolean/MemoryBridge/BuilderSourceWalls/FusedExt.lean` | 1 | `zigolean_fused_ext.zig` tiny-builder extern | `builder-fused-ext` |
| `Zigolean/MemoryBridge/BuilderSourceWalls/Types.lean` | — | shared `BuilderSourceWall` | manifest owner |

Each family module also owns its slice of `builderInputWallZ0Features`
(`builderInputWallZ0FeaturesDomConstructors`, `builderInputWallZ0FeaturesDomFused`,
`builderInputWallZ0FeaturesJsonExt`, `builderInputWallZ0FeaturesFusedExt`).

## Z0 source-closure feature walls

| Family module | Rows | Family | Owner lane |
|---|---:|---|---|
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/SourceForms.lean` | 11 | comptime tables, methods, pointer-field write, SIMD, float forms | `closure-source-forms` |
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/StdPointer.lean` | 9 | `std.*`, pointer/alignment, compound, labelled block, slice-for | `closure-std-pointer` |
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/JsonSurface.lean` | 11 | JsonSurface error-flow and control extension walls | `closure-json-surface` |
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/ExternBuiltins.lean` | 8 | extern boundaries and missing builtins | `closure-extern-builtins` |
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/LayoutAbi.lean` | 11 | module, ABI, generic, layout and atomic walls | `closure-layout-abi` |
| `Zigolean/Theory/ZigSubset/SourceClosure/Walls/Types.lean` | — | shared `WallKind` and `WallRow` | manifest owner |

## Base coordinates

Coordinates at base `6d160a4` after the split:

- `SourceParser.lean`: `parserSourceWalls` line 412, `parserSourceWalls_count`
  line 422.
- `BuilderSourceWalls.lean`: `builderInputWalls` line 48,
  `builderInputWalls_count` line 75.
- `SourceClosure/Walls.lean`: `wallRows` line 47, `wallRows_length` line 80.

`Zigolean/Integration/Walls.lean` records these coordinates in `wallLines`; any
lane that changes a family count updates its aggregator count theorem and the
affected `Zigolean/Integration/Walls.lean` `wallLines` entries and `wallCounts`.
