# North-star remaining DAG

**Status:** active. Base `b43f6b9`.

Terminal claim remains the one in `end-to-end-proof-dag.md`. This page records
only what is still open after E1-E4, Z0, C1-C7, D1, D2, M1, L1, L2, L29b, N1,
N3, N3b, N4, N4b and N5.

## Remaining items

| ID | Work | Depends on | Completion gate |
| --- | --- | --- | --- |
| R1 | C5 concrete completion / non-vacuity for the N2 source relation | signed N2 ledger | concrete completion or explicit statement wall |
| R2 | N2 parser refinement from actual Zig source, not only pinned transcription | R1, R5 | source-denotation refinement theorem or wall |
| R3 | N3 encoder gaps: cursor `putIntUnchecked`, exact pin/anchor coverage, snapshots/options/adapters | N3b, N4b | all gaps proved or explicit walls |
| R4 | Memory closure: `ParserAdmissible`, `InputOps.Admissible`, `SinkGrow.ok`, C2 duplicate ownership, C3 raw-pointer/buffer release | N4b | all M2/M3 obligations discharged or explicit walls |
| R5 | Z0 feature closure and real Zig source encoding for the shipped parser/encoder (replace hand transcriptions where possible) | Z0, N5 | source encoding + denotation coverage for the actual functions used |
| R6 | Z1-Z2 parser algorithm/model refinement | R2, R5, L1, L2 | parser refinement theorem |
| R7 | Z3-Z4 CPython builder refinement | R4, R6, C1-C7 | loads construction refinement |
| R8 | Z5-Z8 encoder source refinement, CPython read/snapshot/option/adapter refinement | R3, R4, R5, D1, D2 | dumps refinement theorem |
| R9 | M2-M3 memory-safety proofs for shipped parser/encoder and CPython boundary | R4, R6, R8 | fault-freedom/UAF/double-free/OOB/invalid-free theorem |
| R10 | X1/X2/X6 integration: `loads_dumps`, `dumps_loads`, final report | R6-R9 | end-to-end theorem under X3-X5 |
| R11 | M5 performance preservation and like-for-like benchmark gate | R6-R9 | public loads/dumps at or above orjson parity on the required corpus |

## External items

X3 (Zig compiler), X4/C8 (CPython interpreter), and X5 (libc/allocator/machine)
remain external. The repository can produce a theorem conditional on their
semantics or models; it cannot prove those implementations here.

## Current known blockers carried forward

- N2/R2: parser leaf slices (`isWs`, `isDigit`, `isRunEnd`, `isNoncharacter`), `digitRun`/`digitValue`, `specialMask`, `Hex4`/`hex4At`, the parser error-flow slices `Parser.fail`/`Parser.failDepth`, the sink literal-check slice `sink.neLit`, the sink byte-scan slice `sink.hasNoncharByte`, the sink number-grammar slice `sink.numGrammar`, the sink error-writer slices `sink.walkInvalid`/`sink.walkLimit`, the sink reject-map slice `sink.rejectOf`, the sink trailing-UTF-8 slice `sink.utf8TailComplete`, the fused `isAscii` slice, and the fused `shortUtf8` slice are source-encoded from exact pinned slices with Z0 denotations; the shipped parser entry and methods remain outside the source subset, with 31 exact method/slice blockers recorded in `ParserProof.FusedRefinement.parserSourceWalls`; the full parser `RefinesSource` instance is not claimed.
- N3b: cursor `putIntUnchecked` dispatch, pin/anchor coverage, buffer-span duplication.
- N4b: `ParserAdmissible`, `InputOps.Admissible`, `SinkGrow.ok`, C2 duplicate ownership, C3 raw-pointer/buffer release. R4c advances multiplicity-aware dict pair ownership, a `PayloadSource`-indexed bytearray/memoryview raw-payload image with one-borrow release, and reduces the builder/input/parser source wall manifest from 50 to 47 rows. C3b closes duplicate-key `dictReplace` and the frame-based pair loop under `Invocation.MultiSafe`, adds exact source pins and source-level denotations/memory-safety contracts for the tractable builder constructor/`retainCached`/`utf8Step`/`DocView.deinit` rows, and historically recorded the required Z0 features for the then-47 remaining source wall rows (`BuilderSourceWalls.builderInputWallZ0Features`; the source-level contracts live in `MemoryBridge.BuilderSourceContracts`). The raw-payload walls remain exact: `PyObject` still lacks bytearray/memoryview payload constructors, `BufferLength` is not exact on non-bytes cells, last-reference C3 release still erases the cell, and C3 raw-pointer/token posts remain arbitrary (`MemoryBridge.R4cChecks` records the residual walls and evidence). C3c reduces the builder/input source wall manifest from 47 to 40 rows by removing the seven rows whose exact pins, denotations and memory-safety contracts are closed in `BuilderSourceContracts` (`newUnsigned`, `newSigned`, `newFloat`, `newEmptyList`, `newEmptyDict`, `utf8Step`, `DocView.deinit`), and updates `builderInputWallZ0Features` to record only the remaining missing features after the C1d bare-identifier call/optional/error/pointer-field forms (method/qualified call targets remain missing). `retainCached`, `newNone`, `newTrue`, `newFalse` and `newUtf8String` remain walls because the models abstract the low 32-bit lane/alias/wrap store or the string's contents; the seven refined candidate rows `newBigInt`, `newFloatLexeme`, `newAsciiString`, `newUnicodeKnown`, `newUnicodeFromCodes`, `newListFromRefs` and `newDictFromRefs` remain walls because the existing models do not yet compose their exact source transitions (cString/failure, Unicode write-loop storage and contents, PyListObject slot layout/stores, dict hash failure/slot clearing/failure ownership). The five raw-payload walls stay exact because none is closed by the C3 contracts.
- N5/R5: source closure now covers the shipped `Options.fromBits`, `isNoncharacter`, `isWs` (fused and sink), `isDigit`, `isRunEnd`, `digitRun`, `digitValue`, `needsEscape`, `specialMask`, `Hex4`/`hex4At`, `Parser.fail`/`Parser.failDepth` (with their `Refusal`/`Parser` layout and constant pins), `sink.neLit` (over an initialized eight-byte buffer and eight-byte `ei` target, `ln < 8`), `sink.hasNoncharByte` (over an initialized document buffer of `n` bytes, `n + 32 < 2 ^ 64`), `sink.numGrammar` (over an initialized document buffer of `n + 16` bytes, `n + 16 < 2 ^ 64`), `sink.rejectOf` (over every 32-bit `c_int` pattern with the pinned `Reject`/`reason` constants), `sink.utf8TailComplete` (over an initialized document buffer of `n` bytes, `n < 2 ^ 64`), `isAscii` (over an initialized document buffer of `n` bytes, `n + 32 < 2 ^ 64`), `shortUtf8` (over an initialized document buffer of `n` bytes, `n + 4 < 2 ^ 64`), and `sink.walkInvalid`/`sink.walkLimit` slices with parser+encoder guards, anchors/hashes, and denotations; source pins cover 33 slices; the 52-row feature wall manifest records the remaining forms (the remaining `pointerFieldWrite` row anchors `materializeInner`'s `out.status` write, whose slice is blocked by its other constructs rather than the scalar write form); `@reduce(.Or, …)` on unsigned vectors is modeled while other vector reductions remain unsupported; f64 scalar globals admitted as bit patterns while f64 arithmetic/formatting/literals remain unsupported.
- D2: S8 is now unconditional via N1; C5-style float semantics remain as proved.
- L2: L29b landed; no open semantic item from L2 is carried here.

## Execution waves

1. R1, R3, R4, R5 in parallel.
2. R2 and R6 after R1/R5.
3. R7 and R8 after R4/R6/R3.
4. R9, R10, R11.
