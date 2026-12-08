# Two-stream contract: the shared Lean/Zig ABI and the `ep` buffer

## 1. Scope and source revisions

This page is a source-pinned contract, not a proof. It states what the repository's Lean declaration
and the scored native implementation jointly determine about the public entry `nativeTapeRun` and
about the internal `ep` buffer that carries stage-1 positions from the producer to the walk. Every
claim is tied to a `path:line` in one of the trees below or to a named Lean declaration. Three kinds
of sentence appear and are marked:

- **Source.** The cited line or declaration states this.
- **Inference.** The cited bytes do not state it, but this page reads it from them; the reading is
  named so it can be checked.
- **Open.** The fact is not settled by the sources read here; it is listed in section 12 with a
  responsible stream.

Two facts about identity are easy to conflate and are kept apart throughout. The **Lean declaration
pin** is Lean-LLVM `dcfcb07491d200cde9179b59e044a0f49a3db722` (dcfcb07), the revision
`lakefile.toml:8` requires. The **scored native implementation** is Lean-LLVM
`89250da2e85080b0c4aaa4a8da87fc96863eea6c` (89250da), the revision `source-verification/pin.md:14`
pins and the fourteen rows of `source-verification/SHA256SUMS` verify. A third tree is the vendored
Zig transcription at `beb66c7ed5d7a5254e42573ef23a3dff3fef350b` (beb66c7), named by
`json-surface/spec/README.md:7` and hashed by `json-surface/checks/kernel/SHA256SUMS:1`.

| Label | Tree | Revision / identity | Identified by |
| --- | --- | --- | --- |
| WT | this repository | `0e7e17f3de83cfd14a5827eb7d08cd0607682fc5` | the checkout this page describes |
| DECL | WT vendor copy of Lean-LLVM | dcfcb07 | `lakefile.toml:8` |
| SC | scored native Lean-LLVM source | 89250da | `source-verification/pin.md:14`; 14 rows in `source-verification/SHA256SUMS` |
| VZ | WT vendored Zig transcription | beb66c7 | `json-surface/spec/README.md:7`; `json-surface/checks/kernel/SHA256SUMS:1` |
| D1 | dcfcb07 native checkout | dcfcb07 | comparison only, not a contract tree; not the vendored DECL tree, which contains no `kernel/json` |

`ByteArray` is Lean's byte array, the input and the result type of the entry. `ParseError` is the
reference parser's error type; its `Reject` payload names the syntax failure. `NativeTape` is the
Lean record of a successful call: the caller's `input`, the packed `buffer`, and `count`
(`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:83-86`). `Tape` and "the packed tape" below
mean the `buffer` word stream, not a heap object.

The split is a contract boundary, not a preference: the declaration's names are read from DECL, and
the adapter, producer and consumer bytes are read from SC. A C line in the dcfcb07 native checkout
(D1, comparison only) is never a substitute for a scored line. The vendored Zig at VZ is a transcription to read for orientation; it
is not the bytes the scored archive links (open question Q1).

Hashes used here:

| File | Revision | sha256 | Manifest row |
| --- | --- | --- | --- |
| `kernel/json/zig/walk.zig` | 89250da | `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845` | `source-verification/SHA256SUMS:1` |
| `kernel/json/tape_abi.c` | 89250da | `409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5` | `source-verification/SHA256SUMS:11` |
| `kernel/json/tape_flat.c` | 89250da | `e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016` | `source-verification/SHA256SUMS:10` |
| `kernel/json/tape_flat_walk.c` | 89250da | `93bb66f320c71406f7cadc133c3c4fe6e5417555d931560b67ef914bd4160b72` | `source-verification/SHA256SUMS:13` |
| `kernel/json/tape_native.h` | 89250da | `c7211931764a6400d2e94cbb87676a730e808086cd82232de3264b550a38014f` | `source-verification/SHA256SUMS:12` |
| `json/zig/walk.zig` | beb66c7 | `7dd566c280a58ea7a8c3f677353ddd9a1ee5a82b494ccd7edc5b61800baa4c1b` | `json-surface/checks/kernel/SHA256SUMS:1` |

The manifest row is the identity of a file, not a statement about its behavior. A hash match says
"these bytes", never "this semantics".

## 2. Public Lean ABI

```lean
@[extern "leanllvm_json_tape_native"]
opaque nativeTapeRun (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) :
    ByteArray
```

`nativeTapeRun` is `opaque`: no Lean term is this function, and the adapter is its body
(`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:114-117`). `leanllvm_json_tape_native` is the
extern symbol the adapter exports.

| Property | Contract | Anchor |
| --- | --- | --- |
| Parameters | `input : ByteArray`; `maxInput`, `maxDepth`, `maxTokens : UInt64` | `ParseNative.lean:117` |
| Result | one `ByteArray`, the packed result | `ParseNative.lean:117-118` |
| Extern symbol | `leanllvm_json_tape_native` | `ParseNative.lean:116` |
| Input ownership | owned by the runtime for the call; released by the adapter after the last read | `kernel/json/tape_abi.c:47-49` |
| Output ownership | the returned object is owned by the caller | `tape_abi.c:48-49` |
| No interior pointer | nothing returned points into the input or any other object | `tape_abi.c:54` |
| Allocation failure | panics the runtime; it is not a returned status | `tape_abi.c:54-57` |
| Reentrancy | no runtime call beyond allocation, array access and ownership; no lock, no state between calls | `tape_abi.c:57-58`, `tape_abi.c:97`, `tape_abi.c:129-133`, `tape_abi.c:138`, `tape_abi.c:146` |

The adapter reads `n = lean_sarray_size(input)` and a borrowed data pointer, and calls `lean_dec` on
the input before it returns (`tape_abi.c:108-109`, `tape_abi.c:138-139`). The result object is a
fresh single allocation in one of two shapes: the fast path's
`lean_alloc_sarray(1, 16, 16 + 8*cap)` (`tape_abi.c:50`, implemented at `tape_abi.c:129-131`) and
the header-only `lean_alloc_sarray(1, 16, 16)` (`tape_abi.c:53`, implemented at `tape_abi.c:97`).
Neither shape returns a pointer into the input.

## 3. Packed result layout and error mapping

Word 0 is the header word exactly as the adapter composes it:

    status | reason << 8 | found << 16 | lit << 24

(`kernel/json/tape_abi.c:143`). Word 1 is `offset` (`tape_abi.c:145`). Records begin at byte 16, one
little-endian 64-bit word each, `count` of them, and the object's size is `16 + 8*count`
(`tape_abi.c:146-147`; `ParseNative.lean:28-40`; `ParseNative.lean:89`). The record's own fields are
bits 0..3 kind, 4..33 start, 34..63 stop (`ParseNative.lean:50-56`), with the kind vocabulary fixed
by `recordToken` (`ParseNative.lean:60-74`). The header sizes are the constants
`TAPE_ABI_HEADER_BYTES 16u` and `TAPE_ABI_RECORD_BYTES 8u` (`tape_abi.c:79-80`).

| Status | Meaning | Header diagnostic |
| --- | --- | --- |
| 0 | `ParseError`'s acceptance | `decodeNativeOut` builds `NativeTape` with `count = (size - 16) / 8` |
| 1 | `ParseError.invalid` | producer diagnostic word; the entry returns the replay's `ParseError`, with `producerRefusal` only if the replay accepts |
| 2 | `ParseError.inputTooLong` | producer diagnostic word; the entry returns the replay's `ParseError`, with `producerRefusal` only if the replay accepts |
| 3 | `ParseError.depthExceeded` | producer diagnostic word; the entry returns the replay's `ParseError`, with `producerRefusal` only if the replay accepts |
| 4 | `ParseError.outOfCapacity` | producer diagnostic word; the entry returns the replay's `ParseError`, with `producerRefusal` only if the replay accepts |
| 5 | producer allocation failure (`tape_flat.c:375`, `tape_flat.c:381`) | converted by the adapter to a runtime panic (`tape_abi.c:140-141`); never an object |

Statuses 1..4 name the producer's decision, not necessarily the entry's returned error: on any
nonzero status `decodeNativeOut` replays the reference parser on the same bytes and limits and
returns that `ParseError`, falling back to `producerRefusal` only if the replay accepts
(`ParseNative.lean:182-185`).

Statuses 0..5 are `TAPE_STATUS_OK` through `TAPE_STATUS_NO_MEMORY` (`kernel/json/tape_native.h:57-62`),
and the Lean side states the same four `ParseError` outcomes in its own order
(`ParseNative.lean:38-41`). The reason byte is `Reject`'s constructor order: 0 none, 1
`unexpectedEnd`, 2 `unexpectedByte`, 3 `badLiteral`, 4 `badNumber`, 5 `unterminatedString`, 6
`badEscape`, 7 `badUTF8`, 8 `unpairedSurrogate`, 9 `noncharacter`, 10 `controlCharacter`, 11
`expectedColon`, 12 `expectedComma`, 13 `expectedCloseBracket`, 14 `expectedCloseBrace`, 15
`trailingData`, 16 `byteOrderMark` (`tape_native.h:64-81`; the decoder is
`ParseNative.lean:120-142`). `found` is `data[offset]` only when `offset < n`, and `lit`
discriminates `true`/`false`/`null` for a bad literal (`tape_abi.c:30-32`,
`ParseNative.lean:126-129`).

`decodeNativeOut` (`ParseNative.lean:173`) reads status, reason, found, lit and offset from the
header. On status 0 it returns the `NativeTape` with `count = (out.size - 16) / 8`
(`ParseNative.lean:181`). On any other status it **replays `parseBytes` on the same bytes and
limits**; if the replay errors, that reference error is returned verbatim, and only if the replay
accepts does the entry fall back to `producerRefusal` (`ParseNative.lean:182-185`,
`ParseNative.lean:147-153`). The replay is sound under one hypothesis — the producer accepts exactly
the documents the reference accepts — which the source says a 372-row differential observes and no
theorem states (`ParseNative.lean:169-172`).

## 4. Build and link boundary

The ReleaseFast entry-check executable links `libnative_tape_zig.a` through `moreLinkArgs`
(`lakefile.toml:22`). The archive is the baseline archive with `tape_abi.o` removed and four objects
added: `tape_abi_zig.o`, `tape_flat_zig.o`, `c_helpers.o`, `walk_fast.o`
(`Zigolean/ReleaseFast/Differential/public-build.sh:149-150`).

| Element | Value | Anchor |
| --- | --- | --- |
| Linked archive | `libnative_tape_zig.a` | `lakefile.toml:22` |
| Baseline adaptation | copy baseline, `ar d … tape_abi.o` | `public-build.sh:149` |
| Added adapter object | `tape_abi_zig.o` built with `-DTAPE_ABI_ZIG=1` | `public-build.sh:145`, `public-build.sh:150` |
| Added staging object | `tape_flat_zig.o` from `tape_flat.c` with `-DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig` | `public-build.sh:136`, `public-build.sh:142` |
| Added walk object | `walk_fast.o` from `kernel/json/zig/walk_matched.zig` | `public-build.sh:128` |
| Added helper object | `c_helpers.o` from `kernel/json/zig/c_helpers.c` | `public-build.sh:133` |
| Selection | `TAPE_ABI_ZIG` chooses the producer the adapter calls | `tape_abi.c:160-171` |
| Entry chain | Lean extern → `leanllvm_json_tape_flat_zig` → one of three walk exports | `Zigolean/ReleaseFast/Public/FREEZE.md:20-24` |

**Source.** With `TAPE_ABI_ZIG` unset the adapter calls `leanllvm_json_tape_flat`; at 1 it calls
`leanllvm_json_tape_flat_zig`, whose staging is the same `tape_flat.c` under a different entry name
and whose walk is the Zig instance (`tape_abi.c:60-70`, `tape_abi.c:164-168`). The public Lean
symbols, the object layout, the delivery entry and the refusal channel are unchanged either way
(`tape_abi.c:66-70`).

**Inference.** The four added objects split by language: `tape_abi_zig.o` is C (`tape_abi.c` with
`-DTAPE_ABI_ZIG=1`, `public-build.sh:145`), `tape_flat_zig.o` is C (`tape_flat.c` under the Zig entry
name, `public-build.sh:136`), `c_helpers.o` is C (`kernel/json/zig/c_helpers.c`,
`public-build.sh:133`), and `walk_fast.o` is Zig (`walk_matched.zig`, `public-build.sh:128`). The
emitter (`leanllvm_json_entry_auto`) still comes from the baseline archive's `entry.o`
(`public-build.sh:118-121`). Zig supplies the walk only. The scored
`leanllvm_json_tape_native` is therefore defined by `tape_abi_zig.o`, not by Zig.

## 5. The `ep` buffer: producer side

`ep` is the stage-1 entry stream: the positions of set lanes in block order, stored as 32-bit words.
It is one region inside the producer's single `malloc`, not part of the public Lean ABI (section 2's
result is the packed `ByteArray` only). `n` is the input length in bytes; `nblk = (n + 63) >> 6` is
the number of 64-byte blocks; `ep_words = nblk * 64 + 8` is the region's capacity in elements. Two
counts are in play and are kept apart: `K_c` is the compiled emitter's returned cursor — the number
of positions it appended to `ep` — and `K_m` is the model's
`(stage1Positions (docU8 doc n)).length`. Each is at most `n`; `K_c = K_m` is Q8, not a fact.

| Property | Value | Anchor |
| --- | --- | --- |
| Element | `uint32_t`, 4 bytes | `kernel/json/tape_flat.c:389` |
| Alignment | the `ent`, `ep` and `xp` regions start on 16-byte boundaries; `scratch` and `window` follow without an alignment step | `tape_flat.c:385-391`, `tape_flat.c:397`, `tape_flat.c:400` |
| Block count | `nblk = (n + 63) >> 6` | `tape_flat.c:356` |
| Compiled count | `K_c` = the emitter's returned cursor, at most `n` | `tape_flat.c:446`, `tape_flat.c:434-435` |
| Model count | `K_m = (stage1Positions (docU8 doc n)).length`, at most `n` | `Defs.lean:49`, `Defs.lean:208` |
| Count identity | `K_c = K_m` is Q8, not a fact | `Defs.lean:26-29` |
| Capacity | `ep_words = nblk * 64 + 8` elements | `tape_flat.c:357` |
| Storage | one `malloc` whose size includes `ep_words + xp_words` words | `tape_flat.c:372-373`, `tape_flat.c:379` |
| Position value | `64 * (blk0 + i) + lane` per set lane, truncated to 32 bits | `kernel/json/entry.h:20-22` |
| Truncation bound | `TAPE_INPUT_BOUND = 2^30 - 1`, checked before staging | `tape_native.h:95`, `tape_abi.c:117`, `tape_flat.c:344` |
| Sentinels | eight slots set to `n` past the stream | `tape_flat.c:64`, `tape_flat.c:505-506` |
| Window | 3 bytes before and 128 after `n`, zeroed | `tape_flat.c:58-59`, `tape_flat.c:403-404` |
| Walk scratch | `n + 64` bytes (`TAPE_US_SLACK`) | `tape_flat.c:56`, `tape_flat.c:369` |
| Observation hook | `FLAT_DUMP_IR` only; absent from the shipped build | `tape_flat.c:79-84`, `tape_flat.c:520-522` |

`entry.h` gives the physical write bound the four emitters share: bytes of `out` outside `[k, k'+8)`
are not written, where `k` is the incoming cursor and `k'` the returned one. POS8 writes one
eight-lane group per mask byte whatever the byte holds, so its last written lane is `k' + 7`; B8
writes exactly its count above eight lanes and eight slots below, so its last written lane is
`k' + 6`; B3 writes three slots, then four more above three lanes, and exactly its count above
seven, so its last written lane is `k' + 2` (`entry.h:24-34`). The scored build compiles the
staging with `-DFLAT_EMIT_AUTO=1` (`public-build.sh:138`), and `auto` sends a block to POS8 when its
set-lane count is at least 13 and to B3 otherwise (`kernel/json/entry.c:191`,
`entry.c:202-205`), through `leanllvm_json_entry_auto` (`entry.c:240`).

| Region | Producer action | Anchor |
| --- | --- | --- |
| `[0, ep_words)` | the allocation's extent for `ep` | `tape_flat.c:357`, `tape_flat.c:390` |
| emitter write `[k, k')` | the positions, in order | `entry.h:20-22` |
| emitter physical write `[k, k'+8)` | slack lanes hold whatever the stores left | `entry.h:24-34` |
| `[0, K_c)` | the positions (batch or per-block emitter) | `tape_flat.c:446`, `tape_flat.c:459` |
| `[K_c, K_c+8)` | `n`, the eight sentinels | `tape_flat.c:505-506` |
| `[K_c+8, ep_words)` | untouched | inference from the two writes above |

**Source.** The input bound is checked before staging (`tape_abi.c:117-121`,
`tape_flat.c:344-348`), so a document at or above `2^30` bytes is refused as `inputTooLong` before
any position is written; the 32-bit truncation that `entry.h:36-38` records cannot occur on the
public path. On other paths the truncation is real: the base is `(uint32_t)((blk0 + i) << 6)`.

**Inference.** Because the finalized cursor is `K_c` and the sentinel loop starts from it, the last
initialized element is `K_c+7`; nothing in the producer writes an element at or above `K_c+8`. Since
`K_c ≤ n ≤ nblk * 64 < ep_words`, the untouched suffix may be non-empty. Section 7 states what may
and may not be assumed about it.

## 6. The `ep` buffer: consumer read contract

The flat consumer is sentinel-terminated and takes no input entry count: its signature takes `ep`
and the document, and writes the token `count` through an output pointer
(`kernel/json/tape_flat_walk.c:1163-1172`, `tape_flat_walk.c:1167`); the producer publishes it at
`kernel/json/tape_flat.c:559`. The count is an output, not an input. Its header states the
convention: the sentinel is a position, not a byte the walk may load; at each of the six states that
would read `b[ep[k]]` — `value`, `obj_first`, `obj_key`, `expect_colon`, `arr_first`,
`after_value` — the position is compared with `n` first, so the base may be the document itself
(`kernel/json/tape_flat_walk.c:33-37`). The walk sets `c.ix = ep` and `c.nix = UINT64_MAX`, "every
read lands on the sentinel past the stream" (`tape_flat_walk.c:1214-1215`). The document-walk entry
comment states the bound: `ep` carries the entry positions with **at least two** `n` sentinels past
its counted stream (`tape_flat_walk.c:1160-1161`).

| Site | Read | Guard after the read |
| --- | --- | --- |
| `value` | `p = ep[k++]` | `if (p >= n)` refuse `unexpectedByte` |
| `obj_first` | `p = ep[k]` | `if (p >= n)`; the position is consumed only on a match |
| `obj_key` | `p = ep[k]` | `if (p >= n)`; consumed only on a match |
| `key_body` / `string_value` | `close = ep[k++]` | `close >= n` is `unexpectedEnd` |
| `expect_colon` | `p = ep[k++]` | `if (p >= n)` is `expectedColon` |
| `arr_first` | `p = ep[k]` | `if (p >= n)`; consumed only on a match |
| `after_value`, root | `if (ep[k] < n)` | a real entry below the sentinel is trailing data |
| `after_value`, nested | `p = ep[k++]` | `if (p >= n)` is `expectedComma` |
| `scalar` | `uint64_t ip = ep[k]` | a lookahead; consumed by `after_value`, not here |

The exact rows are `tape_flat_walk.c:1219-1220` (`value`), `tape_flat_walk.c:1249-1250` and
`tape_flat_walk.c:1264-1265` (the two peeks), `tape_flat_walk.c:1272-1273` and
`tape_flat_walk.c:1289-1290` (the two closes), `tape_flat_walk.c:1303-1304` (`expect_colon`),
`tape_flat_walk.c:1310-1311` (`arr_first`), `tape_flat_walk.c:1334` (the root trailing check),
`tape_flat_walk.c:1338-1339` (the nested separator), and `tape_flat_walk.c:1363` (the scalar
lookahead).

**Inference.** The sites use two mechanisms. The consumed-read sites — `value`, `expect_colon`, the
two closes and the nested separator — do `ep[k++]` and then test the position they read, refusing
when it is `>= n`. The peek sites — `obj_first`, `obj_key` and `arr_first` — test before consuming.
On a legal stream the read that terminates the stream is a guard-first peek at the sentinel, so the
highest index loaded is `K_c` and the cursor cannot pass it. The source's own conservative bound is
two slots (`tape_flat_walk.c:1160-1161`), and eight slots exist (`tape_flat.c:61-64`), so the
contract states two. The remaining refusal path is `od_gap_recover`: `llzig_gap_recover` copies the
walk's cursor and `nix` into the committed `OdCur` (`kernel/json/zig/c_helpers.c:65-90`,
`c_helpers.c:80`), and `od_gap_recover` reads `c->ix[c->k]` only when `c->k < c->nix`
(`kernel/json/measured/p16.c:453-455`). Because the flat walk sets `nix` to `UINT64_MAX`
(`tape_flat_walk.c:1215`), that guard is always true, so the gap-recovery index is whatever the walk
left in `c.k`, which the sites above bound by `K_c` on the legal stream.

**Open.** Whether a path through 89250da's sites, `c_helpers.c`'s gap recovery, or the Zig walk can
reach `ep[K_c+1]` is Q2. The Zig walk mirrors the same discipline: `c.ep[c.k]` after the guard
(`kernel/json/zig/walk.zig:414`, `walk.zig:449`), the `arr_first` peek (`walk.zig:598`, `walk.zig:600`),
and the root trailing check (`walk.zig:821-822`).

**Recorded comparison, not a contract row.** In D1, the dcfcb07 native checkout — comparison only,
not a contract tree, and not the vendored DECL tree — the `value` state consumes `ep[k++]` (D1
`tape_flat_walk.c:1200`) and the `obj_first` peek reads `ep[k]` (D1 `tape_flat_walk.c:1229`) with no
`p >= n` guard before the byte load, so an unguarded consume can walk further into the stream than
the scored guards allow. The two line anchors are relative to D1, not SC. The observation explains
why the contract keeps two slots rather than one, and it is not evidence about 89250da.

## 7. The compiled initialized prefix and the unread tail

This is the sharpest distinction on the page. The compiled producer and the Lean model are
*intended* to agree on `[0, K_c)` versus `[0, K_m)`, and on where the eight-slot sentinel region
starts; neither the prefix identity nor the start identity (`K_c = K_m`) is established here (Q8).
The unconditional fact is narrower: each producer writes the value `n` in its own eight-slot region
after its own count (`tape_flat.c:505-506`; `Defs.lean:238`), and the regions coincide only if
`K_c = K_m`. Beyond the sentinel regions they **do not agree** in any cited sense.

| Compiled region | Compiled producer (89250da) | Model region and content | Equal? |
| --- | --- | --- | --- |
| `[0, K_c)` | the positions, written by the emitter (`entry.h:20-22`, `tape_flat.c:451-459`) | `[0, K_m)` = `stage1Positions (docU8 doc n)` (`Defs.lean:49-51`) | target equality; producer obligation, not proved here (`Defs.lean:26-29`) |
| `[K_c, K_c+8)` | `n`, eight sentinel writes (`tape_flat.c:505-506`) | `[K_m, K_m+8)` = `n` (`Defs.lean:238`) | same value `n`; same region only if `K_c = K_m` (Q8) |
| `[K_c+8, ep_words)` | untouched | `[K_m+8, n+8)` = `n` | **no source basis**: the compiled bytes are uninitialized; the offsets line up only if `K_c = K_m` |
| beyond `n+8` | untouched, up to `ep_words` | absent: the array is `n+8` long | different lengths |

The model's `entryArrayOf` is `stage1Positions bs ++ replicate (n + 8 - length) n`, and `entryArray`
is its document form (`Zigolean/ParserProof/Stage1/Defs.lean:55`, `Defs.lean:59`); its length is
`n+8` (`Defs.lean:218`) and its sentinel theorem covers `K_m ≤ k < n+8` (`Defs.lean:238`). The
compiled producer writes `n` only for `i < 8` after its own cursor (`tape_flat.c:505-506`). The model
therefore holds `n` in `[K_m+8, n+8)` whenever `K_m < n`, while the compiled buffer is uninitialized
from `K_c+8`; under the intended `K_c = K_m` those are the same offsets, and no cited source states
the compiled bytes' content.

Two shapes are therefore admissible for a byte-level representation, and nothing else is:

1. **Read-prefix plus sentinel.** Relate `[0, K_c)` to the compiled positions and `[K_c, K_c+8)` to
   `n`, and state no property of `[K_c+8, cap)`. The model side then needs `K_c = K_m` (Q8); the
   consumer read bound of section 6 makes the compiled side sufficient.
2. **Unread-tail proof.** Prove `[K_c+8, ep_words)` unreachable from the walk, and then it may be
   left unconstrained.

What is not admissible, and must not be advertised, is a theorem of the form
`∀ k < n+8, mem.word32 (base + 4*k) = (entryArray doc n).getD k n`: the compiled producer does not
establish it, and the statement presumes `K_c = K_m`. The model's length (`n+8`) and the compiled
capacity (`ep_words`) are also two different numbers; `n + 8 ≤ compiledEpSlots n` is a *fit* fact,
carried as `StagingSlotFit.ep` (`Zigolean/ReleaseFast/Public/Staging.lean:73`) and discharged with
`le_blockCount_mul_64` (`Staging.lean:210`), where `compiledEpSlots` is `blockCount n * 64 + 8`
(`Zigolean/ReleaseFast/Public/Freeze.lean:160`). It is not a content equality.

## 8. Lean model bridge

The repository's existing vocabulary is the bridge; no competing predicate is introduced.

| Name | Meaning | Anchor |
| --- | --- | --- |
| `stage1Positions` | the set lanes of each block's stage-1 word, in block order | `Defs.lean:49` |
| `entryArrayOf` | the positions, then `n` in every slot up to `n+8` | `Defs.lean:55` |
| `entryArray` | `entryArrayOf (docU8 doc n) n` | `Defs.lean:59` |
| `entryArray_length` | `(entryArray doc n).length = n + 8` | `Defs.lean:218` |
| `entryArray_sentinel` | `K_m ≤ k → k < n+8 → (entryArray doc n).getD k 0 = n` | `Defs.lean:238` |
| `Spec` | `Spec doc n ep := ep = entryArray doc n` | `Zigolean/ParserProof/Stage1/StageContract.lean:36` |
| `StagingEntryFacts` | the staged entry's facts, including the four `ep` fields | `Zigolean/ReleaseFast/Public/Staging.lean:102` |
| `epLength` | `st.ep.length = st.n + 8` | `Staging.lean:109` |
| `epSpec` | `Spec st.doc st.n st.ep` | `Staging.lean:110` |
| `epSentinel` | `n` on `[K_m, n+8)` | `Staging.lean:112` |
| `epReadBound` | `k < n+8 → st.ep.getD k 0 ≤ st.n` | `Staging.lean:114` |
| model `epAt` | `ep.getD k n`, the document end past the array | `Defs.lean:62` |

A byte-level `EntriesRep` is proposed, not declared here:

```lean
-- Proposed for Stream A; not a declaration in this repository.
-- `K` is the compiled count `K_c`; the model count is `K_m`.
structure EntriesRep (mem : Mem) (base cap n K : Nat) : Prop where
  live         : LiveAllocation mem base (4 * cap)
  aligned      : base % 4 = 0
  aligned16    : base % 16 = 0
  capacity     : cap = blockCount n * 64 + 8
  capacity_fit : K + 8 ≤ cap
  count_le     : K ≤ n
  width        : ∀ k, k < cap → mem.readable ⟨base + 4 * k, 4⟩
  writable     : ∀ k, k < cap → mem.writable ⟨base + 4 * k, 4⟩
  prefix       : ∀ k, k < K → mem.word32 (base + 4 * k) = positions.getD k n
  sentinel     : ∀ k, K ≤ k → k < K + 8 → mem.word32 (base + 4 * k) = n
```

`positions` is `stage1Positions (docU8 doc n)`, and `K` in the structure is `K_c`, the compiled
emitter's count, because the structure describes the compiled buffer the consumer walks; the model's
count is `K_m`. `aligned16` records the `ep` region's actual alignment: `ent`, `ep` and `xp` each
start on a 16-byte boundary (`kernel/json/tape_flat.c:385-391`), while `scratch` and `window` follow
without an alignment step; `ep` is the region `EntriesRep` describes. 4 is the consumer's minimum and
`aligned` keeps it. `count_le` is `K_c ≤ n`: each appended position is a set lane in a mask
restricted to the document (`tape_flat.c:434-435`); the model's corresponding bound `K_m ≤ n` is
`stage1Positions_docU8_length_le` (`Zigolean/ParserProof/Stage1/Defs.lean:208`,
for `stage1Positions` at `Defs.lean:49`). `StagingSlotFit.ep`
(`Zigolean/ReleaseFast/Public/Staging.lean:73`) and `le_blockCount_mul_64` (`Staging.lean:210`) give
`n + 8 ≤ cap`; with `count_le` this yields `capacity_fit`, so the `sentinel` field's `k < K_c + 8` is
in bounds. Without `capacity_fit`, the sentinel assertion can name an out-of-bounds slot. The
structure deliberately carries **no** field for `[K_c+8, cap)`: that region is uninitialized by the
compiled producer and outside the consumer's read set.

`EntriesRep` is the post-state. The producer's pre-state obligation is the same `live`, `aligned`,
`aligned16`, `capacity`, `width` and `writable` fields plus the emitter's `[k, k'+8)` write bound
(`entry.h:24-34`), not `prefix` or `sentinel`.

The obligations that use it have these shapes (prose signatures, not declarations):

```lean
theorem entriesRep_of_flatProducer
  (hstage : FlatStaging doc n) (hQ8 : K = K_m) :
  EntriesRep mem base cap n K

theorem flatConsumer_read_bound
  (h : EntriesRep mem base cap n K) (hstep : CompiledStep ... = .cont ...) :
  s'.k ≤ K + 1

theorem flatConsumer_read_entry
  (h : EntriesRep mem base cap n K) (hk : k < K) :
  mem.word32 (base + 4 * k) = positions.getD k n

theorem flatConsumer_read_sentinel
  (h : EntriesRep mem base cap n K) (hk : K ≤ k) (hk' : k ≤ K + 1) :
  mem.word32 (base + 4 * k) = n

theorem entriesRep_model_prefix
  (h : EntriesRep mem base cap n K) (hQ8 : K = K_m) (hk : k < K_m) :
  mem.word32 (base + 4 * k) = (entryArray doc n).getD k n

theorem entriesRep_model_sentinel
  (h : EntriesRep mem base cap n K) (hQ8 : K = K_m) (hk : K_m ≤ k)
  (hk' : k < K_m + 8) :
  mem.word32 (base + 4 * k) = (entryArray doc n).getD k n
```

The bridge stops at `K_m+8`. The consumer read bound is `k ≤ K_c+1`, and the compiled sentinel
field's range is `[K_c, K_c+8)`. The two model bridge theorems take `hQ8 : K = K_m` and are
conditional on it; without that identity the model's `entryArray` does not line up with the compiled
buffer. `entriesRep_of_flatProducer`'s `hstage : FlatStaging doc n` hypothesis is the producer
obligation of Q8: it is assumed, not discharged.

The scored native tree carries a Lean producer model the declaration pin does not:
`JsonTapeProducer.lean` defines `epAt` (`:705`) and the grammar `step` (`:1006`) with
`step_rank` (`:1244`) and `step_k_le` (`:1270`), and `NativeEntry.lean` defines
`PaddedInputFrame` (`:169`), `ShippedReadFrame` (`:191`), `NativeRunRefines` (`:423`) and
`nativeWords_of_run` (`:469`). None of these modules is present in the vendored dcfcb07 dependency,
so none may be imported at the current pin (Q3). `NativeRunRefines.fast_path` is nevertheless the
useful shape: the relation is the pre-check or the flat fast path, and **the delegate branch is
outside it** (lines 438-440).

## 9. Two consumer conventions

Two consumers read position streams, and they do not share a contract.

| Property | Flat consumer | Staged `stage2` consumer |
| --- | --- | --- |
| Boundary | the sentinel `n` past the stream | the real entry count `nep` |
| Input entry count | none; the token count is an output | `nsp` / `nep` |
| Cursor guard | `p >= n` before any load | `while (k < nsp)` |
| Cursor setting | `c.nix = UINT64_MAX` | `c.nix = nsp` |
| Readable range | the walked stream and its sentinel | `4 * nep` bytes |
| Model | `Spec` over `entryArray` | `Stage2ABI` with `nep` and `CursorRel` |

`kernel/json/stage2.c:1072` sets `c.nix = nsp` and `stage2.c:1083` walks `while (k < nsp)`. The
repository's `ABI.lean` states the distinction in its header: `nep` is the number of positions the
producer emitted, not the allocation's `n + 8` slots; the staging allocation's sentinel tail is never
read by the entry, so the relation's word equality stops at the count
(`Zigolean/ParserProof/Compiled/ABI.lean:12-15`). The count is `realCount` (`ABI.lean:77`); the
entry array is readable for `4 * a.nep` bytes and 4-byte aligned (`ABI.lean:120-121`); and the cursor
relation allows the end cursor `k = nep` because the model reads the sentinel there
(`ABI.lean:127-129`).

**Inference.** The flat contract's sentinel tail is not the staged contract's `n+8` allocation. The
flat walk has no input entry count and therefore needs a terminator it can compare; the token count
it returns is an output. The staged walk takes the count and never needs the tail. A theorem proved for one does not transfer to the other, and this page does
not unify them. `nep : Nat` is a field of `Stage2ABI` (`ABI.lean:46`).

## 10. Fallback and limits

The adapter's record capacity is the input length, `cap = n` (`tape_abi.c:110`), and `adapterCap_eq`
records the same equation in Lean (`Zigolean/ReleaseFast/Public/Freeze.lean:272`). The flat producer
takes the flat path only when both `cap >= n` and `max_tokens >= n` hold; otherwise it calls the
committed `leanllvm_json_tape` (`kernel/json/tape_flat.c:340-342`). With `cap = n` the first
conjunct is true, so the precondition is `max_tokens >= n`.

| Fact | Value | Anchor |
| --- | --- | --- |
| Adapter capacity | `cap = n` | `tape_abi.c:110` |
| Flat-path precondition | `cap >= n && max_tokens >= n` | `tape_flat.c:340` |
| Default limits | `maxInput = 1048576`, `maxDepth = 128`, `maxTokens = 1048576` | `Freeze.lean:258` |
| Pre-staging refusal | `n > max_input` or `n > TAPE_INPUT_BOUND` | `tape_abi.c:117-121` |
| Scored trace | no fallback | `Freeze.lean:280` |

**Inference.** For every input the adapter forwards under the default limits, `n ≤ max_input =
1048576 = maxTokens`, so `max_tokens >= n` holds and the flat path is taken. A caller that passes
`maxTokens < n` reaches the committed producer and the `stage2` count convention; that input is
outside the flat `ep` contract. `NativeRunRefines` says the same thing in model terms: the relation
covers the pre-check or the flat fast path and leaves the delegate branch outside
(`NativeEntry.lean:438-440`).

The fallback is therefore **conditional, not impossible**. Its precondition is a caller-supplied
limit, and nothing on this page claims that no caller can violate it.

## 11. What this page does not prove

- No kernel-checked theorem. Every statement here is a citation, an inference, or an open question.
- No consumer-correctness proof. Section 6 records read sites and a conservative bound; it does not
  prove the walk accepts exactly the legal documents.
- No compiled-tail equality. Section 7 states why the compiled bytes from `K_c+8` are not related to
  the model's `[K_m+8, n+8)`.
- No established prefix or sentinel-start identification. Section 7's `[0, K_c)` = `[0, K_m)`
  equality and the start identity `K_c = K_m` are producer obligations, open as Q8; the value `n` in
  each producer's own eight-slot region does not depend on them.
- No fallback impossibility. Section 10 states the precondition.
- No Zig producer. Staging is C in both archives; Zig supplies the walk (section 4).
- No public-ABI change. The extern symbol, parameter types, ownership, header and error mapping are
  fixed by sections 2 and 3.
- No hash-to-semantics claim. A manifest row identifies bytes; it says nothing about behavior.
- No claim that the dcfcb07 native sources describe the scored implementation. The comparison in
  section 6 is a contrast, not a row.

> **Zig entry-core scope (I1).** `Zigolean/ParserProof/Compiled/Production.lean` proves the emitted word/stream and `EntriesRep`/consumer facts under `EntriesBase` and the single classifier row `MaskWords`; it derives Q8(b) under that row, does not prove Q8(a), and does not establish `MaskWords` for the linked `s1_block.o`. The Q8/§7/§11/§13 statements above remain the source-pinned 89250da C-tree contract; the Zig entry core has the conditional result, not a source-identity proof.

## 12. Open questions and owners

| # | Question | Owner | What establishes it |
| --- | --- | --- | --- |
| Q1 | The vendored `walk.zig` is beb66c7 (`7dd566c2…`) but the scored Zig is 89250da (`586c1711…`). Which lines may Stream A treat as linked? | Stream A | Prove the read bound on the 89250da tree only; use the vendored transcription as a guide, never as the linked bytes. |
| Q2 | The source comment says the walk reads at most two slots past the stream; the 89250da guards appear to stop at `ep[K_c]`, and gap recovery reads `c->ix[c->k]` with `nix = ~0`. What is the exact 89250da bound? | Stream A | An exhaustive read-site argument over 89250da `tape_flat_walk.c`, `zig/walk.zig` and `c_helpers.c:65-90` / `measured/p16.c:453-455`, with the conservative two-slot bound as the interface. |
| Q3 | `JsonTapeProducer.lean` and `NativeEntry.lean` exist at 89250da but not in the dcfcb07 dependency. May Stream A import them? | Stream A | No import at the current pin. Stream A either ports the needed definitions into this repository or proves against the existing `Stage1`/`Staging` vocabulary, and records which. |
| Q4 | The compiled producer initializes `[K_c, K_c+8)` and leaves `[K_c+8, ep_words)` untouched; `entryArray` fills `n+8` slots. Which `EntriesRep` shape is used? | Stream A | The read-prefix plus sentinel shape (section 7), or a proof that `[K_c+8, ep_words)` is unreachable. No whole-tail equality. |
| Q5 | `entry.h` gives a physical write bound `[k, k'+8)`, and `entry_auto` chooses an emitter per block. Is that bound uniform for the scored `FLAT_EMIT_AUTO=1` build? | Stream A | Check `entry.c`'s POS8/B8/B3 stores and `auto`'s per-block choice against `entry.h:24-38`; the contract row is `entry.h:24`, the implementation rows are `entry.c:220` and `entry.c:240`. |
| Q6 | The fallback precondition is `max_tokens >= n`; the default limits satisfy it, but a caller can pass less. Is that path in scope? | Stream B | State the ABI obligation; keep `maxTokens < n` outside the flat `ep` contract and on the committed producer/`stage2` path. |
| Q7 | There is no Zig producer on this base; staging is C. When does a Zig producer appear? | Stream B | The first milestone may delegate to the existing staging; the producer-supply obligation and the exact source revision are handed to Stream A when the pair exists. |
| Q8 | Two identities are unproved: (a) `K_c = K_m`, the compiled emitter's cursor equals the model's `stage1Positions` length, and (b) the emitted position list equals `stage1Positions (docU8 doc n)`. The repository states that the C loop's universal identification with `stage1Words` is not proved (`Defs.lean:26-29`), so section 7's prefix and sentinel-start identities rest on producer obligations. | Stream A, with Stream B supplying the producer source | Prove both (a) and (b) for the named emitter — `entry_auto` under `-DFLAT_EMIT_AUTO=1` — and record the emitter and build flags it was proved against. Until then the prefix and the sentinel start are obligations, not facts. |

## 13. Handoff to Stream A (A1)

Stream A proves one real producer/consumer access, not a whole-parser refinement.

1. **Representation.** `EntriesRep` over the real allocation: lifetime, 4-byte and 16-byte
   alignment, `u32` width, capacity `blockCount n * 64 + 8` with `K_c + 8 ≤ cap`, readable and
   writable slots, the initialized prefix, the `[K_c, K_c+8)` sentinel region, and no unread-tail
   claim (section 7).
2. **Producer.** The emitter's writes fit the allocation and realize the specified positions — the
   `[0, K_c)` = `[0, K_m)` equality of section 7, open as Q8; the physical `[k, k'+8)` bound
   (`entry.h:24-34`) and the eight sentinel writes (`tape_flat.c:505-506`) are the producer's
   obligation.
3. **Consumer.** The consumer's load succeeds and decodes the specified entry for every valid index;
   the read bound is `k ≤ K_c+1`, with the exact 89250da bound from Q2 replacing the conservative
   bound only if it is proved.
4. **Negative controls.** A wrong-stride consumer and a producer that publishes one extra slot must
   each fail to satisfy the representation, with a witness for each. A representation that accepts
   either is too weak.
5. **Model bridge.** Relate to `entryArray`, `Spec` and `StagingEntryFacts`, stopping at `K_m+8`
   and taking `hQ8 : K = K_m`; use `entryArray_length` (`Defs.lean:218`) and `entryArray_sentinel`
   (`Defs.lean:238`).
6. **Kernel check.** Check the positive theorem and inspect its axioms. `sorryAx` is not allowed. Do
   not assume an initialized output array or a successful load as a caller premise, and do not
   import the 89250da-only modules at the dcfcb07 pin (Q3).

## 14. Handoff to Stream B (B1)

Stream B gives Lean a direct whole-document entry and must not change the ABI while doing it.

1. **Preserve the surface.** `nativeTapeRun`, `leanllvm_json_tape_native`, the parameter types,
   input release, output ownership, the 16-byte header, the record order and the error mapping of
   sections 2 and 3.
2. **Keep `ep` internal.** The returned object is the packed `ByteArray`; `ep` remains the
   producer's `malloc`'d work buffer, observable only through `FLAT_DUMP_IR`.
3. **Capture provenance.** Record the link/symbol evidence for the archive: which object defines
   `leanllvm_json_tape_native`, which defines the chosen producer entry, and which objects come from
   Zig and which from C (section 4).
4. **Hand over the pair.** Give Stream A the exact producer source revision, entry symbol, build
   flags and the link evidence as soon as a producer/consumer pair exists.
5. **Sequence the milestones.** The first candidate may delegate to the existing staging; a Zig
   producer is a later milestone, and the distinction is recorded when it changes (Q7).

## 15. Verification and evidence

Two checks are reproducible from a checkout. The scored manifest's entries are relative to the
89250da native tree, so the manifest check is evaluated with that tree as the working directory; the
vendored check is evaluated from this repository's root.

```bash
# from the root of the 89250da native checkout; <repository> is this repository
sha256sum -c --strict <repository>/source-verification/SHA256SUMS
# from this repository's root
sha256sum json-surface/checks/kernel/json/zig/walk.zig
```

The first prints fourteen `OK` rows and identifies the scored native tree; the second prints
`7dd566c280a58ea7a8c3f677353ddd9a1ee5a82b494ccd7edc5b61800baa4c1b` and identifies the vendored
transcription. Neither check reads a source line's semantics; the anchor index below is what binds
each statement to bytes.

| Fact | Evidence | Anchor |
| --- | --- | --- |
| Scored native revision | pin record | `source-verification/pin.md:14` |
| Scored walk identity | manifest row | `source-verification/SHA256SUMS:1` |
| Vendored walk identity | vendored manifest row | `json-surface/checks/kernel/SHA256SUMS:1` |
| Vendored revision | spec README | `json-surface/spec/README.md:7` |
| Declaration pin | lakefile requirement | `lakefile.toml:8` |
| Linked archive | executable link args | `lakefile.toml:22` |
| Archive composition | build script | `public-build.sh:149-150` |
| Adapter ABI | adapter source | `tape_abi.c:47-58` |
| Packed layout | Lean ABI doc and adapter | `ParseNative.lean:28-40`, `tape_abi.c:143-147` |
| Producer geometry | staging source | `tape_flat.c:356-357`, `tape_flat.c:379-405` |
| Consumer convention | walk source | `tape_flat_walk.c:33-37`, `tape_flat_walk.c:1160-1161` |
| Model entry array | Lean definitions | `Defs.lean:59`, `Defs.lean:218`, `Defs.lean:238` |
| Staged convention | stage2 source and ABI model | `stage2.c:1072`, `ABI.lean:12-15` |
| Fallback precondition | producer and limits | `tape_flat.c:340`, `Freeze.lean:258`, `Freeze.lean:280` |

The checker's row list is the required set: it gates on each exact `path:line` occurring in the
page and does not parse the appendix. The appendix inventory was verified separately to equal that
row set. Inline citations that are not rows there — ranges such as `tape_abi.c:47-58`, and supporting
lines such as `Defs.lean:208` — must be checked by hand. For any anchor, `sed -n "<line>p" <path>`
at that line must contain the token the row or sentence names.

## Appendix — Source anchors

Grouped by tree. A row's anchor is the exact `path:line`; the fact is the one this page draws from
that line. Rows under "This repository (WT)" are relative to this repository; rows under "Scored
native source" are relative to the Lean-LLVM 89250da native tree.

### This repository (WT)

| Row | Anchor | Fact |
| --- | --- | --- |
| W1 | `vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:116` | extern symbol for the entry |
| W2 | `vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:117` | opaque declaration of nativeTapeRun |
| W3 | `vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:173` | packed-result decoder |
| W4 | `vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:181` | success count from the object's size |
| W5 | `lakefile.toml:8` | LeanLLVM declaration revision |
| W6 | `lakefile.toml:22` | linked archive in moreLinkArgs |
| W7 | `Zigolean/ReleaseFast/Differential/public-build.sh:128` | walk build input |
| W8 | `Zigolean/ReleaseFast/Differential/public-build.sh:145` | adapter selection flag |
| W9 | `Zigolean/ReleaseFast/Differential/public-build.sh:149` | baseline adapter member removed |
| W10 | `Zigolean/ReleaseFast/Differential/public-build.sh:150` | Zig adapter object added |
| W11 | `Zigolean/ParserProof/Stage1/Defs.lean:49` | model staging positions |
| W12 | `Zigolean/ParserProof/Stage1/Defs.lean:55` | entry array before the document view |
| W13 | `Zigolean/ParserProof/Stage1/Defs.lean:59` | document entry array |
| W14 | `Zigolean/ParserProof/Stage1/Defs.lean:238` | sentinel theorem, K_m <= k < n+8 |
| W15 | `Zigolean/ParserProof/Stage1/StageContract.lean:36` | Spec relation ep = entryArray |
| W16 | `Zigolean/ReleaseFast/Public/Staging.lean:102` | staged entry facts structure |
| W17 | `Zigolean/ReleaseFast/Public/Staging.lean:109` | ep length n+8 |
| W18 | `Zigolean/ReleaseFast/Public/Staging.lean:110` | ep equals entryArray |
| W19 | `Zigolean/ReleaseFast/Public/Staging.lean:112` | sentinel n on [K_m, n+8) |
| W20 | `Zigolean/ReleaseFast/Public/Staging.lean:210` | block count times 64 covers n |
| W21 | `Zigolean/ReleaseFast/Public/Freeze.lean:140` | pad before is 3 |
| W22 | `Zigolean/ReleaseFast/Public/Freeze.lean:142` | pad after is 128 |
| W23 | `Zigolean/ReleaseFast/Public/Freeze.lean:147` | eight sentinels |
| W24 | `Zigolean/ReleaseFast/Public/Freeze.lean:160` | compiled entry-word capacity |
| W25 | `Zigolean/ReleaseFast/Public/Freeze.lean:258` | default limits literal |
| W26 | `Zigolean/ReleaseFast/Public/Freeze.lean:272` | adapter capacity equals n |
| W27 | `Zigolean/ReleaseFast/Public/Freeze.lean:280` | scored trace has no fallback |
| W28 | `Zigolean/ReleaseFast/Public/FREEZE.md:51` | freeze record: pad before |
| W29 | `Zigolean/ReleaseFast/Public/FREEZE.md:53` | freeze record: sentinels |
| W30 | `Zigolean/ReleaseFast/Public/FREEZE.md:56` | freeze record: compiled entry words |
| W31 | `Zigolean/ParserProof/Compiled/ABI.lean:46` | stage2 ABI entry-count field |
| W32 | `Zigolean/ParserProof/Compiled/ABI.lean:77` | real entry count definition |
| W33 | `Zigolean/ParserProof/Compiled/ABI.lean:120` | entry array readable for 4*nep |
| W34 | `Zigolean/ParserProof/Compiled/ABI.lean:128` | cursor at most nep |
| W35 | `source-verification/pin.md:14` | scored native revision |
| W36 | `source-verification/SHA256SUMS:1` | scored walk hash and manifest row |
| W37 | `json-surface/checks/kernel/SHA256SUMS:1` | vendored walk hash and manifest row |
| W38 | `json-surface/spec/README.md:7` | vendored Lean-LLVM revision |
| W39 | `Zigolean/ReleaseFast/Differential/public-build.sh:136` | flat entry name for the Zig archive |
| W40 | `Zigolean/ParserProof/Stage1/Defs.lean:218` | entryArray length n+8 |

### Scored native source (SC, Lean-LLVM 89250da)

| Row | Anchor | Fact |
| --- | --- | --- |
| S1 | `kernel/json/tape_abi.c:47` | ownership paragraph |
| S2 | `kernel/json/tape_abi.c:50` | fast-path allocation 16 + 8*cap |
| S3 | `kernel/json/tape_abi.c:79` | header size 16 |
| S4 | `kernel/json/tape_abi.c:80` | record size 8 |
| S5 | `kernel/json/tape_abi.c:110` | adapter record capacity |
| S6 | `kernel/json/tape_abi.c:117` | input-bound pre-check |
| S7 | `kernel/json/tape_abi.c:129` | record buffer allocation |
| S8 | `kernel/json/tape_abi.c:140` | no-memory status check |
| S9 | `kernel/json/tape_abi.c:146` | extent set to 16 + 8*count |
| S10 | `kernel/json/tape_abi.c:160` | default selection is the C producer |
| S11 | `kernel/json/tape_abi.c:164` | scored selection is 1 |
| S12 | `kernel/json/tape_native.h:57` | status ok |
| S13 | `kernel/json/tape_native.h:62` | status no-memory 5 |
| S14 | `kernel/json/tape_native.h:83` | outcome structure |
| S15 | `kernel/json/tape_native.h:84` | status is its first field |
| S16 | `kernel/json/tape_native.h:95` | input bound literal |
| S17 | `kernel/json/tape_flat.c:56` | escape-list decoder slack 64 |
| S18 | `kernel/json/tape_flat.c:58` | pad before literal |
| S19 | `kernel/json/tape_flat.c:59` | pad after literal |
| S20 | `kernel/json/tape_flat.c:61` | two-slot read comment |
| S21 | `kernel/json/tape_flat.c:64` | eight sentinel slots |
| S22 | `kernel/json/tape_flat.c:340` | flat-path condition |
| S23 | `kernel/json/tape_flat.c:344` | input bound check in staging |
| S24 | `kernel/json/tape_flat.c:356` | block count |
| S25 | `kernel/json/tape_flat.c:357` | entry-word capacity |
| S26 | `kernel/json/tape_flat.c:379` | the single allocation |
| S27 | `kernel/json/tape_flat.c:389` | ep region base |
| S28 | `kernel/json/tape_flat.c:403` | before-padding zeroed |
| S29 | `kernel/json/tape_flat.c:404` | after-padding zeroed |
| S30 | `kernel/json/tape_flat.c:446` | batch emitter call |
| S31 | `kernel/json/tape_flat.c:459` | per-block emitter call |
| S32 | `kernel/json/tape_flat.c:505` | sentinel loop |
| S33 | `kernel/json/tape_flat.c:506` | sentinel value n |
| S34 | `kernel/json/tape_flat.c:521` | capture hook |
| S35 | `kernel/json/entry.h:24` | no write outside [k, k'+8) |
| S36 | `kernel/json/entry.h:26` | POS8 last written lane k'+7 |
| S37 | `kernel/json/entry.h:33` | slack instruction |
| S38 | `kernel/json/entry.h:36` | 32-bit base truncation |
| S39 | `kernel/json/entry.c:220` | POS8 entry point |
| S40 | `kernel/json/entry.c:240` | auto entry point |
| S41 | `kernel/json/tape_flat_walk.c:33` | sentinel is a position, not a byte |
| S42 | `kernel/json/tape_flat_walk.c:1160` | at least two sentinels |
| S43 | `kernel/json/tape_flat_walk.c:1215` | nix unbounded in the flat walk |
| S44 | `kernel/json/tape_flat_walk.c:1219` | value consumes ep[k++] |
| S45 | `kernel/json/tape_flat_walk.c:1220` | value guards p >= n |
| S46 | `kernel/json/tape_flat_walk.c:1334` | root trailing-data check |
| S47 | `kernel/json/tape_flat_walk.c:1363` | scalar lookahead read |
| S48 | `kernel/json/zig/walk.zig:414` | Zig value load |
| S49 | `kernel/json/zig/walk.zig:449` | Zig value guard |
| S50 | `kernel/json/zig/walk.zig:598` | Zig arr_first peek |
| S51 | `kernel/json/zig/walk.zig:600` | Zig arr_first guard |
| S52 | `kernel/json/zig/walk.zig:821` | Zig root trailing check |
| S53 | `kernel/json/zig/c_helpers.c:65` | gap-recovery helper |
| S54 | `kernel/json/zig/c_helpers.c:80` | helper copies nix |
| S55 | `kernel/json/zig/c_helpers.c:87` | helper calls gap recovery |
| S56 | `kernel/json/measured/p16.c:453` | gap recovery definition |
| S57 | `kernel/json/measured/p16.c:455` | gap recovery index guard |
| S58 | `LeanLLVM/JSON/Refinement/JsonTapeProducer.lean:705` | model epAt |
| S59 | `LeanLLVM/JSON/Refinement/JsonTapeProducer.lean:1006` | model grammar step |
| S60 | `LeanLLVM/JSON/Refinement/JsonTapeProducer.lean:1244` | step rank decreases |
| S61 | `LeanLLVM/JSON/Refinement/JsonTapeProducer.lean:1270` | step keeps the cursor in the stream |
| S62 | `LeanLLVM/JSON/Refinement/NativeEntry.lean:169` | padded-input frame |
| S63 | `LeanLLVM/JSON/Refinement/NativeEntry.lean:191` | shipped read frame |
| S64 | `LeanLLVM/JSON/Refinement/NativeEntry.lean:423` | native-call relation |
| S65 | `LeanLLVM/JSON/Refinement/NativeEntry.lean:469` | packed words from the header |
| S66 | `kernel/json/stage2.c:1072` | stage2 cursor count |
| S67 | `kernel/json/stage2.c:1083` | stage2 count loop |
