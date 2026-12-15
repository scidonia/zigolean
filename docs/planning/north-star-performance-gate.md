# North-star performance gate (R11)

Status: **partial — no proof-side regression; strict parity NOT met on every row.**
Gate base `123d0be`. Remote wheel SHA-256:
`95e7345eab3abcac11e0a84e28d1ce2a9557e07adaf809207d16f6805ded3944` (identical to the
previously recorded NP1 wheel; no runtime source changed between `203c688` and `123d0be`).

Environment: Python 3.12.16, orjson 3.13.0, Zig 0.17.1, Lean 4.35.0, AMD EPYC 9B45,
`taskset -c 4`; paired medians, 11 repetitions, same-process result equality checked.

## Loads (candidate/orjson time ratio; >1.0 is slower)

- Synthetic: geomean **1.007462**, aggregate 0.951621 (6/12 rows above 1.0; e.g. floats 1.170, nested 1.273, small-ints 1.082, large-ints 1.038, plain strings 1.041, empty objects 1.028).
- P4 synthetic: geomean **1.052950**, aggregate 0.996756 (5/7 above 1.0; repeated keys 1.326, nested objects 1.268, escaped strings 1.106, string-heavy 1.038, flat ints 1.028).
- Repo corpus: geomean **1.107875**, aggregate **1.012913** (12/26 above 1.0; escapes **3.17**, escape-in-key **2.98**, surrogate **2.78**, unicode-BMP **2.76**, control **2.81**, simple **2.75**, empty array 1.125, empty object 1.116, depth-128 1.041, depth-129 1.049, depth-520? 0.997, deep-limit 1.049, nested 1.017).
- Input types: all 12 rows above 1.0 (bytes 1.055/1.155/1.063; bytearray 1.066/1.149/1.059; memoryview 1.093/1.163/1.057; str 1.100/1.168/1.062; geomeans 1.090-1.109).
- Real documents: all below 1.0 — GH 0.853, NYC 0.831, USGS 0.851; aggregate 0.8463.

## Dumps (candidate/orjson time ratio; >1.0 is slower)

- Plain: small 0.844, nested 0.995, wide 0.878, large-array **1.031**, unicode 0.735, records 0.917.
- Canonical adapters/default: datetime 0.394, date 0.589, uuid 0.379, enum 0.225, dataclass 0.921, default **1.0005**.
- Options: nested/indent **1.287**, wide/sort **1.144**, large-array/strict **1.047**, wide/indent+sort **1.164**; all other option rows below 1.0.
- Supplementary adapters: intenum **4.368**, strenum **2.804**, dataclass-slots **1.267**, default-object **1.031**, default-nested **1.270**, default-indent **1.098**; time 0.533, datetime-naive 0.872, datetime-offset 0.354, date 0.575, uuid 0.379, enum-str 0.229, dataclass 0.914.

## Conclusion

Performance parity is not yet achieved across the full corpus. Proof-side changes did not
cause regressions (the built wheel matches NP1 exactly), but the parity criterion remains open.
The next performance work must target the failed rows, starting with loads escape decoding and
input-type paths, and dumps enum/default/option adapter paths.

## C6b loads update (post-closure, `4dce5f7`)

The final loads optimization (`11735ed`) was built into wheel
`5ed9be3994de7c580fa0f3396779f6f11179c65b28457e13423279d8f33c48e4` and verified with the
full remote gate suite, z1/z7, audit, and paired medians. Summary: 53 of 60 timed+input-type
rows are at or below parity; 7 rows remain above parity with max 1.031733:

- `p4/nested-arrays-1024` 1.004160
- `p4/nested-objects` 1.005091
- `corpus/depth-128-accept.json` 1.015527
- `corpus/depth-520-accept.json` 1.029594
- `corpus/depth-521-refuse.json` 1.024505
- `corpus/empty-array.json` 1.031733
- `corpus/empty-object.json` 1.027070

Synthetic 0/12, p4 2/7, real 0/3, input types 0/12 above parity; repo corpus 5/26. The
residual is per-call/per-container overhead (0.4-3.2%) and run-to-run variance; no correctness
or behavior tradeoff was made. Dumps adapter/option rows recorded above remain open.

## C6c dumps update (post-C6b, `ed553a5`)

The hand-written encoder and adapter paths were optimized without changing public behavior,
option semantics, object snapshots, reference ownership, or the load path. Enum scalar reuse
revalidates `_value_` whenever Python code may have run, slot descriptors require exact
`PyMemberDescr_Type` identity and a compatible `d_type`, `writeSpaces(0)` is a no-op, and
cached dataclass schemas revalidate field/MRO versions on every fast-path reuse. Remote wheel
`zigolean_json-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` sha256
`549208a0fc9b6d3467e94cf9927d6fe0ed05c8747c3fe4f4cc7ec1a524df031f`;
extension sha256 `a88fcadfa1b20e46920e616225d51c491d72c3ee37097f626729b2089343f069`.
Source digests: `python/src/zigolean_dumps.zig` sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c` (blob
`056d95c70ac2671c79b8dad8a88b1248506c49c6`, 1418 lines), `python/src/zigolean_json_ext.zig` sha256
`a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11` (blob
`ac08be58ad0e53d1fc9cec5ac9730c419783f9f0`, 4833 lines).

Remote evidence (environment Python 3.12.16, orjson 3.13.0, Zig 0.17.1, Lean 4.35.0,
`taskset -c 4`, paired medians, 11 repetitions): `lake build` completed 539 jobs, anchors
passed all 46 slices, every Python/contract/conformance/UTF-8/limits/sink/dom/dumps/leak gate
passed (including 27 `test_dumps` cases), `audit.sh` passed, and `z1-devshell.sh` and
`z7-compare.sh` passed. Remote-worker logs: `/tmp/ns-c6c-lake-final12.log` sha256
`19a0bd1b452ba5519b8f2046f35362885ce0bd99032226593c836cfdb62cda5e`,
`/tmp/c6c-gates-final7.log` sha256 `8f9e6e7279869ecf9b6e032082469bd2208b97048a376dbf4729b22cc2fec15c`,
`/tmp/c6c-z1-final6.log` sha256 `620ff3a3652b29f02f757cff9688d98a3988303eb0d9275f5682f4dfb6deef6b`,
`/tmp/c6c-z7-final6.log` sha256 `6990e552a9445d6b7b7e5c11d4be48d724b6aa49879e98fc422c7ee4b382ec01`,
`/tmp/c6c-dumps-final5.log` sha256 `1c8e8ed3bf450d95d278ee10fa8e2956637e4eaaefef9c93fa3803c674bd3b22`,
`/tmp/c6c-dumps-supp-final5.log` sha256 `bb734123ba8847fb9dc314e787c3d61ed399e10e4772b1a8abd09eb1f3593acf`,
`/tmp/c6c-loads-final5.log` sha256 `6a5fbd39050d082a76c6756c94c311ab72d77ba62d0d7a701f7d1edc7c3799ff`.

Closed rows in the final paired logs include dataclass-slots 0.082, enum-str 0.229,
datetime-offset 0.343, date 0.617, dataclass 0.914, wide/indent 0.813, wide/indent+sort 0.854,
records/indent 0.861, records/indent+sort 0.858, records/indent+sort+newline 0.860,
large-array 0.986, large-array/strict 0.988, and records/newline 0.928.

Residual rows above `1.0` in the final paired logs (candidate/orjson time ratio):
- Main `dumps_bench.py` (`/tmp/c6c-dumps-final5.log`, sha256 `1c8e8ed3bf450d95d278ee10fa8e2956637e4eaaefef9c93fa3803c674bd3b22`):
  `nested` 1.033 (`534.9/518.0` ns), `nested/indent` 1.134 (`893.5/788.0` ns), `default` 1.161 (`144074.2/124090.5` ns), `small/sort` 1.034 (`135.4/131.0` ns), `wide/sort` 1.037 (`36127.5/34848.9` ns), `records/sort` 1.041 (`44351.7/42604.4` ns). The default row is the cost of the mandated container snapshot on every Python-capable dict/array (orjson does not snapshot and crashes on mutation); the sort residuals are tiny-dict sort setup; nested/indent retains small-container indentation writer overhead.
- Supplementary `c6c_dumps_supp.py` (`/tmp/c6c-dumps-supp-final5.log`, sha256 `bb734123ba8847fb9dc314e787c3d61ed399e10e4772b1a8abd09eb1f3593acf`):
  `intenum` 2.342, `strenum` 1.714, `default-nested` 1.368 (`183008.9/133755.4` ns), `default-indent` 1.176 (`153473.6/130529.8` ns), `default-object` 1.157 (`144190.7/124630.3` ns). The enum rows pay per-reuse `_value_` revalidation when Python code may have run; the default rows pay mandated snapshots and callback/dict work. `adapter-keys-nonstr` is 0.763; `dataclass-indent` 0.899.
- Paired loads (`/tmp/c6c-loads-final5.log`, sha256 `6a5fbd39050d082a76c6756c94c311ab72d77ba62d0d7a701f7d1edc7c3799ff`): decode paths are unchanged; 3 of 61 timed/input-type rows remain above parity: `corpus/empty-array.json` 1.091, `corpus/empty-object.json` 1.070, and real `nyc-probe.json` 1.050, from per-call/per-container overhead plus run variance.
