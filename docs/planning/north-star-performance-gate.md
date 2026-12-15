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
