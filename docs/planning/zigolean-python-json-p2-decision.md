# Python JSON spike · P2 streaming decision

**Decision: ship candidate A (fold the tape).** Candidate B streams object construction at the walk's emission sites; the measured comparison does not justify it.

## Evidence

- P1 wheel: `9c1f83f6…` (33,535 B), manylinux_2_17_x86_64, 41 tests, 510-document conformance, audit PASS.
- P2 candidate A wheel: `2513fcc7…` (34,201 B), reproducible.
- P2 candidate B wheel: `7f748eb2…` (32,248 B), reproducible.
- P2 branch: local `spike/py-p2-ab` at `88d88fe`; not merged into `main`.
- Evidence: `/home/gavin/.omp/journals/zigolean/P2.streaming-20261208.evidence/` (`p2-report.txt`, JSONL runs, test logs, wheels).
- P2 journal: `/home/gavin/.omp/journals/zigolean/P2.streaming-20261208.md`.

## Measurement

- Shared subset: A 175.1 MB/s, B 169.4, stdlib 164.8, orjson 384.7.
- Large-document fused aggregate: A 138.1 MB/s, B 135.4 (B/A 0.980; 1.41% noise).
- Accepted-document peak RSS: A 15,528 KiB, B 16,372 KiB (+844 KiB).
- B is 16.4/17.6/22.9% slower on the three deep documents and 6.7/7.7/2.7% slower on flat-ints/repeated-keys/string-heavy.
- Shared staging block is larger than the tape (5,963,433 B vs 4,711,128 B on flat-ints); eliminating the tape is not a memory win.
- Late-refusal paths: B 6.81–8.92× the A latency (median 7.40×).

## Behavior

- Both wheels: 510/510 conformance; A 47 tests, B 44 executed + 3 A-only tape-hook skips.
- Both audit PASS; B preserves late-refusal unwind/no partial root.
- B's derived walk copy must be resynchronized if the tracked walk changes (source hash in its header).

## Consequences

1. Ship A; do not merge B into the public wheel path.
2. Keep B on the local experiment branch for reproducibility.
3. The P2 A wheel is not byte-identical to P1's wheel because of shared A/B build changes; record the hash when citing P2 A timings.
4. P3 proof targets the selected A path and the frozen P0 ownership types.
