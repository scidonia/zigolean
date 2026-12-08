# Python JSON Zig wheel spike · outcome

**Result:** a usable CPython 3.12 x86-64 manylinux wheel, candidate A (fold the tape) selected, one builder ownership proof, and a second-client test that rejects a broader shared-law story.

## Artifact

- Wheel: `zigolean_json-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl`
- sha256 `9c1f83f6854e0a010af3fc944a9eb0e5690e34d08a6d33c437d929b544a03837`
- 33,535 bytes; reproducible on the pinned toolchain.
- `NEEDED` only `libc.so.6`; max glibc `GLIBC_2.17`; no Lean runtime or legacy C parser dependency.
- Installs into a fresh `venv --without-pip` and imports without Lean/Zig/compiler on `PATH`.
- 41 wheel tests and 510-document conformance; policy refusals and late-failure cleanup tested.

## Decisions

- **P2: ship A (fold the tape).** B streams construction at emission sites but is slightly slower, uses more accepted-path RSS, and is 6.8–8.9× slower on late refusals. B is preserved on local branch `spike/py-p2-ab` (`88d88fe`), not merged.
- **P3: builder proof.** The selected A builder’s array append, nested construction, dict set, allocation, unwind, failure and commit paths are proved under explicit CPython 3.12 call contracts and 13 pinned Zig source anchors. Focused 147 / whole 364, zero `sorryAx`.
- **P3b: second client.** A non-JSON typed-pair → dict client reuses the frozen ownership targets, but the ordinary control is smaller (144 lines/925 tokens vs client 172/1097). **No new general law is justified**; CPython retain/release and exception-preserving unwind rules stay in the runtime adapter.

## Trust boundary

- The Lean proof assumes CPython 3.12 API contracts and the by-inspection relation to the pinned Zig body (textual anchors, not a semantics).
- It does not prove CPython, compiler fidelity, or the absence of a missed/double release in the body.
- Distribution limits: no manylinux-container/clean-CI rebuild (docker/podman absent); no baseline/pre-AVX host run; debug/musl coverage is guard simulation only; performance is one AMD EPYC 9B45 host.

## Evidence

- P2 decision: `docs/planning/zigolean-python-json-p2-decision.md`
- P4 distribution: `docs/planning/zigolean-python-json-p4-distribution.md`
- P0 contracts: `docs/planning/zigolean-python-json-p0.md`
- Lean: `Zigolean/Python/{Value,Ownership,Target,BuilderPath,ProofChecks,SecondClient,SecondClientChecks}.lean`
- Package: `python/`
- P2 evidence: `/home/gavin/.omp/journals/zigolean/P2.streaming-20261208.evidence/`
- P4 evidence: `/home/gavin/.omp/journals/zigolean/P4.distribution-20261209.evidence/`
