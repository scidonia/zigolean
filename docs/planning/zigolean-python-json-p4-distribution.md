# Python JSON spike · P4 distribution candidate

**Result: the selected A decoder ships as a version-specific CPython 3.12
manylinux_2_17_x86_64 wheel.** Two independent builds of revision
`6516ebedcddbbdb33b7a47ff4f26b0bf60f4c7c8` produced the same bytes, the
installed wheel runs with no compiler, Zig or Lean in its runtime environment,
and its 41 installed-behavior tests, 510-document conformance run, symbol audit
and CPU-baseline census pass.
This record describes only what that artifact and its measured environment show;
it does not claim a clean-CI runner, a manylinux container rebuild, or execution
on baseline hardware.

## 1. Artifact identity

| Field | Observed value |
|---|---|
| Package / version | `zigolean-json` 0.1.0 |
| Wheel filename | `zigolean_json-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` |
| Wheel sha256 | `9c1f83f6854e0a010af3fc944a9eb0e5690e34d08a6d33c437d929b544a03837` |
| Wheel size | 33,535 bytes |
| Wheel tag | `cp312-cp312-manylinux_2_17_x86_64`; `Root-Is-Purelib: false` |
| Build revision | `6516ebedcddbbdb33b7a47ff4f26b0bf60f4c7c8` |
| Build worker | `python-json-zig-wheel-spike-01a23129`, NixOS, x86-64, 16 vCPU |
| Interpreter | CPython 3.12.16, `SOABI cpython-312-x86_64-linux-gnu`, `abiflags ''` |
| Zig | 0.17.1 (`nix develop -c zig version`) |
| Build flags | `-O ReleaseFast -fPIC -target x86_64-linux-gnu.2.17 -mcpu baseline`, linked `-lc` only, stripped |
| Extension member | `zigolean_json/_zigolean_json.cpython-312-x86_64-linux-gnu.so`, sha256 `7b17eacee337c9a9b0096c91c4364ec53f53b77511a6ee849b91ba38b243898f`, 72,376 bytes |
| Reproducibility | build 2 sha256 equal to build 1; `REPRODUCIBILITY: identical` |

The backend's nine `SOURCES` inputs at this revision hash to:

| Input | sha256 |
|---|---|
| `python/src/zigolean_json_ext.zig` | `fe865c06e8a243cc570858cfd3e66daf0354e4cef6440ed3849934169b228eb6` |
| `Zigolean/ReleaseFast/Export/tape_flat.zig` | `193450e5a9d8148f8ad6efeae52e20e2353d4e1fc9332061d133c7f568a3a2c1` |
| `Zigolean/ReleaseFast/Export/tape_fallback.zig` | `927ce7e2f2b86e2d3a6afd0f9000b39ef7eb8b7f442605586b59b6f0d0cae32b` |
| `Zigolean/ReleaseFast/Export/tape_s1.zig` | `f36a7481f427e670914da219d3eaee6ceaf3f0016b95573381d2d230af03c15c` |
| `Zigolean/ReleaseFast/Export/tape_entry.zig` | `9f0d0cd867d4ed9c116b02624aa239b40093444e689bb598b6c926437c605600` |
| `Zigolean/ReleaseFast/Export/tape_escape.zig` | `a73b7d730ff740b042d40e1051e59083c85ba501ca335c07fbe1c3892096028c` |
| `Zigolean/ReleaseFast/Export/tape_utf8.zig` | `0f9b38abac2cb6f2f92a89c0eeb232ae97c056a2f75153ef8fcae3da60ef1f6e` |
| `Zigolean/ReleaseFast/Export/tape_helpers.zig` | `f71343f0cd7d8ba76cb1f643f0e8106327cc1b536f356df35477761b37c6e8c1` |
| `json-surface/checks/kernel/json/zig/walk_matched.zig` | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |

The backend and project file at the same revision hash to:

| Input | sha256 |
|---|---|
| `python/zigolean_build_backend.py` | `12020b26ca681e9b401fe64c454682a936e83b8b012750a4671ecb4719feba92` |
| `python/pyproject.toml` | `dafb5bfd90c6783f0f3fa2cd27921c524c6541e48b39c8b592565ebe3e47bf3d` |

The selected A source and build flags on this revision are the P1 fold-the-tape
ones, so the rebuild reproduces the P1 wheel recorded in
`docs/planning/zigolean-python-json-p2-decision.md`. The P2 A wheel was a
different build on an unmerged branch and is not this artifact.

## 2. Supported matrix

| Python | ABI | Platform | CPU | Status |
|---|---|---|---|---|
| CPython 3.12 release, GIL | cp312 | Linux x86-64, glibc ≥ 2.17 | x86-64 baseline | **supported**; built, installed, tested here |
| CPython 3.12 debug | cp312d | Linux x86-64 | any | not built; build guard rejects a `cpython-312d` SOABI |
| CPython 3.12 musl | cp312 (gnu tag) | Alpine/musl | any | not built; the artifact links glibc, and the guard rejects a musl SOABI |
| CPython 3.11 / 3.13 / 3.13t | cp311 / cp313 / cp313t | Linux x86-64 | any | not built; no abi3 |
| CPython 3.12 aarch64 | cp312 | manylinux aarch64 | ARM | not built |
| Windows / macOS | — | — | — | not built |

The supported row is the only combination exercised end to end: import,
`loads`, refusal behavior, conformance and benchmarks ran from the installed
wheel under release CPython 3.12 on glibc. The debug, musl, 3.13 and aarch64
rows are excluded by `zigolean_build_backend._check_platform`, whose rejection
paths were exercised as input simulations, not by running those interpreters.

## 3. ABI

The wheel is version-specific: it is tagged `cp312-cp312` and its extension is
named `_zigolean_json.cpython-312-x86_64-linux-gnu.so`. The CPython Limited
API (`abi3`) was not attempted, so no abi3 claim is made. `Requires-Python` is
`>=3.12,<3.13`.

## 4. Dynamic surface and CPU baseline

- `NEEDED` is exactly `libc.so.6`; `SONAME` is `lib0.so`; there is no
  `RPATH`/`RUNPATH`.
- The highest versioned glibc symbol is `GLIBC_2.17` (`malloc`/`free` at
  `GLIBC_2.2.5`, `clock_gettime` at `GLIBC_2.17`). `auditwheel show` reports
  the wheel consistent with `manylinux_2_17_x86_64`; no wheelfix or repair was
  applied.
- The 27 undefined symbols are the 24 CPython API symbols the extension calls
  plus `malloc`, `free` and `clock_gettime`. There is no `libpython`, Lean
  runtime or legacy-parser dependency. `PyInit__zigolean_json` and
  `leanllvm_json_tape_flat_zig` are defined, together with 15 other
  `leanllvm_*`/`llzig_*` parser symbols.
- The wheel passes `python/checks/audit.sh`: name, tag, purelib flag, members,
  `NEEDED`, glibc ceiling, module initializer and undefined-symbol allowlist.
- The build uses `-mcpu baseline`. A disassembly census over the exact `.so`
  found 0 `ymm`/`zmm`/`pclmulqdq`/`vpclmulqdq` lines; a second scan for
  VEX-prefixed mnemonics (including `vzeroupper` and 128-bit VEX forms) also
  found 0 over the same extension, alongside 596 legacy `xmm` lines. The worker
  CPU is an AMD EPYC 9B45 with `avx2`, `avx512f` and `pclmulqdq`, so "runs on
  the x86-64 baseline" rests on codegen, these scans and the glibc 2.17 floor,
  not on a run on pre-AVX hardware.

## 5. Clean-environment behavior

The wheel was installed into a fresh `venv --without-pip` with
`pip --no-index`, then exercised under `env -i HOME=… PATH=/usr/bin:/bin`.
In that environment `shutil.which` returned `None` for `zig`, `cc`, `gcc`,
`g++`, `clang`, `lean` and `lake`; the imported package resolved to the venv's
`site-packages`; and the installed extension hash equalled the extension in the
wheel.

- Installed tests: 41 executed, all pass.
- Conformance: 510 documents agree with the reference results.
- Corpus: 87 documents, 5,580,556 bytes; all nine synthetic valid documents
  match `json.loads` on type, value and dict order; every synthetic invalid
  document is refused with the documented exception class; the single
  construction-failure document raises `ValueError` for the integer-digit
  limit.
- Report: `P4 checks: PASS`, nine checks covering corpus classification and
  row coverage, the three hash/identity assertions, counter absence and
  capability; exit status 0.
- Counters: unavailable. The extension exports the tape hooks
  (`_parse_tape`, `_loads_tape`, `_time_parse`) but not
  `_reset_counters`/`_counters`; no counter value is inferred or reported.

Measured on this worker (host-specific; not a portable performance claim):

| Measurement | Selected A | CPython `json` |
|---|---|---|
| Shared accepted subset (6 documents, 2,537,456 bytes) | 138.2 MB/s | 137.3 MB/s |
| Fused `flat-ints` (588,891 B) | 148.6 MB/s | 143.6 MB/s |
| Fused `escaped-strings` (444,001 B) | 303.5 MB/s | 280.6 MB/s |
| Fused `long-numbers` (631,001 B) | 84.3 MB/s | 92.8 MB/s |
| Late refusal (`late-trailing`, 330,009 B) | ~0.13 ms | ~0.80 ms |
| Peak RSS, `flat-ints`, fresh worker | 21,388 KiB | 20,424 KiB |

## 6. Limitations

- **Build environment, not a container or clean CI.** The wheel was built on a
  NixOS worker with Zig's bundled glibc 2.17 stubs, and its tag was checked by
  `auditwheel`. It was **not** built in a manylinux container and **not** built
  on a clean CI runner; neither docker nor podman is present on the worker, so
  no container rebuild was attempted.
- **The clean environment is a process environment, not a clean machine.** It
  is a fresh venv on the same worker with the listed toolchains absent from
  `PATH`; the host still has the Nix store and the worker's glibc.
- **No baseline-hardware execution.** The only host is an AVX-512 machine, so
  the wheel was not executed on a pre-AVX or otherwise baseline CPU.
- **Guard simulations only.** The debug, musl, 3.13 and aarch64 rejection cases
  replace `SOABI`/`_ARCH`/`sys.abiflags` inputs; no debug or musl interpreter
  was installed or run.
- **Version-specific ABI.** No abi3 build or claim; Python 3.11, 3.13, 3.13t,
  Windows, macOS and aarch64 are not built or supported by this artifact.
- **No streaming API.** `loads` accepts one complete immutable `bytes` object;
  incremental socket/file input is not implemented or claimed.
- **Counters unavailable and not inferred.** The extension does not export the
  builder counters, so this record contains no allocation or constructor-count
  numbers.
- Performance rows describe the AMD EPYC 9B45 worker and are not a claim about
  other hosts.

## 7. Reproduction

Run from the repository root on a Linux x86-64 host with Nix and a CPython 3.12
environment that provides `pip` and `auditwheel`. `nix develop` supplies Zig;
the build interpreter is `$PY`.

```bash
# $PY is a CPython 3.12 prefix with pip and auditwheel.
PY=${PY:?set PY to a CPython 3.12 prefix}
VENV=$PWD/dist/venv
HOME_DIR=$PWD/dist/home
mkdir -p "$HOME_DIR"

# Two builds from the same tree must be byte-identical.
nix develop -c "$PY/bin/python3.12" -m pip wheel ./python --no-build-isolation --no-deps -w dist/wheel-1
nix develop -c "$PY/bin/python3.12" -m pip wheel ./python --no-build-isolation --no-deps -w dist/wheel-2
sha256sum dist/wheel-1/*.whl dist/wheel-2/*.whl

# Identity, symbols, dependencies, glibc ceiling and manylinux tag.
ZIGOLEAN_PYTHON="$PY/bin/python3.12" nix develop -c bash python/checks/audit.sh dist/wheel-1/*.whl
"$PY/bin/auditwheel" show dist/wheel-1/*.whl

# CPU-baseline census over the exact extension.
"$PY/bin/python3.12" -m zipfile -e dist/wheel-1/*.whl dist/unpacked
nix develop -c bash -c 'objdump -d "$1" | grep -Ec "\b(ymm|zmm)[0-9]|pclmulqdq|vpclmulqdq" || true' \
  _ dist/unpacked/zigolean_json/_zigolean_json.cpython-312-x86_64-linux-gnu.so

# Clean install without toolchains, then installed behavior.
"$PY/bin/python3.12" -m venv --without-pip "$VENV"
"$PY/bin/python3.12" -m pip --python "$VENV/bin/python" install --no-index dist/wheel-1/*.whl
( cd python && env -i HOME="$HOME_DIR" PATH=/usr/bin:/bin "$VENV/bin/python" checks/test_wheel.py )
( cd python && env -i HOME="$HOME_DIR" PATH=/usr/bin:/bin "$VENV/bin/python" checks/conformance.py )

# Record the identity the report's hash checks compare.
VENV_SO=$(find "$VENV" -name '_zigolean_json*.so' -print -quit)
"$PY/bin/python3.12" - dist/wheel-1/*.whl dist/wheel-2/*.whl \
  dist/unpacked/zigolean_json/_zigolean_json.cpython-312-x86_64-linux-gnu.so "$VENV_SO" \
  > dist/p4-meta.json <<'PY'
"""Record the identity the report's hash checks compare."""
import hashlib, json, os, platform, subprocess, sys, sysconfig
wheel1, wheel2, built_so, installed_so = sys.argv[1:5]

def sha(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()

with open("/proc/cpuinfo", encoding="ascii") as cpuinfo:
    cpu = next(
        (line.split(":", 1)[1].strip() for line in cpuinfo if line.startswith("model name")),
        "unknown",
    )
zig = subprocess.check_output(["nix", "develop", "-c", "zig", "version"], text=True).strip()
commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

print(json.dumps({
    "interpreter": subprocess.check_output([sys.executable, "-VV"], text=True).strip(),
    "cpu": cpu,
    "machine": f"{platform.machine()} {platform.system().lower()}-{platform.machine()} "
               f"{sysconfig.get_config_var('SOABI')}",
    "flags": "-O ReleaseFast -fPIC -target x86_64-linux-gnu.2.17 -mcpu baseline",
    "zig": zig,
    "commit": commit,
    "repetitions": 7,
    "wheels": {"A": sha(wheel1), "A-rebuild": sha(wheel2)},
    "wheel_bytes": os.path.getsize(wheel1),
    "soabi": sysconfig.get_config_var("SOABI"),
    "abiflags": sys.abiflags,
    "manylinux_tag": "cp312-cp312-manylinux_2_17_x86_64",
    "extension_sha256": sha(built_so),
    "installed_extension_sha256": sha(installed_so),
}, indent=1))
PY

# Corpus, benchmark rows and the report.
"$PY/bin/python3.12" python/checks/p4_corpus.py --out dist/corpus
( cd python && env -i HOME="$HOME_DIR" PATH=/usr/bin:/bin "$VENV/bin/python" checks/p4_bench.py \
    --candidate zig --corpus "$OLDPWD/dist/corpus" --out "$OLDPWD/dist/p4-zig.jsonl" )
( cd python && env -i HOME="$HOME_DIR" PATH=/usr/bin:/bin "$VENV/bin/python" checks/p4_bench.py \
    --candidate stdlib --corpus "$OLDPWD/dist/corpus" --out "$OLDPWD/dist/p4-stdlib.jsonl" )
( cd python && env -i HOME="$HOME_DIR" PATH=/usr/bin:/bin "$VENV/bin/python" checks/p4_report.py \
    --corpus "$OLDPWD/dist/corpus" --rows "$OLDPWD/dist/p4-zig.jsonl" "$OLDPWD/dist/p4-stdlib.jsonl" \
    --meta "$OLDPWD/dist/p4-meta.json" )
```

The report asserts build-hash equality and installed-extension identity from
`--meta`; the wheel file hash itself is recorded by the build step and
`audit.sh`. Without `--meta`, those three identity checks are skipped and the
report runs its other six corpus and capability checks.
The platform-guard simulation calls `_check_platform` directly and replaces
`SOABI`, `_ARCH` and `sys.abiflags` inputs; it does not run a debug or musl
interpreter.

The wheel is a glibc artifact tagged `manylinux_2_17_x86_64`; the reproduction
above validates it with `auditwheel` but does not build it inside a manylinux
container.
