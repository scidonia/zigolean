#!/usr/bin/env bash
# Capture the T4 matched-lane comparison of the pinned Zig walk against the C
# walk on one host.
#
#   PIN_ARCHIVE_SHA256=<64-hex> LEAN_LLVM_SRC=/path/to/llvm-json-t4 \
#     bash perf/run.sh --preflight
#   PIN_ARCHIVE_SHA256=<64-hex> LEAN_LLVM_SRC=/path/to/llvm-json-t4 \
#     bash perf/run.sh --both --out perf/out/t4-2026-12-04
#
# The pinned tree is an external `git archive` extraction of Lean-LLVM at
# source-verification/pin.env's commit.  The run verifies the fourteen
# SHA256SUMS rows from it, builds the matched lane per arm, composes
# zig_entry.o, runs the harness's own capture with both arms in one process,
# filters the rows and derives the summary.  `perf/expected/` is never
# written: the checked-in record is copied from a reviewed run.
#
# Exit: 0 success; 2 preflight/setup refusal; 3 build or unexpected
# differential failure; 4 capture, equality or corpus failure; 5 analysis or
# metadata assembly failure.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
pin=$repo/source-verification/pin.env
sums=$repo/source-verification/SHA256SUMS
exp=$here/expected

if [ ! -f "$pin" ]; then
    printf 'setup: absent %s\n' "source-verification/pin.env" >&2
    exit 2
fi
# shellcheck source=../source-verification/pin.env
. "$pin"
src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
zig=${ZIG:-$ZIG_DEFAULT}
src=${src%/}

rounds=5
reps=21
cpu=0
warmups=1
staging_flags='-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1'
c_flags='-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json'

usage() {
    printf 'usage: run.sh [--preflight] [--fast|--safe|--both] [--out DIR]\n' >&2
    exit 2
}

preflight_only=0
out=
declare -A want_arm=()
mode_arg=
while [ "$#" -gt 0 ]; do
    case $1 in
        --preflight) preflight_only=1 ;;
        --fast) want_arm[fast]=1 ;;
        --safe) want_arm[safe]=1 ;;
        --both) want_arm[fast]=1; want_arm[safe]=1 ;;
        --out)
            [ "$#" -ge 2 ] || usage
            out=$2
            shift
            ;;
        *) usage ;;
    esac
    shift
done

pf_log=
pf_ok=1
pf_note() { [ -n "$pf_log" ] && printf '%s\n' "$*" >> "$pf_log"; }
pf_fail() {
    printf 'preflight: %s\n' "$*" >&2
    pf_note "FAIL: $*"
    pf_ok=0
}

preflight() {
    pf_ok=1
    : > "$pf_log"

    if [ ! -d "$src" ]; then
        pf_fail "pinned tree absent (LEAN_LLVM_SRC)"
    elif [ ! -f "$sums" ]; then
        pf_fail "absent: source-verification/SHA256SUMS"
    else
        if ( cd "$src" && sha256sum --check --strict "$sums" ) > "$pf_log.sha256" 2>&1; then
            rows=$(grep -cE '^[0-9a-f]{64}  ' "$sums" || true)
            [ "$rows" = 14 ] ||
                pf_fail "SHA256SUMS carries $rows hash rows, want 14"
            pf_note "sha256sums: $rows rows verified from the pinned tree"
        else
            pf_fail "SHA256SUMS does not verify under the pinned tree (see pin-check.txt.sha256)"
        fi
    fi

    if [ -x "$zig" ]; then
        zig_v=$("$zig" version 2>/dev/null || true)
        pf_note "zig: ${zig_v:-<no output>} at the pinned store path"
        [ "$zig" = "$ZIG_DEFAULT" ] ||
            pf_fail "Zig is not at the pinned store path"
        [ "$zig_v" = "$ZIG_VERSION" ] ||
            pf_fail "Zig version '$zig_v' at the pinned path, want $ZIG_VERSION"
    else
        pf_fail "Zig absent at the pinned store path"
    fi

    for tool in leanc clang lake ld ar nm awk sha256sum taskset flock; do
        command -v "$tool" >/dev/null 2>&1 ||
            pf_fail "missing tool on PATH: $tool"
    done

    for f in \
        kernel/json/zig/build.sh \
        kernel/json/bench/baseline.sh \
        probes/bench/native-tape.sh \
        probes/bench/flat/corpus/manifest.tsv \
        probes/bench/flat/corpus/refusals/refusals.tsv; do
        [ -f "$src/$f" ] || pf_fail "absent under the pinned tree: $f"
    done

    if [ -f "$exp/manifest.tsv" ] &&
        ! cmp -s "$exp/manifest.tsv" "$src/probes/bench/flat/corpus/manifest.tsv"; then
        pf_fail "perf/expected/manifest.tsv differs from the pinned manifest"
    fi
    if [ -f "$exp/refusals.tsv" ] &&
        ! cmp -s "$exp/refusals.tsv" "$src/probes/bench/flat/corpus/refusals/refusals.tsv"; then
        pf_fail "perf/expected/refusals.tsv differs from the pinned refusal table"
    fi

    if ! printf '%s' "${PIN_ARCHIVE_SHA256:-}" | grep -Eq '^[0-9a-f]{64}$'; then
        pf_fail "PIN_ARCHIVE_SHA256 must be set and 64 lowercase hex"
    fi

    if [ "$pf_ok" = 1 ]; then
        printf 'preflight: ok\n'
        return 0
    fi
    printf 'preflight: failed\n' >&2
    return 1
}

die() {
    local code=$1
    shift
    printf 'fault: %s\n' "$*" >&2
    exit "$code"
}

if [ "$preflight_only" = 1 ]; then
    mkdir -p "$here/out/preflight" || die 2 "cannot create perf/out/preflight"
    pf_log=$here/out/preflight/pin-check.txt
    preflight || exit 2
    exit 0
fi

if [ -z "$out" ]; then
    out=$here/out/$(date -u +%Y%m%dT%H%M%SZ)
fi
case $out in
    /*) out_abs=$out ;;
    *) out_abs=$repo/$out ;;
esac
case $out_abs in
    "$here/out/"*) ;;
    *) die 2 "--out must be under perf/out/" ;;
esac
mkdir -p "$out_abs" || die 2 "cannot create the output directory"

exec > >(tee "$out_abs/run.log") 2>&1

if ! printf '%s' "${PIN_ARCHIVE_SHA256:-}" | grep -Eq '^[0-9a-f]{64}$'; then
    die 2 "PIN_ARCHIVE_SHA256 must hold the pinned tree's git-archive sha256"
fi

# Normalise the pinned tree path once it is known to exist.
if [ -d "$src" ]; then
    src=$(cd "$src" && pwd)
fi

pf_log=$out_abs/pin-check.txt
preflight || die 2 "preflight refused"

if [ "${#want_arm[@]}" -eq 0 ]; then
    want_arm[fast]=1
    want_arm[safe]=1
fi
arms=()
[ -n "${want_arm[fast]:-}" ] && arms+=(fast)
[ -n "${want_arm[safe]:-}" ] && arms+=(safe)
if [ "${#arms[@]}" -eq 2 ]; then
    mode_arg=--both
else
    mode_arg=--"${arms[0]}"
fi

declare -A arm_dir=()
declare -A arm_skip=()
declare -A arm_dd_rows=()
declare -A arm_dd_docs=()
declare -A arm_dd_divs=()
declare -A arm_sh_rc=()
declare -A arm_sh_line=()

harness_field() {
    # log, harness path -> two lines: harness_rc, reported reason
    awk -v want="$2" '
        $0 == "# harness: " want { on = 1; next }
        /^# harness: / { on = 0 }
        on && /^harness_rc=/ { rc = substr($0, 12) }
        on && /^harness: / && / reported / {
            r = $0
            sub(/^harness: .* reported /, "", r)
            reason = r
        }
        END { if (rc == "") rc = "none"; print rc; print reason }
    ' "$1"
}

prov_get() {
    # provenance file, key
    awk -F'\t' -v k="$2" '
        $1 == "PROV" && index($2, k "=") == 1 {
            v = $2
            sub(/^[^=]*=/, "", v)
            print v
            exit
        }
    ' "$1"
}

sum_hash() {
    awk -v p="$2" '$2 == p { print $1; exit }' "$1"
}

run_arm() {
    local arm=$1
    local opt=ReleaseFast
    [ "$arm" = safe ] && opt=ReleaseSafe
    local adir=$src/.lake/build/zig-walk/matched/$arm
    local armout=$out_abs/$arm
    local cap=$src/.lake/build/json-baseline
    local rc rows docs divs hrc hreason brc reason skip

    mkdir -p "$armout" || die 5 "cannot create $arm output"

    printf '\n== %s: build (%s) ==\n' "$arm" "$opt"
    CC=leanc ROUNDS="$rounds" REPS="$reps" CPU="$cpu" FLAT_VALIDATE=1 \
        bash "$src/kernel/json/zig/build.sh" --matched --"$arm" \
        > "$armout/build.log" 2>&1
    rc=$?
    if [ "$rc" != 0 ]; then
        tail -20 "$armout/build.log" >&2
        die 3 "$arm: build.sh exited $rc"
    fi

    # Behavior basis: the build's own diff_driver over tests/json/corpus.
    [ -f "$adir/differential.txt" ] || die 3 "$arm: build left no diff_driver output"
    rows=$(grep -c '^row ' "$adir/differential.txt" || true)
    local last
    last=$(tail -1 "$adir/differential.txt")
    docs=${last#documents=}
    docs=${docs%% *}
    divs=${last##*divergences=}
    if ! printf '%s' "$docs" | grep -Eq '^[0-9]+$' ||
        ! printf '%s' "$divs" | grep -Eq '^[0-9]+$'; then
        die 3 "$arm: diff_driver did not print documents/divergences"
    fi
    [ "$rows" = 188 ] || die 3 "$arm: diff_driver rows=$rows, want 188"
    [ "$docs" = 188 ] || die 3 "$arm: diff_driver documents=$docs, want 188"
    [ "$divs" = 0 ] || die 3 "$arm: diff_driver divergences=$divs, want 0"

    # The archive-tree skip of kernel/json/diff/differential.sh is the one
    # recorded nonzero; every other harness failure is a fault.
    { read -r hrc; read -r hreason; } < <(harness_field "$armout/build.log" \
        kernel/json/diff/differential.sh)
    case $hreason in
        "SETUP: no python3 on PATH") skip=no-python3 ;;
        "SETUP: cannot read HEAD:kernel/json/tape_abi.c") skip=no-git-head ;;
        *) skip= ;;
    esac
    if [ "$hrc" != 2 ] || [ -z "$skip" ]; then
        tail -20 "$armout/build.log" >&2
        die 3 "$arm: differential.sh harness_rc=$hrc reason='$hreason' is not the recorded archive-tree skip"
    fi
    grep -qxF "$hreason" "$adir/harness-differential.txt" ||
        die 3 "$arm: the differential.sh log does not carry '$hreason'"

    { read -r brc; read -r reason; } < <(harness_field "$armout/build.log" \
        kernel/json/bench/baseline.sh)
    [ "$brc" = 0 ] || die 3 "$arm: build.sh's baseline harness_rc=$brc reason='$reason'"

    printf '%s: behavior documents=%s divergences=%s; differential.sh skip=%s\n' \
        "$arm" "$docs" "$divs" "$skip"

    # Compose the Zig entry object exactly as build.sh does for EXTRA_OBJS.
    ld -r -o "$adir/zig_entry.o" "$adir/walk_$arm.o" "$adir/c_helpers.o" \
        "$adir/tape_flat_zig.o" > "$armout/ld.log" 2>&1 ||
        die 3 "$arm: ld -r for zig_entry.o failed"

    printf '\n== %s: capture ==\n' "$arm"
    CC=leanc ROUNDS="$rounds" REPS="$reps" CPU="$cpu" FLAT_VALIDATE=1 \
        EXTRA_OBJS="$adir/zig_entry.o" \
        bash "$src/kernel/json/bench/baseline.sh" > "$armout/capture.log" 2>&1
    rc=$?
    if [ "$rc" != 0 ]; then
        tail -20 "$armout/capture.log" >&2
        die 4 "$arm: the baseline capture exited $rc"
    fi

    [ -f "$cap/timings.tsv" ] || die 4 "$arm: the capture left no timings.tsv"
    [ -f "$cap/provenance.txt" ] || die 4 "$arm: the capture left no provenance.txt"
    cp "$cap/timings.tsv" "$armout/timings.tsv" || die 5 "$arm: cannot copy timings.tsv"
    cp "$cap/provenance.txt" "$armout/provenance.txt" || die 5 "$arm: cannot copy provenance.txt"
    cp "$adir/flags.txt" "$armout/flags.txt" || die 5 "$arm: cannot copy flags.txt"
    cp "$adir/objects.sha256" "$armout/objects.sha256" || die 5 "$arm: cannot copy objects.sha256"
    {
        cat "$adir/objects.sha256"
        printf '%s  zig_entry.o\n' "$(sha256sum "$adir/zig_entry.o" | cut -d' ' -f1)"
    } > "$armout/objects.sha256" || die 5 "$arm: cannot record the object hashes"
    cp "$adir/differential.txt" "$armout/diff-driver.txt" || die 5 "$arm: cannot copy the diff_driver output"
    cp "$adir/harness-differential.txt" "$armout/harness-differential.txt" ||
        die 5 "$arm: cannot copy the differential.sh log"
    {
        printf 'diff_driver.rows=%s\n' "$rows"
        printf 'diff_driver.documents=%s\n' "$docs"
        printf 'diff_driver.divergences=%s\n' "$divs"
        printf 'differential_sh.harness_rc=%s\n' "$hrc"
        printf 'differential_sh.skip=%s\n' "$skip"
        printf 'differential_sh.line=%s\n' "$hreason"
    } > "$armout/differential.txt" || die 5 "$arm: cannot record the behavior basis"

    # The capture must have measured the Zig arm, the frozen corpus and the
    # recorded host pinning; the driver's equality gate is its exit 0.
    [ "$(prov_get "$armout/provenance.txt" zig_arm)" = walk-zig ] ||
        die 4 "$arm: the capture did not measure walk-zig"
    [ "$(prov_get "$armout/provenance.txt" flat_validate)" = 1 ] ||
        die 4 "$arm: the capture did not run at FLAT_VALIDATE=1"
    [ "$(prov_get "$armout/provenance.txt" rounds)" = "$rounds" ] ||
        die 4 "$arm: capture rounds are not $rounds"
    [ "$(prov_get "$armout/provenance.txt" reps)" = "$reps" ] ||
        die 4 "$arm: capture repetitions are not $reps"
    [ "$(prov_get "$armout/provenance.txt" cpu_pin)" = "$cpu" ] ||
        die 4 "$arm: capture cpu pin is not $cpu"
    grep -q '^SECTION	name=valid	docs=10' "$armout/timings.tsv" ||
        die 4 "$arm: the valid section does not name ten documents"
    grep -q '^SECTION	name=refusals	docs=18' "$armout/timings.tsv" ||
        die 4 "$arm: the refusal section does not name eighteen documents"

    printf '\n== %s: filter and analysis ==\n' "$arm"
    awk -F'\t' '
        $1 == "PROV" && $2 ~ /^(archive|driver|driver_obj|extra_objs|corpus_manifest|refusals_manifest|cc_path|leanc_path|lake_path|lean_path|python3_path|taskset_path|flock_path|nm_path|kernel_flags|adapter_flags)=/ { next }
        $1 == "SAMPLE" { next }
        $1 == "ROW" && $3 !~ /^arm=(walk-flat|walk-zig)$/ { next }
        $1 == "PAIR" && ($3 != "a=walk-zig" || $4 != "b=walk-flat") { next }
        { print }
    ' "$armout/timings.tsv" > "$armout/timings-filtered.tsv" ||
        die 5 "$arm: row filtering failed"

    awk -f "$here/analyze.awk" -v mode="$arm" \
        -v manifest="$src/probes/bench/flat/corpus/manifest.tsv" \
        -v refusals_file="$src/probes/bench/flat/corpus/refusals/refusals.tsv" \
        "$armout/timings-filtered.tsv" > "$armout/summary.tsv" ||
        die 5 "$arm: analysis failed"

    arm_dir[$arm]=$armout
    arm_skip[$arm]=$skip
    arm_dd_rows[$arm]=$rows
    arm_dd_docs[$arm]=$docs
    arm_dd_divs[$arm]=$divs
    arm_sh_rc[$arm]=$hrc
    arm_sh_line[$arm]=$hreason
}

started=$(date -u +%Y-%m-%dT%H:%M:%SZ)

for arm in "${arms[@]}"; do
    run_arm "$arm"
done

# The behavior basis and the host context must agree across arms.
base_arm=${arms[0]}
for arm in "${arms[@]}"; do
    [ "${arm_dd_rows[$arm]}" = "${arm_dd_rows[$base_arm]}" ] ||
        die 5 "diff_driver rows differ between arms"
    [ "${arm_dd_docs[$arm]}" = "${arm_dd_docs[$base_arm]}" ] ||
        die 5 "diff_driver documents differ between arms"
    [ "${arm_dd_divs[$arm]}" = "${arm_dd_divs[$base_arm]}" ] ||
        die 5 "diff_driver divergences differ between arms"
    [ "$(prov_get "${arm_dir[$arm]}/provenance.txt" host_digest)" = \
        "$(prov_get "${arm_dir[$base_arm]}/provenance.txt" host_digest)" ] ||
        die 5 "the arms were captured on different hosts"
done

# summary.tsv: the two mode blocks in order.
: > "$out_abs/summary.tsv" || die 5 "cannot write summary.tsv"
for arm in "${arms[@]}"; do
    cat "${arm_dir[$arm]}/summary.tsv" >> "$out_abs/summary.tsv" ||
        die 5 "cannot assemble summary.tsv"
done

cp "$src/probes/bench/flat/corpus/manifest.tsv" "$out_abs/manifest.tsv" ||
    die 5 "cannot copy the manifest"
cp "$src/probes/bench/flat/corpus/refusals/refusals.tsv" "$out_abs/refusals.tsv" ||
    die 5 "cannot copy the refusal table"

# Metadata: the identity block first, then the per-arm build record.
meta() { printf '%s %s\n' "$1" "$2"; }
nvalid=$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' \
    "$src/probes/bench/flat/corpus/manifest.tsv")
nref=$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' \
    "$src/probes/bench/flat/corpus/refusals/refusals.tsv")
prov0=${arm_dir[$base_arm]}/provenance.txt
leanflags=$(leanc --print-cflags 2>/dev/null) ||
    die 5 "leanc --print-cflags failed"
out_rel=${out_abs#"$repo/"}
run_command=${T4_RUN_COMMAND:-"bash perf/run.sh $mode_arg --out $out_rel"}

{
    meta item T4
    meta source.repo "$LEAN_LLVM_REPO"
    meta source.branch "$LEAN_LLVM_BRANCH"
    meta source.commit "$LEAN_LLVM_COMMIT"
    meta source.extract "$(basename "$src")"
    meta source.path_env LEAN_LLVM_SRC
    meta source.archive.sha256 "$PIN_ARCHIVE_SHA256"
    meta source.sha256sums.sha256 "$(sha256sum "$sums" | cut -d' ' -f1)"
    meta source.walk.sha256 "$(sum_hash "$sums" kernel/json/zig/walk.zig)"
    meta source.walk_matched.sha256 "$(sum_hash "$sums" kernel/json/zig/walk_matched.zig)"
    meta source.c_helpers.sha256 "$(sum_hash "$sums" kernel/json/zig/c_helpers.c)"
    meta source.tape_flat.sha256 "$(sum_hash "$sums" kernel/json/tape_flat.c)"
    meta source.tape_abi.sha256 "$(sum_hash "$sums" kernel/json/tape_abi.c)"
    meta source.build_sh.sha256 "$(sum_hash "$sums" kernel/json/zig/build.sh)"
    meta zig.path "$zig"
    meta zig.version "$("$zig" version)"
    meta zig.target "$ZIG_TARGET"
    meta zig.cpu "$ZIG_MCPU"
    meta zig.flags '-fPIC -fcompiler-rt -I kernel/json'
    meta lane matched
    meta flat_validate 1
    meta staging_flags "$staging_flags"
    meta behavior.diff_driver.rows "${arm_dd_rows[$base_arm]}"
    meta behavior.diff_driver.documents "${arm_dd_docs[$base_arm]}"
    meta behavior.diff_driver.divergences "${arm_dd_divs[$base_arm]}"
    meta behavior.differential_sh.skip "${arm_skip[$base_arm]}"
    meta corpus.valid "$nvalid"
    meta corpus.refusals "$nref"
    meta corpus.manifest.sha256 "$(sha256sum "$out_abs/manifest.tsv" | cut -d' ' -f1)"
    meta corpus.refusals.sha256 "$(sha256sum "$out_abs/refusals.tsv" | cut -d' ' -f1)"
    meta capture.rounds "$rounds"
    meta capture.reps "$reps"
    meta capture.cpu "$cpu"
    meta capture.warmups "$warmups"
    meta host.worker "$(uname -n)"
    meta host.uname "$(prov_get "$prov0" uname)"
    meta host.cpu_model "$(prov_get "$prov0" cpu_model)"
    meta host.nproc "$(prov_get "$prov0" nproc)"
    meta host.digest "$(prov_get "$prov0" host_digest)"
    meta run.command "$run_command"
    meta run.started "$started"
    meta run.finished "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    meta c.flags "$c_flags"
    meta adapter.flags "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 $leanflags -I kernel/json -DTAPE_ABI_ZIG=1"
    for arm in "${arms[@]}"; do
        local_dir=${arm_dir[$arm]}
        meta "build.$arm.walk_flags" \
            "$(awk -F= '$1 == "walk_flags" { sub(/^[^=]*=/, ""); print; exit }' "$local_dir/flags.txt")"
        meta "build.$arm.archive_baseline_sha256" "$(prov_get "$local_dir/provenance.txt" archive_sha256)"
        meta "build.$arm.archive_zig_sha256" \
            "$(awk -F= '$1 == "zig_archive_sha256" { sub(/^[^=]*=/, ""); print; exit }' "$local_dir/flags.txt")"
        for obj in "walk_$arm.o" c_helpers.o tape_flat_zig.o tape_abi_zig.o zig_entry.o; do
            meta "build.$arm.object.$obj" \
                "$(awk -v n="$obj" '{ p = $2; sub(/.*\//, "", p); if (p == n) { print $1; exit } }' "$local_dir/objects.sha256")"
        done
    done
} > "$out_abs/metadata.txt" || die 5 "cannot write metadata.txt"

# The pinned tree must still verify after the run.
if ( cd "$src" && sha256sum --check --strict "$sums" ) > "$out_abs/pin-recheck.txt" 2>&1; then
    printf 'pin-recheck: 14 rows verified after the run\n'
else
    die 2 "the pinned tree no longer matches SHA256SUMS after the run"
fi
for arm in "${arms[@]}"; do
    cp "$out_abs/pin-check.txt" "${arm_dir[$arm]}/pin-check.txt" 2>/dev/null || true
    cp "$out_abs/pin-recheck.txt" "${arm_dir[$arm]}/pin-recheck.txt" 2>/dev/null || true
done

printf '\n== summary ==\n'
cat "$out_abs/summary.tsv"
printf '\nrun: %s\n' "$out_abs"
exit 0
