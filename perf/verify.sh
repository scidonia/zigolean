#!/usr/bin/env bash
# Verify the checked-in T4 record against the repository's pin.
#
#   bash perf/verify.sh
#
# This check needs the repository only: no pinned tree, no Zig, no network.
# It re-derives `perf/expected/summary.tsv` from the checked-in timings rows,
# diffs it, checks the identity fields against source-verification/pin.env and
# SHA256SUMS, and checks the manifest/refusal counts, hashes and row sets.
#
# It proves the record's identity and that the summary is the documented
# function of the recorded rows.  It cannot recompute the built object hashes
# or prove that the recorded ratios were physically measured; the raw capture
# bundle is the evidence for those layers.
#
# Exit: 0 every check passed; 1 one or more named checks failed.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
exp=$here/expected
meta_file=$exp/metadata.txt
sums=$repo/source-verification/SHA256SUMS
pin=$repo/source-verification/pin.env

fails=0
fail() {
    printf 'verify: %s\n' "$*" >&2
    fails=$((fails + 1))
}

[ -f "$pin" ] || { printf 'verify: missing source-verification/pin.env\n' >&2; exit 1; }
# shellcheck source=../source-verification/pin.env
. "$pin"

required=(
    metadata.txt manifest.tsv refusals.tsv summary.tsv sources.sha256
    timings-fast.tsv timings-safe.tsv
)
for f in "${required[@]}"; do
    [ -f "$exp/$f" ] || fail "missing perf/expected/$f"
done
[ -f "$sums" ] || fail "missing source-verification/SHA256SUMS"
if [ "$fails" -ne 0 ]; then
    printf 'verify: %d failure(s)\n' "$fails" >&2
    exit 1
fi

meta() {
    awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$meta_file"
}

is64() {
    printf '%s' "$1" | grep -Eq '^[0-9a-f]{64}$'
}

# --- recorded sources ------------------------------------------------------

( cd "$repo" && sha256sum --check --strict perf/expected/sources.sha256 ) >/dev/null 2>&1 ||
    fail "perf/expected/sources.sha256 does not verify"
listed=$(awk 'NF == 2 { print $2 }' "$exp/sources.sha256" 2>/dev/null | sort | paste -sd, -)
[ "$listed" = "perf/analyze.awk,perf/run.sh,perf/verify.sh" ] ||
    fail "perf/expected/sources.sha256 does not name exactly the three perf scripts"

# --- identity against the pin ---------------------------------------------

declare -A sums_of=()
while read -r h p; do
    [ -n "$h" ] && [ -n "${p:-}" ] && sums_of[$p]=$h
done < "$sums"

[ "$(meta source.repo)" = "$LEAN_LLVM_REPO" ] || fail "source.repo is not the pinned repository"
[ "$(meta source.branch)" = "$LEAN_LLVM_BRANCH" ] || fail "source.branch is not $LEAN_LLVM_BRANCH"
[ "$(meta source.commit)" = "$LEAN_LLVM_COMMIT" ] || fail "source.commit is not $LEAN_LLVM_COMMIT"
[ "$(meta source.path_env)" = "LEAN_LLVM_SRC" ] || fail "source.path_env is not LEAN_LLVM_SRC"
[ "$(meta source.sha256sums.sha256)" = "$(sha256sum "$sums" | cut -d' ' -f1)" ] ||
    fail "source.sha256sums.sha256 does not hash SHA256SUMS"
[ "$(meta zig.path)" = "$ZIG_DEFAULT" ] || fail "zig.path is not the pinned store path"
[ "$(meta zig.version)" = "$ZIG_VERSION" ] || fail "zig.version is not $ZIG_VERSION"
[ "$(meta zig.target)" = "$ZIG_TARGET" ] || fail "zig.target is not $ZIG_TARGET"
[ "$(meta zig.cpu)" = "$ZIG_MCPU" ] || fail "zig.cpu is not $ZIG_MCPU"
case $(meta zig.flags) in
    *-fPIC*-fcompiler-rt*) ;;
    *) fail "zig.flags lacks -fPIC -fcompiler-rt" ;;
esac
[ "$(meta lane)" = "matched" ] || fail "lane is not matched"
[ "$(meta flat_validate)" = "1" ] || fail "flat_validate is not 1"
[ "$(meta staging_flags)" = "-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1" ] ||
    fail "staging_flags is not the matched staging set"
[ "$(meta c.flags)" = "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json" ] ||
    fail "c.flags is not the recorded C object recipe"
case $(meta adapter.flags) in
    *-DTAPE_ABI_ZIG=1*) ;;
    *) fail "adapter.flags lacks -DTAPE_ABI_ZIG=1" ;;
esac
case $(meta adapter.flags) in
    *"-I kernel/json"*) ;;
    *) fail "adapter.flags lacks the tree-relative include" ;;
esac
for pair in \
    "source.walk.sha256 kernel/json/zig/walk.zig" \
    "source.walk_matched.sha256 kernel/json/zig/walk_matched.zig" \
    "source.c_helpers.sha256 kernel/json/zig/c_helpers.c" \
    "source.tape_flat.sha256 kernel/json/tape_flat.c" \
    "source.tape_abi.sha256 kernel/json/tape_abi.c" \
    "source.build_sh.sha256 kernel/json/zig/build.sh"; do
    key=${pair%% *}
    path=${pair#* }
    [ "$(meta "$key")" = "${sums_of[$path]:-}" ] ||
        fail "$key does not match SHA256SUMS:$path"
done
is64 "$(meta source.archive.sha256)" || fail "source.archive.sha256 is not 64-hex"
is64 "$(meta source.sha256sums.sha256)" || fail "source.sha256sums.sha256 is not 64-hex"

[ "$(meta capture.rounds)" = "5" ] || fail "capture.rounds is not 5"
[ "$(meta capture.reps)" = "21" ] || fail "capture.reps is not 21"
[ "$(meta capture.cpu)" = "0" ] || fail "capture.cpu is not 0"
[ "$(meta capture.warmups)" = "1" ] || fail "capture.warmups is not 1"

[ "$(meta corpus.valid)" = "10" ] || fail "corpus.valid is not 10"
[ "$(meta corpus.refusals)" = "18" ] || fail "corpus.refusals is not 18"

[ "$(meta behavior.diff_driver.rows)" = "188" ] || fail "behavior.diff_driver.rows is not 188"
[ "$(meta behavior.diff_driver.documents)" = "188" ] || fail "behavior.diff_driver.documents is not 188"
[ "$(meta behavior.diff_driver.divergences)" = "0" ] || fail "behavior.diff_driver.divergences is not 0"
case $(meta behavior.differential_sh.skip) in
    no-python3 | no-git-head) ;;
    *) fail "behavior.differential_sh.skip is not the recorded archive-tree skip" ;;
esac

for k in host.worker host.uname host.cpu_model host.nproc run.command run.started run.finished; do
    [ -n "$(meta "$k")" ] || fail "metadata lacks $k"
done
is64 "$(meta host.digest)" || fail "host.digest is not 64-hex"
case $(meta run.command) in
    "bash perf/run.sh "*) ;;
    *) fail "run.command is not a repository-relative run invocation" ;;
esac
if [ "$(wc -l < "$meta_file")" -lt 40 ]; then
    fail "metadata.txt has fewer than 40 lines"
fi
if grep -Eq '(^|[[:space:]])/(tmp|home)/' "$meta_file"; then
    fail "metadata.txt carries a machine-local path"
fi

# Per-arm built identity: recorded, 64-hex and mode-specific.
for arm in fast safe; do
    mode=ReleaseFast
    [ "$arm" = safe ] && mode=ReleaseSafe
    for k in \
        "build.$arm.archive_baseline_sha256" \
        "build.$arm.archive_zig_sha256" \
        "build.$arm.object.walk_$arm.o" \
        "build.$arm.object.c_helpers.o" \
        "build.$arm.object.tape_flat_zig.o" \
        "build.$arm.object.tape_abi_zig.o" \
        "build.$arm.object.zig_entry.o"; do
        is64 "$(meta "$k")" || fail "$k is missing or not 64-hex"
    done
    case $(meta "build.$arm.walk_flags") in
        *"-O $mode"*) ;;
        *) fail "build.$arm.walk_flags does not record -O $mode" ;;
    esac
    case $(meta "build.$arm.walk_flags") in
        *-mcpu=x86_64_v3+pclmul*) ;;
        *) fail "build.$arm.walk_flags lacks -mcpu=x86_64_v3+pclmul" ;;
    esac
done

# --- corpus tables ---------------------------------------------------------

[ "$(sha256sum "$exp/manifest.tsv" | cut -d' ' -f1)" = "$(meta corpus.manifest.sha256)" ] ||
    fail "manifest.tsv does not hash to corpus.manifest.sha256"
[ "$(sha256sum "$exp/refusals.tsv" | cut -d' ' -f1)" = "$(meta corpus.refusals.sha256)" ] ||
    fail "refusals.tsv does not hash to corpus.refusals.sha256"
[ "$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/manifest.tsv")" = "10" ] ||
    fail "manifest.tsv does not carry ten document rows"
[ "$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/refusals.tsv")" = "18" ] ||
    fail "refusals.tsv does not carry eighteen document rows"
[ -z "$(awk 'NR > 1 && NF { print $1 }' "$exp/manifest.tsv" | sort | uniq -d)" ] ||
    fail "manifest.tsv repeats a document name"
[ -z "$(awk 'NR > 1 && NF { print $1 }' "$exp/refusals.tsv" | sort | uniq -d)" ] ||
    fail "refusals.tsv repeats a document name"

# --- timings row sets and hygiene -----------------------------------------

for arm in fast safe; do
    tf=$exp/timings-$arm.tsv
    if grep -Eq $'^PROV\t(archive|driver|driver_obj|extra_objs|corpus_manifest|refusals_manifest|cc_path|leanc_path|lake_path|lean_path|python3_path|taskset_path|flock_path|nm_path|kernel_flags|adapter_flags)=' "$tf"; then
        fail "timings-$arm.tsv retains a path-valued PROV row"
    fi
    if grep -q '/tmp/' "$tf" || grep -q '/home/' "$tf"; then
        fail "timings-$arm.tsv carries a machine-local path"
    fi
    if awk -F'\t' '
            $1 == "SAMPLE" { bad = 1 }
            $1 == "ROW" && $3 !~ /^arm=(walk-flat|walk-zig)$/ { bad = 1 }
            $1 == "PAIR" && ($3 != "a=walk-zig" || $4 != "b=walk-flat") { bad = 1 }
            END { exit bad ? 1 : 0 }
        ' "$tf"; then
        :
    else
        fail "timings-$arm.tsv carries a row the filter must have dropped"
    fi
    grep -qx $'PROV\trounds=5' "$tf" || fail "timings-$arm.tsv does not record rounds=5"
    grep -qx $'PROV\treps=21' "$tf" || fail "timings-$arm.tsv does not record reps=21"

    if ! problems=$(awk -F'\t' -v man="$exp/manifest.tsv" -v ref="$exp/refusals.tsv" '
        BEGIN {
            while ((getline l < man) > 0) {
                split(l, fld, "\t")
                if (fld[1] != "name" && fld[1] != "") valid[fld[1]] = 1
            }
            close(man)
            while ((getline l < ref) > 0) {
                split(l, fld, "\t")
                if (fld[1] != "name" && fld[1] != "") refd[fld[1]] = 1
            }
            close(ref)
        }
        $1 == "PAIR" {
            d = $2; sub(/^doc=/, "", d)
            if (d in valid) pv[d] = 1
            else if (d in refd) pr[d] = 1
            else bad[d] = 1
        }
        $1 == "ROW" {
            d = $2; sub(/^doc=/, "", d)
            armname = $3; sub(/^arm=/, "", armname)
            if ((d in valid) && (armname == "walk-flat" || armname == "walk-zig")) rw[d, armname] = 1
        }
        END {
            for (d in valid) {
                if (!(d in pv)) print "valid pair missing for " d
                if (!((d, "walk-flat") in rw)) print "walk-flat row missing for " d
                if (!((d, "walk-zig") in rw)) print "walk-zig row missing for " d
            }
            for (d in refd) if (!(d in pr)) print "refusal pair missing for " d
            for (d in bad) print "pair for a document outside the corpus: " d
        }
    ' "$tf"); then
        fail "timings-$arm.tsv row-set check did not run"
    elif [ -n "$problems" ]; then
        fail "timings-$arm.tsv row sets: $(printf '%s' "$problems" | paste -sd ';' -)"
    fi
done

# --- summary is the analysis of the recorded rows -------------------------

mode_lines=$(grep -c '^MODE' "$exp/summary.tsv" || true)
[ "$mode_lines" = 2 ] || fail "summary.tsv does not carry exactly two MODE blocks"
[ "$(awk '$1 == "MODE" { print $2 }' "$exp/summary.tsv" | paste -sd, -)" = "fast,safe" ] ||
    fail "summary.tsv mode blocks are not fast,safe in that order"

for arm in fast safe; do
    derived=$(awk -f "$here/analyze.awk" -v mode="$arm" \
        -v manifest="$exp/manifest.tsv" \
        -v refusals_file="$exp/refusals.tsv" \
        "$exp/timings-$arm.tsv" 2>/dev/null)
    rc=$?
    if [ "$rc" != 0 ]; then
        fail "analyze.awk failed on timings-$arm.tsv"
        continue
    fi
    block=$(awk -v m="$arm" '
        $1 == "MODE" { on = ($2 == m); if (on) print; next }
        on { print }
    ' "$exp/summary.tsv")
    if [ "$derived" != "$block" ]; then
        fail "summary.tsv $arm block is not the analysis of timings-$arm.tsv"
        diff <(printf '%s\n' "$derived") <(printf '%s\n' "$block") 2>/dev/null | head -6 >&2
    fi
done

if [ "$fails" -eq 0 ]; then
    printf 'verify: ok\n'
    exit 0
fi
printf 'verify: %d failure(s)\n' "$fails" >&2
exit 1
