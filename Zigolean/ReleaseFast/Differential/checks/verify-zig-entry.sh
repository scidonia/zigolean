#!/usr/bin/env bash
# Gate and compare the Zig-defined public entry against the preserved baseline.
#
#   bash Zigolean/ReleaseFast/Differential/checks/verify-zig-entry.sh
#
# Requires the candidate build from `public-build-zig-entry.sh`.  Runs the
# public-entry differential on the candidate executable (the frozen corpus,
# the comparator and its mutating controls), runs the preserved baseline
# executable over the same corpus, requires the two observation streams to be
# byte-identical, asserts the symbol provenance, and records an early
# end-to-end timing comparison.  Walk-only timing is not part of this check:
# the walk object is the pinned one and is recorded by hash in the metadata.
#
# Writes under PUBLIC_RUN_OUT (default /tmp/releasefast-public-zig-entry-out,
# the build script's default).  The variable is exported so every child run --
# `public-run.sh`, `public-compare.sh` and the two executables -- reads and
# writes the same directory.  No environment beyond the build order is
# required.  Exit 0 when the streams agree and the provenance holds; 1
# otherwise.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
out=.lake/build/releasefast-public
base=$out/baseline
record=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-zig-entry-out}
# `public-run.sh` has its own default; without this export it would write the
# observation stream into the public lane's directory while this check reads
# `$record/public.obs`.
export PUBLIC_RUN_OUT="$record"
entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control
base_entry=$base/zigolean-releasefast-entry-check
table=$d/public-cases.tsv
cases=$d/cases.tsv
native=leanllvm_json_tape_native
rounds=${ZIG_ENTRY_ROUNDS:-51}

die() { printf 'verify-zig-entry: %s\n' "$*" >&2; exit 1; }

for f in "$entry" "$control" "$base_entry" "$table" "$cases" \
  "$record/metadata.txt" "$out/obj/zig_entry.o"; do
  [ -e "$f" ] || die "missing $f; run public-build-zig-entry.sh"
done

sha_of() { sha256sum "$1" | cut -d' ' -f1; }
meta_hash() { awk -v k="$1" '$1 == k { print $2; exit }' "$record/metadata.txt"; }

# The two arms must be the binaries the metadata names, and the link map must
# show the Zig object satisfying the Lean symbol.  The observation streams
# alone cannot distinguish the two entries: both call the same producer.
[ "$(sha_of "$base_entry")" = "$(meta_hash baseline.exe.sha256)" ] ||
  die "the preserved baseline is not the one the metadata names"
[ "$(sha_of "$entry")" = "$(meta_hash candidate.exe.sha256)" ] ||
  die "the candidate executable is not the one the metadata names"
grep -qx 'link.relink.matches_candidate yes' "$record/metadata.txt" ||
  die "the link map does not reproduce the candidate executable"
grep -qx 'link.selection zig_entry.o <- ParseNative.c.o.export (leanllvm_json_tape_native)' \
  "$record/metadata.txt" ||
  die "the link map does not record zig_entry.o satisfying leanllvm_json_tape_native"

# --- the published differential gate on the candidate -----------------------
bash "$d/public-run.sh" > "$record/public-run.log" 2>&1 ||
  { tail -30 "$record/public-run.log" >&2; die "public-run.sh failed"; }
[ -s "$record/public.obs" ] || die "candidate produced no observation stream"
printf 'verify-zig-entry: candidate gate rows=%s sha256=%s\n' \
  "$(wc -l < "$record/public.obs")" "$(sha256sum "$record/public.obs" | cut -d' ' -f1)"

# --- the preserved baseline over the same corpus ----------------------------
PUBLIC_TABLE=$table PUBLIC_CASES=$cases "$base_entry" > "$record/baseline.obs"
PUBLIC_OBS=$record/baseline.obs bash "$d/public-compare.sh" \
  > "$record/baseline.compare.txt"
printf 'verify-zig-entry: baseline gate rows=%s sha256=%s\n' \
  "$(wc -l < "$record/baseline.obs")" "$(sha256sum "$record/baseline.obs" | cut -d' ' -f1)"

# --- byte equality -----------------------------------------------------------
if ! cmp -s "$record/baseline.obs" "$record/public.obs"; then
  cmp "$record/baseline.obs" "$record/public.obs" >&2 || true
  die "the two observation streams differ"
fi
printf 'verify-zig-entry: streams byte-identical (%s bytes)\n' \
  "$(wc -c < "$record/public.obs")"

# --- symbol provenance -------------------------------------------------------
zig_def=$(nm "$out/obj/zig_entry.o" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$zig_def" = T ] || die "zig_entry.o lacks a T $native"
exe_def=$(nm "$entry" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$exe_def" = T ] || die "candidate executable lacks a T $native"
if nm "$out/obj/tape_abi_zig_replaced.o" \
    | awk -v s="$native" '$3 == s { found = 1 } END { exit !found }'; then
  die "the renamed adapter object defines $native"
fi

members=$(grep -c '^reachable.member ' "$record/metadata.txt" || true)
[ "$members" -gt 0 ] || die "metadata records no reachable archive member"
c_members=$(grep '^reachable.member ' "$record/metadata.txt" \
  | awk '{ print $2 }' | sort | paste -sd, -)
printf 'verify-zig-entry: %s reachable objects: %s\n' "$members" "$c_members"

# A call site in the executable, beside the definition.
calls=$(objdump -d "$entry" | grep -c "call.*<$native" || true)
printf 'verify-zig-entry: call sites to %s in the executable: %s\n' "$native" "$calls"

# --- early timing ------------------------------------------------------------
# One run is the whole frozen corpus through the public entry.  The arms are
# interleaved so drift cannot favour one; the first pair is reported as warm-up
# and excluded from the median.  This is an early measurement of named
# executables, not the frozen V2 gate, which pins its own executable hashes.
timing=$record/timing.tsv
printf 'arm\trun\tnanoseconds\n' > "$timing"
arm_run() {
  local arm=$1 bin=$2 run=$3 start end ns
  start=$(date +%s%N)
  PUBLIC_TABLE=$table PUBLIC_CASES=$cases "$bin" > /dev/null
  end=$(date +%s%N)
  ns=$(( end - start ))
  printf '%s\t%s\t%s\n' "$arm" "$run" "$ns" >> "$timing"
}
for i in $(seq 1 "$rounds"); do
  arm_run candidate "$entry" "$i"
  arm_run baseline "$base_entry" "$i"
done

median() {
  awk -F'\t' -v arm="$1" '$1 == arm && $2 + 0 >= 2 { print $3 }' "$timing" \
    | sort -n | awk '{ v[NR] = $1 } END { if (NR) print v[int((NR + 1) / 2)] }'
}
warm_c=$(awk -F'\t' '$1 == "candidate" && $2 == 1 { print $3 }' "$timing")
warm_b=$(awk -F'\t' '$1 == "baseline" && $2 == 1 { print $3 }' "$timing")
# The headline median excludes the warm-up pair, which is reported separately.
med_c=$(median candidate)
med_b=$(median baseline)
[ -n "$med_c" ] && [ -n "$med_b" ] && [ "$med_b" -gt 0 ] ||
  die "timing rows are missing"
ppm=$(awk -v c="$med_c" -v b="$med_b" 'BEGIN { printf "%d", (c / b) * 1000000 + 0.5 }')
{
  printf 'rounds %s\n' "$rounds"
  printf 'candidate.median.ns %s\n' "$med_c"
  printf 'baseline.median.ns %s\n' "$med_b"
  printf 'candidate/baseline.ppm %s\n' "$ppm"
  printf 'warmup.candidate.ns %s\n' "$warm_c"
  printf 'warmup.baseline.ns %s\n' "$warm_b"
  printf 'reference.threshold ppm<=1100000 (the frozen V2 end-to-end threshold; not enforced on this early measurement)\n'
  printf 'walk-only not measured: walk_fast.o is the pinned walk object, sha256 below\n'
  printf 'walk_fast.o.sha256 %s\n' "$(sha_of "$out/obj/walk_fast.o")"
} > "$record/timing-summary.txt"
cat "$record/timing-summary.txt"

printf 'verify-zig-entry: streams agree; provenance holds; record at %s\n' "$record"
