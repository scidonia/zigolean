#!/usr/bin/env bash
# Gate and compare the Zig-defined public entry against the preserved baseline.
#
#   bash Zigolean/ReleaseFast/Differential/checks/verify-zig-entry.sh
#
# Requires the candidate build from `public-build-zig-entry.sh`.  Runs the
# public-entry differential on the candidate executable (the frozen corpus,
# the comparator and its mutating controls), runs the preserved baseline
# executable over the same corpus, requires the two observation streams to be
# byte-identical, asserts the symbol provenance of the Zig export, of the five
# Zig entry symbols, of the Zig staging symbol, of the stage-1 classifier
# masks, of the UTF-8 verdict and of the three walk helpers (the pinned
# `c_helpers.o` is gone), of the Zig escape-position list (with the expander
# left in the renamed pinned escape object), requires the residual non-Zig
# closure to be exactly the two pinned C members the fallback still needs, and
# records an early
# end-to-end timing comparison.
# Walk-only timing is not part of this check:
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
  "$record/metadata.txt" "$out/obj/zig_entry.o" "$out/obj/entry_zig.o" \
  "$out/obj/staging_zig.o" "$out/obj/escape_zig.o" \
  "$out/obj/s1_zig.o" "$out/obj/utf8_zig.o" "$out/obj/helpers_zig.o" \
  "$out/obj/escape_candidate.o"; do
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

# The ported units are only identified if the build compared their recorded
# `source.sha256` rows against the pinned expected record.  Every one of the
# eighteen covered units must have been checked.
grep -qx 'source.identity.gate yes' "$record/metadata.txt" ||
  die "the build did not run the source-identity gate"
ident_rows=$(meta_hash source.identity.rows)
[ -n "$ident_rows" ] || die "the metadata records no source.identity.rows"
[ "$ident_rows" -eq 18 ] ||
  die "the source-identity gate covered '$ident_rows' rows, expected 18"
ident_expected=$(grep -c '^source.identity.expected ' "$record/metadata.txt" || true)
[ "$ident_expected" -eq "$ident_rows" ] ||
  die "the source-identity gate recorded $ident_expected expected rows for $ident_rows checked"
printf 'verify-zig-entry: source identity gate yes; rows=%s expected rows=%s\n' \
  "$ident_rows" "$ident_expected"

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

# The entry unit is Zig: `entry.h`'s five symbols are defined once each, by
# entry_zig.o, and the pinned entry.o member is gone from the candidate
# archive and from its reachable set.
archive=$out/libnative_tape_zig_entry.a
[ -e "$archive" ] || die "missing $archive; run public-build-zig-entry.sh"
if ar t "$archive" | grep -qx 'entry.o'; then
  die "the candidate archive still carries entry.o"
fi
entry_syms=(leanllvm_json_entry_pos8 leanllvm_json_entry_b8 \
            leanllvm_json_entry_b3 leanllvm_json_entry_auto \
            leanllvm_json_entry_table)
entry_definers() {
  nm -g --defined-only "$archive" | awk -v s="$1" '
    /^[^ ]+\.o:$/ { m = $0; sub(/:$/, "", m); next }
    $3 == s && $2 ~ /^[Tt]$/ { print m }'
}
for s in "${entry_syms[@]}"; do
  def=$(nm "$out/obj/entry_zig.o" | awk -v s="$s" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "entry_zig.o lacks a T $s"
  definers=$(entry_definers "$s" | sort -u | paste -sd, -)
  [ "$definers" = "entry_zig.o" ] ||
    die "the archive defines $s in '$definers', want only entry_zig.o"
done
reach=$(grep '^reachable.member ' "$record/metadata.txt" | awk '{ print $2 }')
printf '%s\n' "$reach" | grep -qx 'entry_zig.o' ||
  die "the reachable set lacks entry_zig.o"
if printf '%s\n' "$reach" | grep -qx 'entry.o'; then
  die "the reachable set still carries entry.o"
fi
printf 'verify-zig-entry: entry symbols defined by entry_zig.o: %s\n' \
  "${entry_syms[*]}"

# The staging is Zig: `leanllvm_json_tape_flat_zig` is defined once, by
# staging_zig.o, and the pinned C staging member is gone from the candidate
# archive and from its reachable set.
staging=leanllvm_json_tape_flat_zig
if ar t "$archive" | grep -qx 'tape_flat_zig.o'; then
  die "the candidate archive still carries tape_flat_zig.o"
fi
staging_def=$(nm "$out/obj/staging_zig.o" | awk -v s="$staging" '$3 == s && !done { print $2; done = 1 }')
[ "$staging_def" = T ] || die "staging_zig.o lacks a T $staging"
staging_definers=$(entry_definers "$staging" | sort -u | paste -sd, -)
[ "$staging_definers" = "staging_zig.o" ] ||
  die "the archive defines $staging in '$staging_definers', want only staging_zig.o"
printf '%s\n' "$reach" | grep -qx 'staging_zig.o' ||
  die "the reachable set lacks staging_zig.o"
if printf '%s\n' "$reach" | grep -qx 'tape_flat_zig.o'; then
  die "the reachable set still carries tape_flat_zig.o"
fi
printf 'verify-zig-entry: staging symbol defined by staging_zig.o: %s\n' "$staging"

# The stage-1 classifier masks and the UTF-8 verdict are Zig: each symbol is
# defined once by its Zig object, both objects are in the reachable set, the
# pinned C members are gone from the archive and the reachable set, and the
# staging still calls both symbols.
s1_sym=leanllvm_json_s1_masks
utf8_sym=leanllvm_json_utf8
single_zig_member() {
  local dropped=$1 obj=$2 sym=$3 def definers
  if ar t "$archive" | grep -qx "$dropped"; then
    die "the candidate archive still carries $dropped"
  fi
  def=$(nm "$out/obj/$obj" | awk -v s="$sym" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "$obj lacks a T $sym"
  definers=$(entry_definers "$sym" | sort -u | paste -sd, -)
  [ "$definers" = "$obj" ] ||
    die "the archive defines $sym in '$definers', want only $obj"
  printf '%s\n' "$reach" | grep -qx "$obj" ||
    die "the reachable set lacks $obj"
  if printf '%s\n' "$reach" | grep -qx "$dropped"; then
    die "the reachable set still carries $dropped"
  fi
}
single_zig_member s1_block.o s1_zig.o "$s1_sym"
single_zig_member utf8.o utf8_zig.o "$utf8_sym"
staging_undef=$(nm -u "$out/obj/staging_zig.o" | awk '{ print $NF }')
printf '%s\n' "$staging_undef" | grep -qx "$s1_sym" ||
  die "staging_zig.o no longer references $s1_sym"
printf '%s\n' "$staging_undef" | grep -qx "$utf8_sym" ||
  die "staging_zig.o no longer references $utf8_sym"
printf 'verify-zig-entry: s1/utf8 defined by s1_zig.o/utf8_zig.o: %s %s\n' \
  "$s1_sym" "$utf8_sym"

# The three primitives the Zig walk calls are Zig: each has a `T` definition in
# helpers_zig.o, is defined by exactly one archive member (that object), the
# object is in the reachable set, the pinned c_helpers.o is gone from the
# archive and from the reachable set, and the walk still references exactly
# these three.
helper_syms=(llzig_body_scan llzig_gap_recover llzig_validate_body)
if ar t "$archive" | grep -qx 'c_helpers.o'; then
  die "the candidate archive still carries c_helpers.o"
fi
for s in "${helper_syms[@]}"; do
  def=$(nm "$out/obj/helpers_zig.o" | awk -v s="$s" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "helpers_zig.o lacks a T $s"
  definers=$(entry_definers "$s" | sort -u | paste -sd, -)
  [ "$definers" = "helpers_zig.o" ] ||
    die "the archive defines $s in '$definers', want only helpers_zig.o"
done
printf '%s\n' "$reach" | grep -qx 'helpers_zig.o' ||
  die "the reachable set lacks helpers_zig.o"
if printf '%s\n' "$reach" | grep -qx 'c_helpers.o'; then
  die "the reachable set still carries c_helpers.o"
fi
walk_helpers=$(nm -u "$out/obj/walk_fast.o" | awk '{ print $NF }' \
  | grep '^llzig_' | sort -u | paste -sd, - || true)
want_helpers=$(printf '%s\n' "${helper_syms[@]}" | sort -u | paste -sd, -)
[ "$walk_helpers" = "$want_helpers" ] ||
  die "walk_fast.o references '$walk_helpers', want exactly '$want_helpers'"
printf 'verify-zig-entry: walk helpers defined by helpers_zig.o: %s\n' \
  "${helper_syms[*]}"

# The escape-position list is Zig: `leanllvm_json_escape_list` is defined once,
# by escape_zig.o; the pinned `escape.o` is gone; the remaining escape.c object
# defines only the expander, with the list entry renamed and the canonical one
# absent.
esc_list=leanllvm_json_escape_list
esc_expand=leanllvm_json_escape_expand
if ar t "$archive" | grep -qx 'escape.o'; then
  die "the candidate archive still carries escape.o"
fi
esc_def=$(nm "$out/obj/escape_zig.o" | awk -v s="$esc_list" '$3 == s && !done { print $2; done = 1 }')
[ "$esc_def" = T ] || die "escape_zig.o lacks a T $esc_list"
esc_definers=$(entry_definers "$esc_list" | sort -u | paste -sd, -)
[ "$esc_definers" = "escape_zig.o" ] ||
  die "the archive defines $esc_list in '$esc_definers', want only escape_zig.o"
exp_def=$(nm "$out/obj/escape_candidate.o" | awk -v s="$esc_expand" '$3 == s && !done { print $2; done = 1 }')
[ "$exp_def" = T ] || die "escape_candidate.o lacks a T $esc_expand"
if nm "$out/obj/escape_candidate.o" \
    | awk -v s="$esc_list" '$3 == s { found = 1 } END { exit !found }'; then
  die "escape_candidate.o defines the canonical $esc_list"
fi
exp_definers=$(entry_definers "$esc_expand" | sort -u | paste -sd, -)
[ "$exp_definers" = "escape_candidate.o" ] ||
  die "the archive defines $esc_expand in '$exp_definers', want only escape_candidate.o"
printf '%s\n' "$reach" | grep -qx 'escape_zig.o' ||
  die "the reachable set lacks escape_zig.o"
printf '%s\n' "$reach" | grep -qx 'escape_candidate.o' ||
  die "the reachable set lacks escape_candidate.o"
if printf '%s\n' "$reach" | grep -qx 'escape.o'; then
  die "the reachable set still carries escape.o"
fi
printf 'verify-zig-entry: escape list defined by escape_zig.o; expander by escape_candidate.o: %s\n' \
  "$esc_list"

members=$(grep -c '^reachable.member ' "$record/metadata.txt" || true)
[ "$members" -gt 0 ] || die "metadata records no reachable archive member"
c_members=$(grep '^reachable.member ' "$record/metadata.txt" \
  | awk '{ print $2 }' | sort | paste -sd, -)
printf 'verify-zig-entry: %s reachable objects: %s\n' "$members" "$c_members"

# --- residual non-Zig closure ------------------------------------------------
# Every reachable member has a source row, and every source row beginning
# `Zigolean/ReleaseFast/Export/` is a Zig unit; the pinned Zig walk is Zig by
# its `.zig` name.  Any other row is C, and those must be exactly the two
# pinned members the committed fallback still needs.  The list is derived from
# the record's own `reachable.member.source` rows, never from a hardcoded set,
# so a C unit creeping back into the closure fails here.
src_rows=$(grep -c '^reachable.member.source ' "$record/metadata.txt" || true)
[ "$src_rows" -eq "$members" ] ||
  die "the metadata records $src_rows source rows for $members reachable members"
residual=$(awk '
  $1 == "reachable.member.source" {
    if ($3 ~ /^Zigolean\/ReleaseFast\/Export\//) next
    if ($3 ~ /\.zig$/) next
    print $2
  }' "$record/metadata.txt" | sort | paste -sd, -)
printf 'verify-zig-entry: residual non-Zig reachable members: %s\n' "$residual"
[ "$residual" = "escape_candidate.o,tape_native.o" ] ||
  die "the residual non-Zig closure is '$residual', want exactly 'escape_candidate.o,tape_native.o'"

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
