#!/usr/bin/env bash
# Check of the documented comparison command: the Lean interpreter and the
# pinned stock-Zig driver agree on every admitted fixture and input class,
# unsupported and ill-typed programs are reported with the closed tags, and
# changing one kernel constant makes the stock table differ from the Lean
# table in exactly the rows that constant drives.
#
# Run from the repository root:
#
#   bash tests/checks/z7-compare.sh
#
# The check prints the harness output, then one result line per assertion.
# It exits zero only when every assertion holds.
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$root"

export LC_ALL=C

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

details="$tmp/details"
: > "$details"

failures=0
results=()

report_ok() { results+=("$1: ok"); }
report_fail() {
  results+=("$1: FAIL: $2")
  failures=$((failures + 1))
}
detail() { printf '%s\n' "$*" >> "$details"; }

line_count() { awk 'END { print NR }' "$1"; }
whole_line_count() { grep -Fxc -- "$2" "$1" || true; }

# The comparison table both sides must produce, in sorted order. The table is
# written out here rather than read from the fixtures or from a rerun of the
# stock driver, so the assertion is independent of the sources it checks.
pinned_compare() {
  printf '%s\n' \
    $'countNonzero\tall-nonzero\tret=8\tp0=255,255,255,255,255,255,255,255' \
    $'countNonzero\tall-zero\tret=0\tp0=0,0,0,0,0,0,0,0' \
    $'countNonzero\tempty\tret=0\tp0=' \
    $'countNonzero\tmixed\tret=4\tp0=0,255,0,7,255,0,1,0' \
    $'incrementBytes\tall-nonzero\tret=8\tp0=0,0,0,0,0,0,0,0' \
    $'incrementBytes\tall-zero\tret=8\tp0=1,1,1,1,1,1,1,1' \
    $'incrementBytes\tempty\tret=0\tp0=' \
    $'incrementBytes\tmixed\tret=8\tp0=1,0,1,8,0,1,2,1' \
    $'packNonzero\tall-nonzero\tret=8\tp0=255,255,255,255,255,255,255,255\tp1=255,255,255,255,255,255,255,255' \
    $'packNonzero\tall-zero\tret=0\tp0=0,0,0,0,0,0,0,0\tp1=0,0,0,0,0,0,0,0' \
    $'packNonzero\tempty\tret=0\tp0=\tp1=' \
    $'packNonzero\tmixed\tret=4\tp0=0,255,0,7,255,0,1,0\tp1=255,7,255,1,255,0,1,0'
}

# The rejection lines the driver must report, in sorted order.
pinned_rejections() {
  printf '%s\n' \
    $'reject\tassign-const\telab\timmutableWrite:x' \
    $'reject\treadonly-store\telab\treadonlyStore' \
    $'reject\tunsupported-multiply\tparse\tunsupportedOperator:*' \
    $'reject\tunsupported-pub\tparse\tunsupportedKeyword:pub' \
    $'reject\tunsupported-string\tparse\tunsupportedLiteral:string'
}

# Every file under the comparison tree, listed with its digest. The slice is
# untracked, so a sorted digest listing is the instrument that can see a
# content or file-set change.
tree_digest() {
  ( cd "$root" && find tests examples/zig -type f | LC_ALL=C sort | xargs sha256sum )
}

digest_before="$(tree_digest)"

# The documented harness runs once and succeeds.
harness_out="$tmp/harness.stdout"
harness_err="$tmp/harness.stderr"
if bash tests/checks/z7-harness.sh > "$harness_out" 2> "$harness_err"; then
  report_ok "harness-exit"
else
  harness_status=$?
  report_fail "harness-exit" "exit $harness_status"
  detail "harness exit status: $harness_status"
fi

# The pinned release, target and kernel-sync lines, each exactly once.
pins_problems=()
for line in \
    'zig version: 0.17.1' \
    'zig target: x86_64-linux-gnu' \
    'kernel sync: 3 fixtures'
do
  n="$(whole_line_count "$harness_out" "$line")"
  if [ "$n" -ne 1 ]; then
    pins_problems+=("line '$line' occurs $n times")
  fi
done
if [ "${#pins_problems[@]}" -eq 0 ]; then
  report_ok "pins"
else
  report_fail "pins" "${pins_problems[*]}"
  for p in "${pins_problems[@]}"; do detail "pins: $p"; done
fi

# Extract the three reported blocks by exact marker lines. Blank lines are
# dropped, so a stray blank row shows up as a wrong row count.
awk -v start='LEAN INTERPRETER' -v stop='STOCK ZIG' '
  $0 == start { inside = 1; next }
  $0 == stop  { inside = 0 }
  inside && length($0) > 0 { print }
' "$harness_out" > "$tmp/lean.rows"

awk -v start='STOCK ZIG' -v stop='REJECTIONS' '
  $0 == start { inside = 1; next }
  $0 == stop  { inside = 0 }
  inside && length($0) > 0 { print }
' "$harness_out" > "$tmp/stock.rows"

awk -v start='REJECTIONS' '
  $0 == start { inside = 1; next }
  inside && index($0, "reject\t") == 1 { print }
' "$harness_out" > "$tmp/reject.rows"

# Marker and row shape.
shape_problems=()
for marker in 'LEAN INTERPRETER' 'STOCK ZIG' 'REJECTIONS'; do
  n="$(whole_line_count "$harness_out" "$marker")"
  if [ "$n" -ne 1 ]; then
    shape_problems+=("marker '$marker' occurs $n times")
  fi
done
lean_rows="$(line_count "$tmp/lean.rows")"
stock_rows="$(line_count "$tmp/stock.rows")"
reject_rows="$(line_count "$tmp/reject.rows")"
if [ "$lean_rows" -ne 12 ]; then
  shape_problems+=("LEAN INTERPRETER block has $lean_rows rows, expected 12")
fi
if [ "$stock_rows" -ne 12 ]; then
  shape_problems+=("STOCK ZIG block has $stock_rows rows, expected 12")
fi
if [ "$reject_rows" -ne 5 ]; then
  shape_problems+=("rejection block has $reject_rows rows, expected 5")
fi
if [ "${#shape_problems[@]}" -eq 0 ]; then
  report_ok "table-shape"
else
  report_fail "table-shape" "${shape_problems[*]}"
  for p in "${shape_problems[@]}"; do detail "table-shape: $p"; done
fi

pinned_compare | LC_ALL=C sort > "$tmp/pinned.compare"
LC_ALL=C sort "$tmp/lean.rows" > "$tmp/lean.sorted"
LC_ALL=C sort "$tmp/stock.rows" > "$tmp/stock.sorted"

# The Lean block matches the pinned table byte for byte.
if diff -u "$tmp/pinned.compare" "$tmp/lean.sorted" >> "$details"; then
  report_ok "lean-rows"
else
  report_fail "lean-rows" "Lean table differs from the pinned twelve rows"
fi

# The stock-Zig block matches the same table byte for byte.
if diff -u "$tmp/pinned.compare" "$tmp/stock.sorted" >> "$details"; then
  report_ok "stock-rows"
else
  report_fail "stock-rows" "stock-Zig table differs from the pinned twelve rows"
fi

pinned_rejections | LC_ALL=C sort > "$tmp/pinned.rejections"
LC_ALL=C sort "$tmp/reject.rows" > "$tmp/reject.sorted"

# The five rejection lines match the pinned tags byte for byte.
if diff -u "$tmp/pinned.rejections" "$tmp/reject.sorted" >> "$details"; then
  report_ok "rejection-tags"
else
  report_fail "rejection-tags" "rejection tags differ from the pinned five lines"
fi

# The harness's own verdict and count lines, each exactly once.
verdict_problems=()
for line in \
    'compare tables agree' \
    'rejection tags agree' \
    'fixture/class rows: 12' \
    'rejection cases: 5'
do
  n="$(whole_line_count "$harness_out" "$line")"
  if [ "$n" -ne 1 ]; then
    verdict_problems+=("line '$line' occurs $n times")
  fi
done
if [ "${#verdict_problems[@]}" -eq 0 ]; then
  report_ok "harness-verdict"
else
  report_fail "harness-verdict" "${verdict_problems[*]}"
  for p in "${verdict_problems[@]}"; do detail "harness-verdict: $p"; done
fi

# A stock driver built from a copy with one kernel constant changed. The
# copy is otherwise identical, it builds through the same route as the
# harness, and it reports the same twelve rows.
div="$tmp/divergent"
mkdir -p "$div"
cp examples/zig/driver.zig "$div/driver.zig"
cp -R examples/zig/kernels "$div/kernels"

div_problems=()
note_div() { div_problems+=("$1"); }

for rel in driver.zig kernels/packNonzero.zig kernels/countNonzero.zig; do
  if ! cmp -s "examples/zig/$rel" "$div/$rel"; then
    note_div "copy of $rel differs from the tracked file"
  fi
done

tracked_kernel="examples/zig/kernels/incrementBytes.zig"
copy_kernel="$div/kernels/incrementBytes.zig"

# The one-line substitution: the wrapping addend becomes 2.
sed -i 's/+% 1;/+% 2;/' "$copy_kernel"

fixed_count() { grep -Fc -- "$1" "$2" || true; }

if [ "$(fixed_count '+% 2;' "$copy_kernel")" -ne 1 ]; then
  note_div "copy does not contain exactly one '+% 2;'"
fi
if [ "$(fixed_count '+% 1;' "$copy_kernel")" -ne 0 ]; then
  note_div "copy still contains '+% 1;'"
fi
if [ "$(fixed_count '+% 1;' "$tracked_kernel")" -ne 1 ]; then
  note_div "tracked kernel does not contain exactly one '+% 1;'"
fi
if [ "$(fixed_count '+% 2;' "$tracked_kernel")" -ne 0 ]; then
  note_div "tracked kernel contains '+% 2;'"
fi

expected_removed=$'        dst[i] = dst[i] +% 1;'
expected_added=$'        dst[i] = dst[i] +% 2;'

kernel_diff="$(diff "$tracked_kernel" "$copy_kernel")"
removed="$(printf '%s\n' "$kernel_diff" | grep -c '^< ' || true)"
added="$(printf '%s\n' "$kernel_diff" | grep -c '^> ' || true)"
if [ "$removed" -ne 1 ] || [ "$added" -ne 1 ]; then
  note_div "kernel diff removes $removed and adds $added lines, expected 1 and 1"
else
  removed_line="$(printf '%s\n' "$kernel_diff" | sed -n 's/^< //p')"
  added_line="$(printf '%s\n' "$kernel_diff" | sed -n 's/^> //p')"
  if [ "$removed_line" != "$expected_removed" ] || [ "$added_line" != "$expected_added" ]; then
    note_div "kernel diff is not the one-line substitution"
  fi
fi

if nix develop --offline -c env \
    ZIG_LOCAL_CACHE_DIR="$tmp/zig-local" \
    ZIG_GLOBAL_CACHE_DIR="$tmp/zig-global" \
    zig build-exe "$div/driver.zig" \
      -target x86_64-linux-gnu \
      --cache-dir "$tmp/zig-cache" \
      -femit-bin="$div/z7-driver" \
    > "$tmp/div-build.out" 2> "$tmp/div-build.err"
then
  :
else
  div_build_status=$?
  note_div "divergent build exited $div_build_status"
  sed 's/^/  /' "$tmp/div-build.err" >> "$details"
fi

divergent_rows="$tmp/divergent.rows"
: > "$divergent_rows"
run_status_problems=0
for stem in packNonzero countNonzero incrementBytes; do
  if ! "$div/z7-driver" "$stem" >> "$divergent_rows" 2> "$tmp/div-run.err"; then
    run_status_problems=$((run_status_problems + 1))
    note_div "divergent run for $stem failed"
    sed 's/^/  /' "$tmp/div-run.err" >> "$details"
  fi
done
if [ "$run_status_problems" -ne 0 ]; then
  note_div "$run_status_problems diverting runs made no usable output"
fi

divergent_nonempty="$(grep -c . "$divergent_rows" || true)"
if [ "$divergent_nonempty" -ne 12 ]; then
  note_div "divergent table has $divergent_nonempty non-empty lines, expected 12"
fi

if [ "${#div_problems[@]}" -eq 0 ]; then
  report_ok "divergence-double"
else
  report_fail "divergence-double" "${div_problems[*]}"
  for p in "${div_problems[@]}"; do detail "divergence-double: $p"; done
fi

# The divergent table differs from the Lean block in exactly the rows the
# changed constant drives, and in nothing else.
LC_ALL=C sort "$divergent_rows" > "$tmp/divergent.sorted"

printf '%s\n' \
  $'incrementBytes\tall-nonzero\tret=8\tp0=0,0,0,0,0,0,0,0' \
  $'incrementBytes\tall-zero\tret=8\tp0=1,1,1,1,1,1,1,1' \
  $'incrementBytes\tmixed\tret=8\tp0=1,0,1,8,0,1,2,1' \
  | LC_ALL=C sort > "$tmp/only-lean.expected"

printf '%s\n' \
  $'incrementBytes\tall-nonzero\tret=8\tp0=1,1,1,1,1,1,1,1' \
  $'incrementBytes\tall-zero\tret=8\tp0=2,2,2,2,2,2,2,2' \
  $'incrementBytes\tmixed\tret=8\tp0=2,1,2,9,1,2,3,2' \
  | LC_ALL=C sort > "$tmp/only-divergent.expected"

comm -23 "$tmp/lean.sorted" "$tmp/divergent.sorted" > "$tmp/only-lean.actual"
comm -13 "$tmp/lean.sorted" "$tmp/divergent.sorted" > "$tmp/only-divergent.actual"

diff_problems=0
if ! diff -u "$tmp/only-lean.expected" \
       "$tmp/only-lean.actual" >> "$details"; then
  diff_problems=1
fi
if ! diff -u "$tmp/only-divergent.expected" \
       "$tmp/only-divergent.actual" >> "$details"; then
  diff_problems=1
fi
if [ "$diff_problems" -eq 0 ]; then
  report_ok "divergence-difference"
else
  report_fail "divergence-difference" \
    "the tables differ outside the three rows the changed constant drives"
fi

# The comparison tree is byte-identical to its state before the run.
digest_after="$(tree_digest)"
if [ "$digest_before" = "$digest_after" ]; then
  report_ok "tree-unchanged"
else
  printf '%s\n' "$digest_before" > "$tmp/digest.before"
  printf '%s\n' "$digest_after" > "$tmp/digest.after"
  report_fail "tree-unchanged" "files under tests/ or examples/zig/ changed"
  diff -u "$tmp/digest.before" "$tmp/digest.after" >> "$details"
fi

# Report: the harness output is the evidence of the documented command, so it
# is printed unchanged when everything held; failing runs print the captured
# streams and the diffs first, then the same result lines.
if [ "$failures" -eq 0 ]; then
  cat "$harness_out"
  printf '\n'
  printf '%s\n' "${results[@]}"
  echo "all 10 checks passed"
  exit 0
fi

echo "harness stdout:"
cat "$harness_out"
echo "harness stderr:"
cat "$harness_err"
echo "details:"
cat "$details"
echo
printf '%s\n' "${results[@]}"
echo "failed: $failures of 10 checks"
exit 1
