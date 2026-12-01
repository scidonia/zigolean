#!/usr/bin/env bash
# Reference comparison harness: runs the Lean interpreter and the pinned
# stock-Zig driver over the admitted fixtures and shared input classes, diffs
# their tables, and checks the closed rejection tags.
#
# Run from anywhere; paths resolve from this script's repository.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$root"

export LC_ALL=C

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# 1. Pinned stock-Zig release and target.
version="$(nix develop --offline -c zig version)"
version="${version//$'\r'/}"
version="${version//$'\n'/}"
echo "zig version: $version"
if [[ "$version" != "0.17.1" ]]; then
  echo "expected zig 0.17.1, found $version" >&2
  exit 1
fi
target="x86_64-linux-gnu"
echo "zig target: $target"

# 2. The stock kernels are the admitted fixtures with `pub` on the
#    declaration line, and nothing else.
fixtures=()
for path in tests/fixtures/compare/*.zig; do
  if [[ ! -e "$path" ]]; then
    echo "no compare fixtures found" >&2
    exit 1
  fi
  stem="$(basename "$path" .zig)"
  fixtures+=("$stem")
  if ! diff -u <(sed 's/^fn /pub fn /' "$path") "examples/zig/kernels/$stem.zig"; then
    echo "kernel does not match fixture for $stem" >&2
    exit 1
  fi
done
echo "kernel sync: ${#fixtures[@]} fixtures"

# 3. Build the Lean library.
nix develop --offline -c lake build

# 4. Build the stock driver, with every Zig cache inside the temporary dir.
nix develop --offline -c env \
  ZIG_LOCAL_CACHE_DIR="$tmp/zig-cache" \
  ZIG_GLOBAL_CACHE_DIR="$tmp/zig-global" \
  zig build-exe examples/zig/driver.zig \
    -target "$target" \
    --cache-dir "$tmp/zig-cache" \
    -femit-bin="$tmp/z7-driver"

# 5. Run both sides.
nix develop --offline -c lake env lean --run tests/drivers/CompareMain.lean \
  > "$tmp/lean.all"
grep -v $'^reject\t' "$tmp/lean.all" > "$tmp/lean.compare" || true
grep $'^reject\t' "$tmp/lean.all" > "$tmp/reject.actual" || true

: > "$tmp/stock.compare"
for stem in "${fixtures[@]}"; do
  "$tmp/z7-driver" "$stem" >> "$tmp/stock.compare"
done

sort -o "$tmp/lean.sorted" "$tmp/lean.compare"
sort -o "$tmp/stock.sorted" "$tmp/stock.compare"

# 6. Expected rejection lines, built from the closed tag table.
awk -F'\t' '{ printf "reject\t%s\t%s\t%s\n", $1, $2, $3 }' \
  tests/fixtures/reject/expected.tsv > "$tmp/reject.expected"
sort -o "$tmp/reject.expected" "$tmp/reject.expected"

rows="$(wc -l < "$tmp/lean.sorted" | tr -d ' ')"
rejections="$(wc -l < "$tmp/reject.actual" | tr -d ' ')"
classes="$(grep -c . tests/fixtures/inputs.tsv || true)"
expected_rejections="$(wc -l < "$tmp/reject.expected" | tr -d ' ')"

echo
echo "LEAN INTERPRETER"
cat "$tmp/lean.sorted"
echo
echo "STOCK ZIG"
cat "$tmp/stock.sorted"
echo
echo "REJECTIONS"
cat "$tmp/reject.actual"

status=0

echo
if diff -u "$tmp/lean.sorted" "$tmp/stock.sorted"; then
  echo "compare tables agree"
else
  echo "compare tables differ" >&2
  status=1
fi

if diff -u "$tmp/reject.expected" "$tmp/reject.actual"; then
  echo "rejection tags agree"
else
  echo "rejection tags differ" >&2
  status=1
fi

# 7. Planned inventory: 3 fixtures x 4 classes and 5 rejection cases.
if [[ "${#fixtures[@]}" -ne 3 || "$classes" -ne 4 || "$expected_rejections" -ne 5 ]]; then
  echo "unexpected inventory: fixtures=${#fixtures[@]} classes=$classes rejections=$expected_rejections" >&2
  status=1
fi
if [[ "$rows" -ne 12 || "$rejections" -ne 5 ]]; then
  echo "unexpected result counts: rows=$rows rejections=$rejections" >&2
  status=1
fi

echo
echo "fixture/class rows: $rows"
echo "rejection cases: $rejections"

exit "$status"
