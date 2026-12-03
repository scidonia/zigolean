#!/usr/bin/env bash
# Check the pinned Lean-LLVM source, extract the four `pushRec` lines, and
# build the stock-Zig harness from the checked extraction.
#
#   bash differential/zig/build.sh
#
# The remote copy of the pinned checkout has no `.git`, so the `SHA256SUMS`
# content check plus the four-line hash bind the bytes instead of a commit
# lookup. No file under `source-verification/` is written.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
# shellcheck source=../../source-verification/pin.env
. "$root/source-verification/pin.env"

src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
walk=$src/$WALK_FILE

die() { printf 'differential/build: %s\n' "$*" >&2; exit 1; }

[ -d "$src" ] || die "pinned Lean-LLVM checkout not found at $src (set LEAN_LLVM_SRC)"
( cd "$src" && sha256sum --check --strict "$root/source-verification/SHA256SUMS" ) ||
  die "a pinned file hash does not match source-verification/SHA256SUMS"

mkdir -p "$here/generated"
body=$here/generated/pushrec_body.txt
sed -n "${PUSHREC_START},${PUSHREC_END}p" "$walk" > "$body"

lines=$(wc -l < "$body")
[ "$lines" -eq 4 ] || die "extracted $lines lines, want 4"
first=$(sed -n 1p "$body")
[ "$first" = 'inline fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {' ] ||
  die "the span does not start with the pinned pushRec declaration"
[ "$(sed -n 4p "$body")" = "}" ] || die "the span does not end at pushRec's closing brace"
got=$(sha256sum "$body" | cut -d' ' -f1)
[ "$got" = "$PUSHREC_SHA256" ] ||
  die "body sha256 is $got, pinned $PUSHREC_SHA256"

{
  printf '// Extracted from %s:%s-%s at %s (sha256 %s).\n' \
    "$WALK_FILE" "$PUSHREC_START" "$PUSHREC_END" "$LEAN_LLVM_COMMIT" "$PUSHREC_SHA256"
  printf '// The four lines below are the pinned body, unmodified.\n\n'
  cat "$body"
  printf '\n// Harness accessor: a single call into the pinned body.\n'
  printf 'pub fn harnessPushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {\n'
  printf '    pushRec(rec, count, tag, start, stop);\n}\n'
} > "$here/generated/pushrec_body.zig"

zig=${ZIG:-zig}
command -v "$zig" >/dev/null 2>&1 || die "Zig not found (set ZIG)"
mkdir -p "$here/out"
"$zig" build-exe "$here/harness.zig" \
  -target "$ZIG_TARGET" -mcpu="$ZIG_MCPU" -O "$ZIG_OPT" \
  -fPIC -fcompiler-rt -femit-bin="$here/out/diff_harness"
