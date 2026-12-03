#!/usr/bin/env bash
# Reproduce the S1 pin: check the external source, regenerate the harness body
# from it, build the harness with the pinned compiler and run its checks.
#
#   bash source-verification/verify.sh
#
# LEAN_LLVM_SRC overrides the pinned checkout (default in pin.env); ZIG
# overrides the compiler.  Exit 0 means every recorded hash matched, the
# extracted body hash matched, the harness passed and all three mismatch
# controls fired.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
# shellcheck source=pin.env
. "$here/pin.env"

src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
zig=${ZIG:-$ZIG_DEFAULT}
out=$here/harness/out

die() { printf 'verify: %s\n' "$*" >&2; exit 1; }

[ -x "$zig" ] || die "pinned Zig not executable at $zig (set ZIG)"
got_version=$("$zig" version) || die "zig version failed"
[ "$got_version" = "$ZIG_VERSION" ] ||
  die "zig version is $got_version, pinned $ZIG_VERSION"

bash "$here/harness/generate.sh"

rm -rf "$out"
mkdir -p "$out"

"$zig" build-exe "$here/harness/main.zig" \
  -target "$ZIG_TARGET" -mcpu="$ZIG_MCPU" -O "$ZIG_OPT" \
  -fPIC -fcompiler-rt -femit-bin="$out/pushrec_harness" ||
  die "harness build failed"

"$out/pushrec_harness" > "$out/run.txt" 2>&1 ||
  { cat "$out/run.txt" >&2; die "harness run failed"; }
cat "$out/run.txt"

grep -qx 'OK 7 cases, 3 controls' "$out/run.txt" ||
  die "harness did not report the expected case count"
grep -q '^control word: caught open-object' "$out/run.txt" ||
  die "changed-expected-word control did not fire"
grep -q '^control frame: caught comma' "$out/run.txt" ||
  die "changed-frame-byte control did not fire"
grep -q '^control canary: caught comma' "$out/run.txt" ||
  die "changed-canary-word control did not fire"


# The record must carry every manifest hash and the pin commit, must be ASCII,
# and must state that no proof or differential run is claimed.
grep -q "$LEAN_LLVM_COMMIT" "$here/pin.md" || die "pin.md does not name the pinned commit"
while read -r hash rel; do
  [ -n "$hash" ] || continue
  grep -F "$hash" "$here/pin.md" | grep -qF "$rel" || die "pin.md does not pair $hash with $rel"
done < "$here/SHA256SUMS"
LC_ALL=C grep -q '[^[:print:][:space:]]' "$here/pin.md" && die "pin.md is not ASCII"
grep -q 'No proof and no differential run is claimed here.' "$here/pin.md" ||
  die "pin.md does not state the no-claim limit"

printf 'verify: pin reproduced at %s\n' "$LEAN_LLVM_COMMIT"
