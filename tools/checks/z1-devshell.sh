#!/usr/bin/env bash
# Behavior check for the Z1 build entry point.
#
# From a fresh copy of the checkout the scenario asserts that: the lock pins
# Lean-LLVM at dcfcb07 and Lean at 4.35.0; the dev shell reports Lean 4.35.0
# and Zig 0.17.1; the Lake package override maps LeanLLVM and mathlib to the
# same absolute store paths `pins` reports; the materialized LeanLLVM copy
# matches the archived source and carries no .git; and `lake build` exits 0
# with no fetch marker. Network is disabled with --offline and a dead proxy,
# so a fetch would fail rather than pass silently.
#
# Prints the probe observations on success. A failed assertion is reported on
# stderr with the captured Nix/probe output, and the exit status is nonzero.

set -u

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
tmp=$(mktemp -d)
nix_stderr=$(mktemp)
probe_stderr=$(mktemp)
trap 'rm -rf "$tmp" "$nix_stderr" "$probe_stderr"' EXIT

# Fresh copy: no .git (the flake source is this directory's files, not a Git
# index), and no build state that could mask the store-copy path.
tar --exclude=./.git --exclude=./.lake --exclude=./lake-packages \
    --exclude='./result*' -cf - -C "$root" . | tar -xf - -C "$tmp"
cd "$tmp"

probe_out=""

fail() {
  printf 'z1-devshell: FAIL: %s\n' "$*" >&2
  printf -- '--- nix stderr ---\n' >&2
  cat "$nix_stderr" >&2
  printf -- '--- probe stderr ---\n' >&2
  cat "$probe_stderr" >&2
  printf -- '--- probe output ---\n' >&2
  printf '%s\n' "${probe_out:-<empty>}" >&2
  exit 1
}

get() {
  printf '%s\n' "$probe_out" | sed -n "s/^${1}=//p" | head -n 1
}

expected_leanllvm_rev=dcfcb07491d200cde9179b59e044a0f49a3db722

# 1. The lock pins Lean-LLVM.
leanllvm_rev=$(nix eval --offline --raw .#pins.leanllvmRev 2>"$nix_stderr")
rev_status=$?
[ -n "$leanllvm_rev" ] || fail "pins.leanllvmRev is empty (nix eval status $rev_status)"
[ "$leanllvm_rev" = "$expected_leanllvm_rev" ] ||
  fail "pins.leanllvmRev=$leanllvm_rev, expected $expected_leanllvm_rev"

# Run the probe once, inside the pinned shell, with no network route.
probe_out=$(HTTPS_PROXY=http://127.0.0.1:9 HTTP_PROXY=http://127.0.0.1:9 \
  http_proxy=http://127.0.0.1:9 https_proxy=http://127.0.0.1:9 \
  GIT_TERMINAL_PROMPT=0 \
  nix develop --offline -c bash tools/checks/z1-probe.sh 2>"$probe_stderr")
probe_status=$?
[ "$probe_status" -eq 0 ] ||
  fail "nix develop --offline -c bash tools/checks/z1-probe.sh exited $probe_status"

# 2. The pinned Lean toolchain.
lean_version=$(nix eval --offline --raw .#pins.leanVersion 2>"$nix_stderr") ||
  fail "nix eval .#pins.leanVersion failed"
[ "$lean_version" = "4.35.0" ] || fail "pins.leanVersion=$lean_version, expected 4.35.0"
case "$(get lean_version)" in
  *4.35.0*) ;;
  *) fail "probe lean_version='$(get lean_version)' does not contain 4.35.0" ;;
esac
grep -q 'leanprover/lean4:v4.35.0' lean-toolchain ||
  fail "lean-toolchain does not pin leanprover/lean4:v4.35.0"

# 3. The pinned Zig compiler.
zig_version=$(nix eval --offline --raw .#pins.zigVersion 2>"$nix_stderr") ||
  fail "nix eval .#pins.zigVersion failed"
[ "$zig_version" = "0.17.1" ] || fail "pins.zigVersion=$zig_version, expected 0.17.1"
[ "$(get zig_version)" = "0.17.1" ] ||
  fail "probe zig_version='$(get zig_version)', expected 0.17.1"

# 4. The package override maps LeanLLVM and mathlib to the pinned store paths.
# Both sides are asserted non-empty and under /nix/store/ before the equality,
# so two missing sides cannot satisfy the relation.
pins_leanllvm_src=$(nix eval --offline --raw .#pins.leanllvmSrc 2>"$nix_stderr") ||
  fail "nix eval .#pins.leanllvmSrc failed"
pkg_leanllvm_dir=$(get pkg_LeanLLVM_dir)
[ -n "$pins_leanllvm_src" ] || fail "pins.leanllvmSrc is empty"
[ -n "$pkg_leanllvm_dir" ] || fail "pkg_LeanLLVM_dir is empty"
case "$pins_leanllvm_src" in /nix/store/*) ;; *) fail "pins.leanllvmSrc='$pins_leanllvm_src' is not a /nix/store path" ;; esac
case "$pkg_leanllvm_dir" in /nix/store/*) ;; *) fail "pkg_LeanLLVM_dir='$pkg_leanllvm_dir' is not a /nix/store path" ;; esac
[ "$pkg_leanllvm_dir" = "$pins_leanllvm_src" ] ||
  fail "pkg_LeanLLVM_dir='$pkg_leanllvm_dir' != pins.leanllvmSrc='$pins_leanllvm_src'"

pins_mathlib_src=$(nix eval --offline --raw .#pins.mathlibSrc 2>"$nix_stderr") ||
  fail "nix eval .#pins.mathlibSrc failed"
pkg_mathlib_dir=$(get pkg_mathlib_dir)
[ -n "$pins_mathlib_src" ] || fail "pins.mathlibSrc is empty"
[ -n "$pkg_mathlib_dir" ] || fail "pkg_mathlib_dir is empty"
case "$pins_mathlib_src" in /nix/store/*) ;; *) fail "pins.mathlibSrc='$pins_mathlib_src' is not a /nix/store path" ;; esac
case "$pkg_mathlib_dir" in /nix/store/*) ;; *) fail "pkg_mathlib_dir='$pkg_mathlib_dir' is not a /nix/store path" ;; esac
[ "$pkg_mathlib_dir" = "$pins_mathlib_src" ] ||
  fail "pkg_mathlib_dir='$pkg_mathlib_dir' != pins.mathlibSrc='$pins_mathlib_src'"

[ -z "$(get pkg_missing)" ] || fail "packages override names missing directories: $(get pkg_missing)"
[ -z "$(get pkg_not_store)" ] || fail "packages override names non-store directories: $(get pkg_not_store)"

# 5. The materialized LeanLLVM copy is the archived source, byte for byte at
# the lakefile, even though it was never fetched.
src_sha=$(get pkg_LeanLLVM_src_sha)
copy_sha=$(get pkg_LeanLLVM_copy_sha)
[ -n "$src_sha" ] || fail "pkg_LeanLLVM_src_sha is empty"
[ -n "$copy_sha" ] || fail "pkg_LeanLLVM_copy_sha is empty"
[ "$src_sha" = "$copy_sha" ] ||
  fail "materialized LeanLLVM lakefile sha $copy_sha != archived source sha $src_sha"

# 6. Nothing was cloned under .lake/packages.
[ "$(get git_dir_count)" = "0" ] ||
  fail "git_dir_count=$(get git_dir_count), expected 0 under .lake/packages"

# 7. The build succeeds without a fetch.
[ "$(get lake_build_status)" = "0" ] ||
  fail "lake_build_status=$(get lake_build_status), expected 0"
[ "$(get fetch_marker_count)" = "0" ] ||
  fail "fetch_marker_count=$(get fetch_marker_count), expected 0"

printf '%s\n' "$probe_out"
