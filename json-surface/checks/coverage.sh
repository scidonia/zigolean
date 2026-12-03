#!/usr/bin/env bash
# Report, per counted construct, whether the JSON fragment covers it.
#
# Usage:
#   json-surface/checks/coverage.sh                 # pinned kernel
#   json-surface/checks/coverage.sh <source>        # one file or directory
#   json-surface/checks/coverage.sh --kernel <dir>  # verify and scan a kernel tree
#
# The pinned kernel is vendored under json-surface/checks/kernel/: the three
# files are byte-identical copies from Lean-LLVM
# beb66c7ed5d7a5254e42573ef23a3dff3fef350b, kernel/json/zig/, and
# kernel/SHA256SUMS is transcribed from the pinned table in
# json-surface/spec/zig-surface-json.md, not generated from the copies.
#
# Prints three sections: ## files, ## constructs (the 47 census rows in
# scan.sh order), and ## coverage (one line per row, then one line per
# designated and uncovered occurrence, then the summary).
#
# Top-level items are parsed independently, and within one item parse is
# first-error. A designated item is a deliberate refusal, not a failure; an
# item rejected for another reason is uncovered and its 31-rows are
# unresolved. The census still counts all 47 rows across the whole source.
#
# Limit: because each item is parsed until its first rejection, a designated
# rejection can mask a later non-designated construct in that same item. The
# check does not claim to enumerate every uncovered construct; it reports the
# first rejection per top-level item. Cross-item masking is closed by parsing
# every top-level item. Closing the within-item case needs a resumable or
# multi-error parse in Zigolean/JsonSurface/Syntax/Parser.lean, which is future
# L2 work, not a change to this check.
#
# Exit status:
#   0  covered: no uncovered item and no unresolved row
#   1  not covered: an uncovered item or an unresolved row
#   2  usage or environment error
#   3  pinned-kernel hash mismatch
#   4  census divergence (scan.sh, expected-census.txt, or the driver differ)
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$root" || { echo "error: cannot enter repository root" >&2; exit 2; }

kernel_dir="json-surface/checks/kernel"
expected="json-surface/checks/expected-census.txt"
scan="json-surface/scan.sh"
driver="Zigolean/JsonSurface/Coverage/Driver.lean"

tmp="$(mktemp -d)" || { echo "error: cannot create a temporary directory" >&2; exit 2; }
trap 'rm -rf "$tmp"' EXIT

usage() {
  echo "usage: $0 [<source> | --kernel <dir>]" >&2
  exit 2
}

# Verify a kernel tree's manifest. Returns 0 when every file matches, 1 on a
# mismatch (naming the file and both digests), 2 when the manifest is missing.
verify_manifest() {
  local kdir=$1
  local manifest="$kdir/SHA256SUMS"
  if [ ! -f "$manifest" ]; then
    echo "error: missing manifest: $manifest" >&2
    return 2
  fi
  local status=0
  local expected_hash rel actual
  while read -r expected_hash rel _; do
    case "$expected_hash" in
      ''|'#'*) continue ;;
    esac
    [ -n "$rel" ] || continue
    if [ ! -f "$kdir/$rel" ]; then
      echo "hash mismatch $kdir/$rel expected $expected_hash got missing" >&2
      status=1
      continue
    fi
    actual="$(sha256sum "$kdir/$rel" | cut -d' ' -f1)"
    if [ "$actual" != "$expected_hash" ]; then
      echo "hash mismatch $kdir/$rel expected $expected_hash got $actual" >&2
      status=1
    fi
  done <"$manifest"
  return "$status"
}

build_library() {
  if ! nix develop --offline -c lake build >"$tmp/build.log" 2>&1; then
    echo "error: lake build failed" >&2
    cat "$tmp/build.log" >&2
    return 1
  fi
  return 0
}

# Run the driver as a separate process: its stdout and stderr are captured
# inside the dev shell, so the capture is the Lean process's own. The dev
# shell's own stderr (a flake-evaluation warning, say) goes to `nix.err` and
# is reported only when the run fails, so a successful check keeps its stderr
# empty.
run_driver() {
  local display=$1
  local scan_root=$2
  nix develop --offline -c bash -c \
    'lake env lean --run Zigolean/JsonSurface/Coverage/Driver.lean "$1" "$2" >"$3" 2>"$4"' \
    bash "$display" "$scan_root" "$tmp/driver.out" "$tmp/driver.err" \
    2>"$tmp/nix.err"
}

# Report a driver run and exit with its status. The driver itself exits 0 or
# 1; anything else, or output on its stderr, is an environment error.
finish_driver() {
  local status=$1
  if [ -s "$tmp/driver.err" ]; then
    echo "error: driver wrote to stderr" >&2
    cat "$tmp/driver.err" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi
  if ! grep -q '^## files$' "$tmp/driver.out"; then
    echo "error: driver produced no report" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi
  if [ "$status" -ne 0 ] && [ "$status" -ne 1 ]; then
    echo "error: driver exited $status" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi
  cat "$tmp/driver.out"
  exit "$status"
}

require_pinned_inputs() {
  if [ ! -f "$scan" ]; then
    echo "error: missing $scan" >&2
    exit 2
  fi
  if [ ! -f "$expected" ]; then
    echo "error: missing $expected" >&2
    exit 2
  fi
}

pinned_mode() {
  require_pinned_inputs
  verify_manifest "$kernel_dir"
  local verified=$?
  if [ "$verified" -eq 2 ]; then
    exit 2
  elif [ "$verified" -ne 0 ]; then
    exit 3
  fi

  if ! (cd json-surface/checks && bash ../scan.sh kernel/json/zig) \
      >"$tmp/scan.out" 2>"$tmp/scan.err"; then
    echo "error: scan.sh failed" >&2
    cat "$tmp/scan.err" >&2
    exit 2
  fi
  if ! diff -u "$expected" "$tmp/scan.out" >"$tmp/scan.diff" 2>&1; then
    echo "census divergence: scan.sh does not match $expected" >&2
    cat "$tmp/scan.diff" >&2
    exit 4
  fi

  build_library || exit 2
  run_driver "kernel/json/zig" "json-surface/checks/kernel/json/zig"
  local status=$?
  if [ -s "$tmp/driver.err" ]; then
    echo "error: driver wrote to stderr" >&2
    cat "$tmp/driver.err" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi
  if ! grep -q '^## files$' "$tmp/driver.out"; then
    echo "error: driver produced no report" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi
  if [ "$status" -ne 0 ] && [ "$status" -ne 1 ]; then
    echo "error: driver exited $status" >&2
    if [ -s "$tmp/nix.err" ]; then cat "$tmp/nix.err" >&2; fi
    exit 2
  fi

  # The driver's `## files` + `## constructs` prefix must be byte-identical
  # to the L1 block and to the scan.sh output. A blank line is not printed
  # before `## coverage`, so the prefix ends after the last construct row.
  awk '/^## coverage$/{exit} {print}' "$tmp/driver.out" >"$tmp/driver.prefix"
  if ! diff -u "$expected" "$tmp/driver.prefix" >"$tmp/driver.diff" 2>&1; then
    echo "census divergence: driver prefix does not match $expected" >&2
    cat "$tmp/driver.diff" >&2
    exit 4
  fi
  if ! diff -u "$tmp/scan.out" "$tmp/driver.prefix" >"$tmp/prefix.diff" 2>&1; then
    echo "census divergence: driver prefix does not match scan.sh" >&2
    cat "$tmp/prefix.diff" >&2
    exit 4
  fi

  cat "$tmp/driver.out"
  exit "$status"
}

source_mode() {
  local src=$1
  if [ ! -e "$src" ]; then
    echo "error: no such file or directory: $src" >&2
    exit 2
  fi
  build_library || exit 2
  run_driver "$src" "$src"
  local status=$?
  finish_driver "$status"
}

kernel_mode() {
  local kdir=$1
  if [ ! -d "$kdir" ]; then
    echo "error: not a directory: $kdir" >&2
    exit 2
  fi
  verify_manifest "$kdir"
  local verified=$?
  if [ "$verified" -eq 2 ]; then
    exit 2
  elif [ "$verified" -ne 0 ]; then
    exit 3
  fi
  if [ ! -d "$kdir/json/zig" ]; then
    echo "error: missing $kdir/json/zig" >&2
    exit 2
  fi
  build_library || exit 2
  run_driver "$kdir/json/zig" "$kdir/json/zig"
  local status=$?
  finish_driver "$status"
}

case "$#" in
  0) pinned_mode ;;
  1)
    case "$1" in
      --kernel) usage ;;
      *) source_mode "$1" ;;
    esac
    ;;
  2)
    if [ "$1" = "--kernel" ]; then
      kernel_mode "$2"
    else
      usage
    fi
    ;;
  *) usage ;;
esac
