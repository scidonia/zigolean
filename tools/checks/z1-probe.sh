#!/usr/bin/env bash
# Observation probe for tools/checks/z1-devshell.sh. Runs inside the dev shell
# and prints one key=value line per observation; it does not assert anything.

set -u

packages_file=${ZIGOLEAN_LAKE_PACKAGES:-}
leanllvm_src=${ZIGOLEAN_LEANLLVM_SRC:-}

log=$(mktemp)
trap 'rm -f "$log"' EXIT

lean_version=$(lean --version | head -n 1)
zig_version=$(zig version)

lake build >"$log" 2>&1
lake_build_status=$?

fetch_marker_count=$(grep -c -E 'Cloning|Fetching|Downloading|fatal: unable to access' "$log" || true)

pkg_dir() {
  jq -r --arg name "$1" '.packages[] | select(.name == $name) | .dir' "$packages_file" 2>/dev/null
}

pkg_LeanLLVM_dir=$(pkg_dir LeanLLVM)
pkg_mathlib_dir=$(pkg_dir mathlib)

pkg_missing=""
pkg_not_store=""
if [ -n "$packages_file" ] && [ -f "$packages_file" ]; then
  while IFS= read -r dir; do
    [ -n "$dir" ] || continue
    [ -d "$dir" ] || pkg_missing="${pkg_missing:+$pkg_missing }$dir"
    case "$dir" in
      /nix/store/*) ;;
      *) pkg_not_store="${pkg_not_store:+$pkg_not_store }$dir" ;;
    esac
  done < <(jq -r '.packages[] | .dir' "$packages_file")
fi

git_dir_count=0
if [ -d .lake/packages ]; then
  git_dir_count=$(find .lake/packages -name .git | wc -l)
fi

sha_of() {
  if [ -f "$1" ]; then
    sha256sum "$1" | cut -d' ' -f1
  fi
}

pkg_LeanLLVM_src_sha=$(sha_of "$leanllvm_src/lakefile.toml")
pkg_LeanLLVM_copy_sha=$(sha_of .lake/packages/LeanLLVM/lakefile.toml)

printf 'lean_version=%s\n' "$lean_version"
printf 'zig_version=%s\n' "$zig_version"
printf 'packages_file=%s\n' "$packages_file"
printf 'pkg_LeanLLVM_dir=%s\n' "$pkg_LeanLLVM_dir"
printf 'pkg_mathlib_dir=%s\n' "$pkg_mathlib_dir"
printf 'pkg_missing=%s\n' "$pkg_missing"
printf 'pkg_not_store=%s\n' "$pkg_not_store"
printf 'git_dir_count=%s\n' "$git_dir_count"
printf 'pkg_LeanLLVM_src_sha=%s\n' "$pkg_LeanLLVM_src_sha"
printf 'pkg_LeanLLVM_copy_sha=%s\n' "$pkg_LeanLLVM_copy_sha"
printf 'lake_build_status=%s\n' "$lake_build_status"
printf 'fetch_marker_count=%s\n' "$fetch_marker_count"

if [ "$lake_build_status" -ne 0 ]; then
  echo "z1-probe: lake build exited $lake_build_status; build log follows" >&2
  cat "$log" >&2
fi
