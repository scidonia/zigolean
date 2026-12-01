#!/usr/bin/env bash
# Derive the repository's lake-manifest.json from the pinned LeanLLVM source.
#
# The tree given by ZIGOLEAN_LEANLLVM_SRC (the sanitized copy of the LeanLLVM
# input at its pinned revision) carries LeanLLVM's own manifest: mathlib at its
# pinned revision plus mathlib's eight requires. That manifest does not list
# LeanLLVM itself, so this script prepends the LeanLLVM git entry the root
# package requires and writes the result at the repository root.
#
# The output is deterministic and needs no network and no `lake update`: every
# build resolves the packages through the flake's path override, and this
# manifest is what makes Lake use the override instead of auto-updating.

set -euo pipefail

LEANLLVM_REV=dcfcb07491d200cde9179b59e044a0f49a3db722

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
src=${ZIGOLEAN_LEANLLVM_SRC:-}

if [ -z "$src" ]; then
  echo "gen-lake-manifest: ZIGOLEAN_LEANLLVM_SRC is not set; run this inside the dev shell" >&2
  exit 1
fi
if [ ! -f "$src/lake-manifest.json" ]; then
  echo "gen-lake-manifest: $src/lake-manifest.json does not exist" >&2
  exit 1
fi

out=$root/lake-manifest.json
tmp=$(mktemp "$root/.lake-manifest.XXXXXX")
trap 'rm -f "$tmp"' EXIT

jq --arg rev "$LEANLLVM_REV" '
  {
    version: .version,
    packagesDir: ".lake/packages",
    packages: [
      {
        name: "LeanLLVM",
        scope: "scidonia",
        type: "git",
        subDir: null,
        url: "https://github.com/scidonia/lean-llvm",
        rev: $rev,
        manifestFile: "lake-manifest.json",
        inputRev: $rev,
        inherited: false,
        configFile: "lakefile.toml"
      }
    ] + .packages,
    name: .name,
    lakeDir: .lakeDir
  }
' "$src/lake-manifest.json" > "$tmp"

mv "$tmp" "$out"

printf 'gen-lake-manifest: wrote %s with %s packages\n' \
  "$out" "$(jq '.packages | length' "$out")"
jq -r '.packages[].name' "$out"
