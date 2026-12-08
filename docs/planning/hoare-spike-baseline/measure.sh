#!/usr/bin/env bash
# Reproducible baseline measurements for the Hoare/spatial spike at a66f156.
#
#   bash docs/planning/hoare-spike-baseline/measure.sh [REPO_ROOT] [OUT_DIR]
#
# Offline parts (source hashes, proof-body counts, duplicate analysis) need
# python3 plus coreutils (set PYTHON to override).  The Lean parts need a built project environment and are
# skipped with SKIP_LEAN=1.  For a Nix dev shell, either run the script inside
# `nix develop` or set e.g. LAKE_CMD="nix develop -c lake".
#
# Outputs, all under OUT_DIR (default docs/planning/hoare-spike-baseline/out):
#   head.txt, status.txt, environment.txt, source-sha256.txt
#   body-counts.json      proof-body lines/tokens and duplicate pairs
#   axioms.txt            #check / #print axioms for the pinned targets
#   deps.json             deduplicated project-owned dependency manifest
set -euo pipefail

ROOT=${1:-$(pwd)}
OUT=${2:-$ROOT/docs/planning/hoare-spike-baseline/out}
BASE=${BASE:-a66f156}

cd "$ROOT"
mkdir -p "$OUT"

FILES=(
  Zigolean/Writer/PushRecProof.lean
  Zigolean/ParserProof/Compiled/Entries.lean
  Zigolean/ParserProof/Compiled/Production.lean
  Zigolean/Theory/Source/PackNonzero.lean
)
DUP_SCOPE="Zigolean/Writer/PushRecProof.lean,Zigolean/ParserProof/Compiled/Entries.lean"

{ git rev-parse HEAD 2>/dev/null || echo "unavailable (no git metadata)"; } > "$OUT/head.txt"
{ git status --porcelain -uall 2>/dev/null || echo "unavailable (no git metadata)"; } > "$OUT/status.txt"

{
  echo "base_expected: $BASE"
  echo "nproc: $(nproc)"
  echo "uname: $(uname -srm)"
  echo "lean-toolchain: $(cat lean-toolchain 2>/dev/null || echo missing)"
  echo "lakefile pins:"
  grep -E '^(name|version|rev|globs)' lakefile.toml || true
  if command -v sha256sum > /dev/null; then
    echo "lake-manifest-sha256: $(sha256sum lake-manifest.json | cut -d' ' -f1)"
  fi
} > "$OUT/environment.txt"

{
  for f in "${FILES[@]}"; do
    if command -v sha256sum > /dev/null; then
      sha256sum "$f"
    else
      shasum -a 256 "$f"
    fi
  done
  for f in lean-toolchain lakefile.toml lake-manifest.json flake.lock; do
    if [ -f "$f" ]; then
      if command -v sha256sum > /dev/null; then
        sha256sum "$f"
      else
        shasum -a 256 "$f"
      fi
    fi
  done
} > "$OUT/source-sha256.txt"

PYTHON=${PYTHON:-python3}
"$PYTHON" docs/planning/hoare-spike-baseline/count_lean_bodies.py \
  --dup-scope "$DUP_SCOPE" \
  --json "$OUT/body-counts.json" \
  "${FILES[@]}"

if [ "${SKIP_LEAN:-0}" = "1" ]; then
  echo "SKIP_LEAN=1: skipped axioms.txt and deps.json" >&2
  exit 0
fi

LAKE_CMD=${LAKE_CMD:-lake}
read -r -a LAKE_ARGV <<< "$LAKE_CMD"

"${LAKE_ARGV[@]}" env lean --version > "$OUT/lean-version.txt" 2>&1 || true
"${LAKE_ARGV[@]}" env lean docs/planning/hoare-spike-baseline/Axioms.lean > "$OUT/axioms.txt" 2>&1
"${LAKE_ARGV[@]}" env lean docs/planning/hoare-spike-baseline/Deps.lean > "$OUT/deps.json" 2>&1

echo "wrote measurements to $OUT"
