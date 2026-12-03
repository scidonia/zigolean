#!/usr/bin/env bash
# Rebuild the pinned stock-Zig harness, run both sides on the shared case
# table, compare them, and record the run metadata.
#
#   bash differential/run.sh
#
# Exits nonzero unless both runners agree on every case. It never writes
# `differential/expected/`; those recorded files are captured from an observed
# green run.
set -euo pipefail

cd "$(dirname "$0")/.."

# shellcheck source=../source-verification/pin.env
. source-verification/pin.env

src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
zig=${ZIG:-zig}

mkdir -p differential/out

# The synced checkout carries no `.lake`, so the library's oleans may be
# absent; build them before `lake env lean --run` resolves `Zigolean.*`.
lake build

bash differential/zig/build.sh

./differential/zig/out/diff_harness 2> differential/out/zig.obs

lake env lean --run differential/lean/DiffMain.lean > differential/out/lean.obs

bash differential/compare.sh

{
  printf 'source.commit %s\n' "$LEAN_LLVM_COMMIT"
  printf 'source.walk.sha256 %s\n' "$(sha256sum "$src/$WALK_FILE" | cut -d' ' -f1)"
  printf 'source.pushrec.sha256 %s\n' "$(sha256sum differential/zig/generated/pushrec_body.txt | cut -d' ' -f1)"
  printf 'zig.version %s\n' "$("$zig" version)"
  printf 'zig.target %s\n' "$ZIG_TARGET"
  printf 'zig.cpu %s\n' "$ZIG_MCPU"
  printf 'zig.mode %s\n' "$ZIG_OPT"
  printf 'zig.flags -fPIC -fcompiler-rt\n'
  printf 'lean.version %s\n' "$(lean --version | head -n1)"
  printf 'cases.defined 9\ncases.excluded 2\n'
  sha256sum differential/cases.tsv differential/lean/DiffMain.lean \
    differential/lean/Compare.lean differential/zig/harness.zig \
    differential/zig/build.sh differential/run.sh differential/compare.sh \
    differential/verify.sh
} > differential/out/metadata.txt
