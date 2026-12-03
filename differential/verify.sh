#!/usr/bin/env bash
# Reproduce the recorded differential run.
#
#   bash differential/verify.sh
#
# Checks the tracked source hashes, rebuilds from the pin, reruns both runners,
# checks the recorded observation bytes and metadata, and requires both
# mismatch controls to fire (exit 1 with the `kind=slot` and `kind=frame`
# diagnostics).
set -euo pipefail

cd "$(dirname "$0")/.."

out=differential/out
exp=differential/expected

die() { printf 'verify: %s\n' "$*" >&2; exit 1; }

[ -f "$exp/sources.sha256" ] || die "missing $exp/sources.sha256"
[ -f "$exp/observations.sha256" ] || die "missing $exp/observations.sha256"
[ -f "$exp/metadata.txt" ] || die "missing $exp/metadata.txt"

echo "== tracked differential sources =="
sha256sum --check --strict "$exp/sources.sha256"

echo "== pinned source and build =="
bash differential/zig/build.sh

echo "== rerun =="
bash differential/run.sh

echo "== recorded observations =="
( cd "$out" && sha256sum -c ../expected/observations.sha256 )

echo "== recorded metadata =="
diff -u "$exp/metadata.txt" "$out/metadata.txt"

echo "== controls =="
set +e
word_out=$(bash differential/compare.sh --control-word comma 2>&1)
word_rc=$?
frame_out=$(bash differential/compare.sh --control-frame comma 2>&1)
frame_rc=$?
set -e

[ "$word_rc" -eq 1 ] || die "control-word exited $word_rc, want 1: $word_out"
printf '%s\n' "$word_out" | grep -q '^mismatch kind=slot case=comma index=2' ||
  die "control-word did not report kind=slot case=comma index=2: $word_out"
[ "$frame_rc" -eq 1 ] || die "control-frame exited $frame_rc, want 1: $frame_out"
printf '%s\n' "$frame_out" | grep -q '^mismatch kind=frame case=comma index=2' ||
  die "control-frame did not report kind=frame case=comma index=2: $frame_out"

lean_sha=$(sha256sum "$out/lean.obs" | cut -d' ' -f1)
zig_sha=$(sha256sum "$out/zig.obs" | cut -d' ' -f1)
echo "OK reproducible lean.obs=$lean_sha zig.obs=$zig_sha; 2 controls caught"
