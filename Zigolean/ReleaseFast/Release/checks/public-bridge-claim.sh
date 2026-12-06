#!/usr/bin/env bash
# Consistency check for the public-entry bridge claim in the released docs.
#
# `NativeEntryBridge` has no inhabitant: `noNativeEntryBridge` refutes it on the
# empty input, so `publicTarget_of_bridge` is vacuous and the public correctness
# claim is held, not established.  This check requires each of the three
# released documents to carry that caveat, the unaffected benchmark and
# differential evidence, and the active repair handoff, and forbids the stale
# unconditional claims from returning.  Only literal (grep -F) matching is
# used: a missing required literal or a present forbidden phrase is a failure.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

docs=(
  "Zigolean/ReleaseFast/Release/RELEASE.md"
  "README.md"
  "docs/zigolean-current-handoff.md"
)

required=(
  'noNativeEntryBridge'
  '`NativeEntryBridge` is uninhabited'
  'publicTarget_of_bridge'
  'is vacuous'
  'benchmark and the executable differential are unaffected'
  'active plan is the native-entry repair handoff'
)

forbidden=(
  'follows unconditionally'
  'proved correct on all inputs'
  'publicTarget is proved'
  'bridge is inhabited'
  'otherwise inhabit'
)

status=0
fail() { printf 'public-bridge-claim: %s\n' "$*" >&2; status=1; }

for rel in "${docs[@]}"; do
  file="$root/$rel"
  if [ ! -f "$file" ]; then
    fail "not a file: $rel"
    continue
  fi
  for lit in "${required[@]}"; do
    if ! grep -F -q -- "$lit" "$file"; then
      fail "missing in $rel: $lit"
    fi
  done
  for lit in "${forbidden[@]}"; do
    if grep -F -q -- "$lit" "$file"; then
      fail "forbidden in $rel: $lit"
    fi
  done
done

if [ "$status" -ne 0 ]; then
  exit 1
fi
printf 'public-bridge-claim: ok\n'
