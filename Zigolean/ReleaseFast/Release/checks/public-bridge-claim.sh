#!/usr/bin/env bash
# Consistency check for the public-entry claim in the released docs.
#
# The repaired public-entry theorems live in
# `Zigolean/ReleaseFast/Public/Repaired.lean`: `publicTarget` and
# `allocationSufficientTarget` are proved conditional on the nine universal
# per-execution `ExecutionFacts` hypotheses.  The bridge `NativeEntryBridge` is
# uninhabited, so `publicTarget_of_bridge` is vacuous history.  This check
# requires each of the three released documents to carry the repaired scope
# string, the theorem names, the bridge refutation and the unaffected benchmark
# evidence, and forbids the retired claim and the unconditional wording from
# returning.  Only literal (grep -F) matching is used: a missing required
# literal or a present forbidden phrase is a failure.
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
  'Zigolean/ReleaseFast/Public/Repaired.lean'
  'ExecutionFacts'
  'repairedTargetStatus'
  'publicTarget_of_executionFacts'
  'allocationSufficientTarget_of_executionFacts'
  'publicTargetAt_of_executionFacts'
  'publicTarget and allocationSufficientTarget are proved conditional on the nine universal per-execution fact hypotheses; no unconditional correctness is claimed'
  'benchmark and the executable differential are unaffected'
)

forbidden=(
  'held, not established'
  'active plan is the native-entry repair handoff'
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
