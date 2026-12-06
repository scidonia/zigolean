#!/usr/bin/env bash
# Consistency check for the public-entry claim in the four release documents.
#
# The repaired public-entry theorem lives in
# `Zigolean/ReleaseFast/Public/Repaired.lean`: `publicTarget` and
# `allocationSufficientTarget` are conditional on the nine universal
# `ExecutionFacts` hypotheses, but the universal `clean` and `prefilter` facts
# are refuted even with sufficient allocation by the lone quote and the quoted
# raw U+FDD0, so the conditional theorem is not usable as correctness.  The
# all-input correctness claim is held.  The bridge `NativeEntryBridge` is
# uninhabited, so `publicTarget_of_bridge` is vacuous history.  This check
# requires each of the four release documents to carry the held-claim literals,
# the theorem names, the audit refutations, the bridge refutation and the
# unaffected benchmark evidence, and forbids the retired conditional framing
# and the unconditional wording from returning.  Only literal (grep -F)
# matching is used: a missing required literal or a present forbidden phrase is
# a failure.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

docs=(
  "Zigolean/ReleaseFast/Release/RELEASE.md"
  "README.md"
  "docs/zigolean-current-handoff.md"
  "docs/zigolean-json-proof-handoff-cd76e29.md"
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
  'the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness'
  'the three next obligations are the execution relation, the branch distinctions, and the status and output derivation'
  'benchmark and the executable differential are unaffected'
  'Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample'
  'noUniversalExecutionFacts'
  'noUniversalCleanEvenWithAllocation'
  'noUniversalPrefilterEvenWithAllocation'
)

forbidden=(
  'proved conditional on the nine universal per-execution'
  'no unconditional correctness is claimed'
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
