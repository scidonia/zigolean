#!/usr/bin/env bash
# Consistency check for the public-entry claim and the JSON proof North Star in
# the five release documents.
#
# The repaired public-entry theorem lives in
# `Zigolean/ReleaseFast/Public/Repaired.lean`: `publicTarget` and
# `allocationSufficientTarget` are conditional on the nine universal
# `ExecutionFacts` hypotheses, but the universal `clean` and `prefilter` facts
# are refuted even with sufficient allocation by the lone quote and the quoted
# raw U+FDD0, so the conditional theorem is not usable as correctness.  The
# all-input correctness claim is held.  The bridge `NativeEntryBridge` is
# uninhabited, so `publicTarget_of_bridge` is vacuous history.  The JSON proof
# North Star is termination, soundness and bounded completeness for the public
# entry.  This check is split by document: the four release documents must
# carry the 17 release literals (held claim, North Star, obligation order,
# theorem names, audit refutations, bridge refutation and the unaffected
# benchmark evidence); the handoff must carry its 10 literals (North Star,
# soundness, bounded completeness, the three next obligations, the held claim,
# the audit module and the benchmark sentence); and all five documents are
# scanned for the 9 retired phrases.  On the final tree that is 78 required
# checks (68 release + 10 handoff) and 45 forbidden checks.  Only literal
# (grep -F) matching is used: a missing required literal or a present forbidden
# phrase is a failure.  A forbidden claim reworded away from its exact literal
# is not detected: only the written phrase is matched, not its paraphrase.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

release_docs=(
  "Zigolean/ReleaseFast/Release/RELEASE.md"
  "README.md"
  "ROADMAP.md"
  "docs/zigolean-current-handoff.md"
)

required_release=(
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
  'the three next obligations are the prefilter skip soundness, the string-scan branch, and the status and output derivation, followed by the two model corollaries'
  'benchmark and the executable differential are unaffected'
  'Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample'
  'noUniversalExecutionFacts'
  'noUniversalCleanEvenWithAllocation'
  'noUniversalPrefilterEvenWithAllocation'
  'North Star is termination, soundness and bounded completeness'
)

handoff_doc="docs/zigolean-json-proof-handoff-cd76e29.md"

required_handoff=(
  '## North Star'
  'terminates and implements the existing JSON model'
  '**Soundness.**'
  '**Bounded completeness.**'
  '**Derive prefilter skip soundness from the actual staging computation.**'
  '**String scanning.**'
  '**Public status and returned bytes.**'
  'the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness'
  'Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample'
  'benchmark and the executable differential are unaffected'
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
  'the three next obligations are the execution relation, the branch distinctions, and the status and output derivation'
)

status=0
fail() { printf 'public-bridge-claim: %s\n' "$*" >&2; status=1; }

for rel in "${release_docs[@]}"; do
  file="$root/$rel"
  if [ ! -f "$file" ]; then
    fail "not a file: $rel"
    continue
  fi
  for lit in "${required_release[@]}"; do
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

file="$root/$handoff_doc"
if [ ! -f "$file" ]; then
  fail "not a file: $handoff_doc"
else
  for lit in "${required_handoff[@]}"; do
    if ! grep -F -q -- "$lit" "$file"; then
      fail "missing in $handoff_doc: $lit"
    fi
  done
  for lit in "${forbidden[@]}"; do
    if grep -F -q -- "$lit" "$file"; then
      fail "forbidden in $handoff_doc: $lit"
    fi
  done
fi

if [ "$status" -ne 0 ]; then
  exit 1
fi
printf 'public-bridge-claim: ok\n'
