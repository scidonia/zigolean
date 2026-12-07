#!/usr/bin/env bash
# Consistency check for the public-entry claim and the JSON proof North Star in
# the five release documents.
#
# The current release claim is the per-input composition in
# `Zigolean/ReleaseFast/Public/Composition.lean`: `publicTargetAt_of_releasePremises`
# holds for each input under the one-field `ReleasePremises` bundle (`image`),
# and its all-input form is `publicTarget_of_realization :
# NativeObjectRealization → publicTarget` in
# `Zigolean/ReleaseFast/Public/RealizationWiring.lean`. The per-body UTF-8 form,
# prefilter soundness, body branch and bad-UTF-8 refusal are discharged at every
# produced staging; `producedPremises_polRefines` derives the scanning-arm
# refinement, and `image` is the writer/ABI trust row. The repaired source walk
# terminates (`pinnedWalk_terminates`) and the produced source call returns
# (`producedCall_returns`). Compiled-entry termination is still the
# `zigCompilerFidelity` trust row, not a theorem: `CompilerProgressTransfer` is
# a hypothesis with no Lean witness. `PublicBoundary.notAborted` is over
# `stagedWalk`, not the policy-aware `pinnedWalk`. The earlier repaired
# `ExecutionFacts` theorem and the bridge route are kept as audit history: the
# universal `clean` and `prefilter` facts are refuted and `NativeEntryBridge` is
# uninhabited, so neither is a current correctness claim.
# The JSON proof North Star is termination, soundness and bounded completeness
# for the public entry. This check is split by document: the four release
# documents must carry the 36 release literals and the handoff must carry its
# 29 literals; all five documents are scanned for the 35 forbidden phrases. On
# the final tree that is 173 required checks (144 release + 29 handoff) and 175
# forbidden checks. Only literal (grep -F) matching is used: a missing required
# literal or a present forbidden phrase is a failure. A forbidden claim reworded
# away from its exact literal is not detected: only the written phrase is
# matched, not its paraphrase.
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
  'benchmark and the executable differential are unaffected'
  'Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample'
  'noUniversalExecutionFacts'
  'noUniversalCleanEvenWithAllocation'
  'noUniversalPrefilterEvenWithAllocation'
  'North Star is termination, soundness and bounded completeness'
  'Zigolean/ReleaseFast/Public/Composition.lean'
  'publicTargetAt_of_releasePremises'
  '`ReleasePremises` has one field, `image`'
  '`utf8`, `term`, `prefilter` and `utf8Refuses` are discharged'
  'The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`'
  '`producedPremises_polRefines`'
  'The remaining work is the `image` writer/ABI trust row'
  'Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`'
  'theorem `pinnedWalk_terminates`'
  '`producedCall_returns`'
  '`CompilerProgressTransfer` is a hypothesis with no Lean witness'
  '`PublicBoundary.notAborted` is over `stagedWalk`'
  'compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem'
  '`nativeTapeRun` is opaque'
  'NativeObjectImage'
    'WalkSound'
  'polRefines'
  'noncharBytes_pinnedWalk_aborted'
  'producedExecution_terminates'
  'releasePremises_residual_holds_at_empty'
)

handoff_doc="docs/zigolean-json-proof-handoff-cd76e29.md"

required_handoff=(
  '## North Star'
  'terminates and implements the existing JSON model'
  '**Soundness.**'
  '**Bounded completeness.**'
  '**Policy/string refinement.**'
  '**Writer/ABI trust row.**'
  'the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness'
  'Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample'
  'benchmark and the executable differential are unaffected'
  'Zigolean/ReleaseFast/Public/Composition.lean'
  'publicTargetAt_of_releasePremises'
  '`ReleasePremises` has one field, `image`'
  '`utf8`, `term`, `prefilter` and `utf8Refuses` are discharged'
  'The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`'
  '`producedPremises_polRefines`'
  'The remaining work is the `image` writer/ABI trust row'
  'Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`'
  'theorem `pinnedWalk_terminates`'
  '`producedCall_returns`'
  '`CompilerProgressTransfer` is a hypothesis with no Lean witness'
  '`PublicBoundary.notAborted` is over `stagedWalk`'
  'compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem'
  '`nativeTapeRun` is opaque'
  'NativeObjectImage'
    'WalkSound'
  'polRefines'
  'noncharBytes_pinnedWalk_aborted'
  'producedExecution_terminates'
  'releasePremises_residual_holds_at_empty'
)

forbidden=(
  'walkAccepts'
  'AdapterReplay'
  'noncharBytes_not_releasePremises'
  'No walk-level public refusal is claimed'
  'no walk-level public refusal is claimed'
  'proved conditional on the nine universal per-execution'
  'no unconditional correctness is claimed'
  'active plan is the native-entry repair handoff'
  'follows unconditionally'
  'proved correct on all inputs'
  'publicTarget is proved'
  'bridge is inhabited'
  'otherwise inhabit'
  'the three next obligations are the execution relation, the branch distinctions, and the status and output derivation'
  'the three next obligations are the prefilter skip soundness, the string-scan branch, and the status and output derivation'
  'all-input theorem is proved'
  'all-input `publicTarget` theorem'
  'unconditional correctness'
  'termination of the compiled entry is proved'
  'compiled-entry termination is proved'
  'public termination is proved'
  '`publicTarget` is unconditional'
  'five `ReleasePremises` fields'
  'five-field `ReleasePremises`'
  '`term` is false at the lone quote'
  'loneQuote_not_releasePremises'
  'all-input branch derivation'
  'UTF-8 refusal alignment'
  'unconditionally correct'
  'the compiled entry terminates'
  'compiled termination is proved'
  'all-input correctness is proved'
  'the public entry terminates on every input'
  'two `ReleasePremises` fields'
  '`polRefines` is the remaining mathematical residual'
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
