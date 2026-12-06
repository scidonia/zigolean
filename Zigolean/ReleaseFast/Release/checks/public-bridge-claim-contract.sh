#!/usr/bin/env bash
# Behavior contract for the public-entry bridge claim check.
#
# A maintainer runs `bash Zigolean/ReleaseFast/Release/checks/public-bridge-claim.sh`
# at the repository root.  This scenario copies the real checker and the four
# release documents into a temporary tree, then checks the two-sided binding:
# the intact documents pass; removing one required literal from one document
# fails and names that literal; injecting one forbidden phrase into one
# document fails and names that phrase.  The matrix is:
#   1 intact case;
#   64 required-literal removals (4 documents x 16 literals);
#   32 forbidden-phrase injections (4 documents x 8 phrases);
#   97 cases in total.
#
# Only bash, coreutils and grep are used; the checker is invoked as a process
# and never an internal function.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

checker_rel="Zigolean/ReleaseFast/Release/checks/public-bridge-claim.sh"
doc_rels=(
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

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
seed="$work/seed"

mkdir -p "$seed/$(dirname "$checker_rel")"
cp "$root/$checker_rel" "$seed/$checker_rel"
for rel in "${doc_rels[@]}"; do
  mkdir -p "$seed/$(dirname "$rel")"
  cp "$root/$rel" "$seed/$rel"
done

cases=0
failures=0
fail_case() { printf 'public-bridge-claim-contract: FAIL %s\n' "$*" >&2; failures=$((failures + 1)); }

check_status=0
check_out=
check_err=
run_checker() { # tree
  : >"$work/.out"
  : >"$work/.err"
  if ( cd "$1" && bash "$checker_rel" ) >"$work/.out" 2>"$work/.err"; then
    check_status=0
  else
    check_status=$?
  fi
  check_out=$(cat "$work/.out")
  check_err=$(cat "$work/.err")
}

last_out_line() { printf '%s\n' "$check_out" | tail -n 1; }

# Remove only the literal's exact text from every line that carries it.  The
# rest of each line is preserved, so literals co-located with the target stay
# available to the checker's other requirements.
remove_exact_text() { # file literal out
  local file=$1 lit=$2 out=$3 line
  : >"$out"
  while IFS= read -r line || [ -n "$line" ]; do
    printf '%s\n' "${line//"$lit"/}" >>"$out"
  done <"$file"
}

# (a) The intact documents pass their own check.
cases=$((cases + 1))
tree="$work/case-$cases"
cp -a "$seed" "$tree"
run_checker "$tree"
if [ "$check_status" -ne 0 ]; then
  fail_case "intact documents did not pass (exit $check_status): $check_err"
elif [ "$(last_out_line)" != 'public-bridge-claim: ok' ]; then
  fail_case "intact documents did not end with 'public-bridge-claim: ok' (stdout: $check_out)"
fi

# (b) Removing one required literal's exact text from one document must fail,
# and the checker must name that document and literal.
for rel in "${doc_rels[@]}"; do
  for lit in "${required[@]}"; do
    cases=$((cases + 1))
    tree="$work/case-$cases"
    cp -a "$seed" "$tree"
    remove_exact_text "$tree/$rel" "$lit" "$work/.mutated"
    mv "$work/.mutated" "$tree/$rel"
    if grep -F -q -- "$lit" "$tree/$rel"; then
      fail_case "$rel: fixture still carries '$lit' after removing its text"
      continue
    fi
    run_checker "$tree"
    if [ "$check_status" -eq 0 ]; then
      fail_case "$rel without '$lit' passed the check"
      continue
    fi
    if ! printf '%s\n' "$check_err" | grep -F -q -- "missing in $rel: $lit"; then
      fail_case "$rel without '$lit': checker did not name it: $check_err"
    fi
  done
done

# (c) Injecting one forbidden phrase into one document must fail, and the
# checker must name that document and phrase.
for rel in "${doc_rels[@]}"; do
  for phrase in "${forbidden[@]}"; do
    cases=$((cases + 1))
    tree="$work/case-$cases"
    cp -a "$seed" "$tree"
    printf '\n%s\n' "$phrase" >>"$tree/$rel"
    run_checker "$tree"
    if [ "$check_status" -eq 0 ]; then
      fail_case "$rel with forbidden phrase '$phrase' passed the check"
      continue
    fi
    if ! printf '%s\n' "$check_err" | grep -F -q -- "forbidden in $rel: $phrase"; then
      fail_case "$rel with '$phrase': checker did not name it: $check_err"
    fi
  done
done

if [ "$failures" -ne 0 ]; then
  printf 'public-bridge-claim-contract: %d of %d cases failed\n' "$failures" "$cases" >&2
  exit 1
fi

printf 'public-bridge-claim-contract: %d/%d cases ok\n' "$cases" "$cases"
