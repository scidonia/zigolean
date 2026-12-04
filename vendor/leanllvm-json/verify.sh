#!/usr/bin/env bash
# Integrity check for the vendored LeanLLVM JSON audit copy.
#
# This directory is an audit copy, not a build input: no library claims a module
# here and no build target roots one. It records the LeanLLVM.JSON closure and
# re-hashes all 276 copied modules against MANIFEST.tsv, and binds the revision
# record and the pin to the table. It cannot re-derive the sibling or pinned
# comparison without those trees, so the recorded hashes are the provenance and
# an independent re-hash is the cross-check.
#
# The provider column records, per copied file, how its bytes relate to the
# pinned package: `pin-identical` for a copy whose bytes equal the pinned blob,
# and `sibling-differs` for a copy whose sibling bytes differ from it. Every row
# consumes the pin (`consumed=pin`); the differing row consumes the pin's
# superset text, which retains the delivery entry the sibling delta removes.

set -u

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd) || exit 1
root=$(cd -- "$here/../.." && pwd) || exit 1
manifest=$here/MANIFEST.tsv
revision=$here/REVISION.env
lakefile=$root/lakefile.toml
pin_manifest=$root/lake-manifest.json

fail() {
  printf 'verify: %s\n' "$*" >&2
  exit 1
}

[ -f "$manifest" ] || fail "missing MANIFEST.tsv"
[ -f "$revision" ] || fail "missing REVISION.env"
[ -f "$lakefile" ] || fail "missing lakefile.toml"
[ -f "$pin_manifest" ] || fail "missing lake-manifest.json"

work=$(mktemp -d) || fail "cannot create a temporary directory"
trap 'rm -rf "$work"' EXIT

# 1. Header, row count, field count, unique modules.
header='module	sibling_path	worktree_sha256	pinned_sha256	relation	provider	copied	consumed'
first=$(head -n 1 "$manifest") || fail "cannot read MANIFEST.tsv"
[ "$first" = "$header" ] || fail "MANIFEST.tsv header mismatch: [$first]"

rows=$(awk 'NR > 1 { n++ } END { print n + 0 }' "$manifest") || fail "cannot count MANIFEST.tsv rows"
[ "$rows" -eq 276 ] || fail "MANIFEST.tsv has $rows data rows, expected 276"

badline=$(awk -F'\t' 'NR > 1 && NF != 8 { print NR; exit }' "$manifest") || fail "cannot read MANIFEST.tsv"
[ -z "$badline" ] || fail "MANIFEST.tsv line $badline does not have 8 tab-separated fields"

dupe=$(awk -F'\t' 'NR > 1 { n[$1]++ } END { for (m in n) if (n[m] > 1) { print m; exit } }' "$manifest") ||
  fail "cannot read MANIFEST.tsv"
[ -z "$dupe" ] || fail "MANIFEST.tsv lists module '$dupe' more than once"

# 2-5. Row shape, derived path, hashes, relation, provider, consumption, copies.
text_hex='^[0-9a-f]{64}$'
copied_yes=0
claimed_count=0
pin_identical_count=0
sibling_differs_count=0
sibling_module=
parse_worktree=
parse_pinned=
parse_provider=
parse_consumed=
expected=$work/expected
: > "$expected" || fail "cannot write to the temporary directory"
row=0
while IFS=$'\t' read -r module path worktree_sha pinned_sha relation provider copied consumed ||
  [ -n "${module:-}" ]; do
  row=$((row + 1))
  [ -n "$module" ] || fail "MANIFEST.tsv data row $row has an empty module"
  case $module in
    LeanLLVM.JSON.*) ;;
    *) fail "MANIFEST.tsv row $row: module '$module' is not a LeanLLVM.JSON module" ;;
  esac
  for field in "$module" "$path" "$worktree_sha" "$pinned_sha" "$relation" "$provider" "$copied" "$consumed"; do
    case $field in
      *claimed*)
        claimed_count=$((claimed_count + 1))
        fail "MANIFEST.tsv row $row ($module) records the claim value '$field'; no row is claimed"
        ;;
    esac
  done
  expected_path=$(printf '%s' "$module" | tr '.' '/').lean
  [ "$path" = "$expected_path" ] ||
    fail "MANIFEST.tsv row $row ($module): sibling_path '$path' does not match derived path '$expected_path'"
  case $path in
    /*) fail "MANIFEST.tsv row $row ($module): absolute sibling_path '$path'" ;;
  esac
  [[ $worktree_sha =~ $text_hex ]] ||
    fail "MANIFEST.tsv row $row ($module): worktree_sha256 '$worktree_sha' is not 64 lowercase hex"
  [[ $pinned_sha =~ $text_hex ]] ||
    fail "MANIFEST.tsv row $row ($module): pinned_sha256 '$pinned_sha' is not 64 lowercase hex"
  if [ "$worktree_sha" = "$pinned_sha" ]; then
    expected_relation=identical
  else
    expected_relation=differs
  fi
  [ "$relation" = "$expected_relation" ] ||
    fail "MANIFEST.tsv row $row ($module): relation '$relation' but the two hashes imply '$expected_relation'"
  case $provider in
    pin-identical)
      pin_identical_count=$((pin_identical_count + 1))
      [ "$relation" = "identical" ] ||
        fail "MANIFEST.tsv row $row ($module): provider pin-identical but relation '$relation', expected identical"
      ;;
    sibling-differs)
      sibling_differs_count=$((sibling_differs_count + 1))
      sibling_module=$module
      [ "$relation" = "differs" ] ||
        fail "MANIFEST.tsv row $row ($module): provider sibling-differs but relation '$relation', expected differs"
      ;;
    *)
      fail "MANIFEST.tsv row $row ($module): provider '$provider' is neither pin-identical nor sibling-differs"
      ;;
  esac
  [ "$consumed" = "pin" ] ||
    fail "MANIFEST.tsv row $row ($module): consumed '$consumed', expected pin"
  [ "$copied" = "yes" ] ||
    fail "MANIFEST.tsv row $row ($module): copied '$copied', expected yes (every closure module is copied)"
  copied_yes=$((copied_yes + 1))
  file=$here/$path
  [ -f "$file" ] ||
    fail "MANIFEST.tsv row $row ($module): copied file '$path' is missing from the vendor tree"
  actual=$(sha256sum -- "$file" | cut -d' ' -f1) ||
    fail "MANIFEST.tsv row $row ($module): cannot hash '$path'"
  [ "$actual" = "$worktree_sha" ] ||
    fail "MANIFEST.tsv row $row ($module): copied file '$path' hashes $actual, row records $worktree_sha"
  printf './%s\n' "$path" >> "$expected"
  if [ "$module" = "LeanLLVM.JSON.ParseNative" ]; then
    parse_worktree=$worktree_sha
    parse_pinned=$pinned_sha
    parse_provider=$provider
    parse_consumed=$consumed
  fi
done < <(tail -n +2 "$manifest")

[ "$row" -eq 276 ] || fail "MANIFEST.tsv read $row rows, expected 276"
[ "$copied_yes" -eq 276 ] || fail "MANIFEST.tsv records $copied_yes copied=yes rows, expected 276"
[ "$claimed_count" -eq 0 ] || fail "MANIFEST.tsv records $claimed_count claimed rows, expected 0"
[ "$pin_identical_count" -eq 275 ] ||
  fail "MANIFEST.tsv records $pin_identical_count pin-identical rows, expected 275"
[ "$sibling_differs_count" -eq 1 ] ||
  fail "MANIFEST.tsv records $sibling_differs_count sibling-differs rows, expected 1"
[ "$copied_yes" -eq $((pin_identical_count + sibling_differs_count)) ] ||
  fail "MANIFEST.tsv has $copied_yes copied rows but only $((pin_identical_count + sibling_differs_count)) carry a provider"
[ "$sibling_module" = "LeanLLVM.JSON.ParseNative" ] ||
  fail "sibling-differs row is '$sibling_module', expected LeanLLVM.JSON.ParseNative"
[ -n "$parse_worktree" ] || fail "MANIFEST.tsv has no LeanLLVM.JSON.ParseNative row"
[ "$parse_provider" = "sibling-differs" ] ||
  fail "LeanLLVM.JSON.ParseNative row has provider '$parse_provider', expected sibling-differs"
[ "$parse_consumed" = "pin" ] ||
  fail "LeanLLVM.JSON.ParseNative row consumes '$parse_consumed', expected pin"

# Every .lean file in the vendor tree is a listed row, and every row has a file.
LC_ALL=C sort -o "$expected" "$expected" || fail "cannot sort the manifest paths"
( cd "$here" && find . -type f -name '*.lean' ) | LC_ALL=C sort > "$work/actual" ||
  fail "cannot list the vendor tree's Lean files"
unreported=$(LC_ALL=C comm -13 "$expected" "$work/actual" | head -n 1)
[ -z "$unreported" ] ||
  fail "vendor tree holds Lean file '${unreported#./}' that MANIFEST.tsv does not list"
absent=$(LC_ALL=C comm -23 "$expected" "$work/actual" | head -n 1)
[ -z "$absent" ] || fail "MANIFEST.tsv lists '${absent#./}' but the vendor tree has no such file"

# 6. Revision record.
rev_get() {
  local line
  line=$(awk -v k="$1" 'index($0, k "=") == 1 { print substr($0, length(k) + 2); exit }' "$revision") ||
    true
  [ -n "$line" ] || fail "REVISION.env is missing $1"
  printf '%s' "$line"
}
unquote() {
  local v=$1
  v=${v#\"}
  v=${v%\"}
  printf '%s' "$v"
}

sibling_head=$(rev_get sibling_head)
sibling_state=$(unquote "$(rev_get sibling_state)")
pin_rev=$(unquote "$(rev_get pin_rev)")
closure_json=$(unquote "$(rev_get closure_json)")
closure_core=$(unquote "$(rev_get closure_core)")
closure_external=$(unquote "$(rev_get closure_external)")
roots=$(unquote "$(rev_get roots)")
dirty_modified=$(unquote "$(rev_get dirty_modified)")
untracked=$(unquote "$(rev_get untracked)")
parse_native_worktree=$(unquote "$(rev_get parse_native_worktree_sha256)")
parse_native_pinned=$(unquote "$(rev_get parse_native_pinned_sha256)")
arm_b_sha=$(unquote "$(rev_get structural_arm_b_sha256)")
driver_sha=$(unquote "$(rev_get structural_driver_sha256)")
segment_sha=$(unquote "$(rev_get json_tape_segment_sha256)")
validate_sha=$(unquote "$(rev_get json_tape_validate_sha256)")
resume_sha=$(unquote "$(rev_get json_tape_value_resume_universal_sha256)")
variants_sha=$(unquote "$(rev_get structural_variants_sha256)")
copied_rec=$(unquote "$(rev_get copied)")
claimed_rec=$(unquote "$(rev_get claimed)")
pin_identical_rec=$(unquote "$(rev_get pin_identical)")
sibling_differs_rec=$(unquote "$(rev_get sibling_differs)")
consumed_rec=$(unquote "$(rev_get consumed)")
consumed_rows_rec=$(unquote "$(rev_get consumed_rows)")
provider_map=$(unquote "$(rev_get provider_map)")

expected_pin=dcfcb07491d200cde9179b59e044a0f49a3db722
hex40='^[0-9a-f]{40}$'
[[ $sibling_head =~ $hex40 ]] || fail "REVISION.env sibling_head '$sibling_head' is not 40 lowercase hex"
[[ $pin_rev =~ $hex40 ]] || fail "REVISION.env pin_rev '$pin_rev' is not 40 lowercase hex"
[ "$pin_rev" = "$expected_pin" ] || fail "REVISION.env pin_rev '$pin_rev', expected $expected_pin"
[ "$sibling_state" = "dirty" ] || fail "REVISION.env sibling_state '$sibling_state', expected dirty"
[ "$closure_json" = "276" ] || fail "REVISION.env closure_json '$closure_json', expected 276"
[ "$closure_core" = "28" ] || fail "REVISION.env closure_core '$closure_core', expected 28"
[ "$closure_external" = "3" ] || fail "REVISION.env closure_external '$closure_external', expected 3"

expected_roots='LeanLLVM.JSON.Parse LeanLLVM.JSON.ParseNative LeanLLVM.JSON.Public LeanLLVM.JSON.PublicNative LeanLLVM.JSON.Refinement.JsonPipelineSpec LeanLLVM.JSON.Refinement.JsonPipelineRefine LeanLLVM.JSON.Refinement.JsonEventBridge* LeanLLVM.JSON.Refinement.JsonStage2Walk*'
[ "$roots" = "$expected_roots" ] || fail "REVISION.env roots do not match the eight recorded root patterns"

# shellcheck disable=SC2086
set -- $dirty_modified
[ "$#" -eq 3 ] || fail "REVISION.env dirty_modified lists $# paths, expected 3"
# shellcheck disable=SC2086
set -- $untracked
[ "$#" -eq 4 ] || fail "REVISION.env untracked lists $# paths, expected 4"

for name in parse_native_worktree_sha256 parse_native_pinned_sha256 \
  structural_arm_b_sha256 structural_driver_sha256 \
  json_tape_segment_sha256 json_tape_validate_sha256 \
  json_tape_value_resume_universal_sha256 structural_variants_sha256; do
  value=$(unquote "$(rev_get "$name")")
  [[ $value =~ $text_hex ]] || fail "REVISION.env $name '$value' is not 64 lowercase hex"
done

[ "$copied_rec" = "276" ] || fail "REVISION.env copied '$copied_rec', expected 276"
[ "$claimed_rec" = "0" ] || fail "REVISION.env claimed '$claimed_rec', expected 0"
[ "$pin_identical_rec" = "275" ] || fail "REVISION.env pin_identical '$pin_identical_rec', expected 275"
[ "$sibling_differs_rec" = "1" ] || fail "REVISION.env sibling_differs '$sibling_differs_rec', expected 1"
[ "$consumed_rec" = "pin-superset" ] ||
  fail "REVISION.env consumed '$consumed_rec', expected pin-superset"
[ "$consumed_rows_rec" = "276" ] || fail "REVISION.env consumed_rows '$consumed_rows_rec', expected 276"
[ "$claimed_rec" -eq "$claimed_count" ] ||
  fail "REVISION.env claimed '$claimed_rec' does not match the manifest's $claimed_count claimed rows"
[ "$pin_identical_rec" -eq "$pin_identical_count" ] ||
  fail "REVISION.env pin_identical '$pin_identical_rec' does not match the manifest's $pin_identical_count pin-identical rows"
[ "$sibling_differs_rec" -eq "$sibling_differs_count" ] ||
  fail "REVISION.env sibling_differs '$sibling_differs_rec' does not match the manifest's $sibling_differs_count sibling-differs rows"
[ "$consumed_rows_rec" -eq "$copied_yes" ] ||
  fail "REVISION.env consumed_rows '$consumed_rows_rec' does not match the manifest's $copied_yes copied rows"
expected_provider_map='sibling-differs:LeanLLVM.JSON.ParseNative,pin-identical:275'
[ "$provider_map" = "$expected_provider_map" ] ||
  fail "REVISION.env provider_map '$provider_map', expected '$expected_provider_map'"
[ "$parse_native_worktree" = "$parse_worktree" ] ||
  fail "REVISION.env parse_native_worktree_sha256 does not match the ParseNative row"
[ "$parse_native_pinned" = "$parse_pinned" ] ||
  fail "REVISION.env parse_native_pinned_sha256 does not match the ParseNative row"
[ "$parse_native_worktree" != "$parse_native_pinned" ] ||
  fail "REVISION.env records equal worktree and pinned ParseNative hashes"

grep -q '^compiled=' "$revision" &&
  fail "REVISION.env still records a compiled count; this audit copy compiles nothing"
grep -q '^compiled_module=' "$revision" &&
  fail "REVISION.env still records a compiled module; this audit copy claims no module"

# 7. The pin lines, and the absence of any build target for this directory.
grep -Fq "rev = \"$expected_pin\"" "$lakefile" ||
  fail "lakefile.toml does not require LeanLLVM at rev $expected_pin"
grep -Fq "\"rev\": \"$expected_pin\"" "$pin_manifest" ||
  fail "lake-manifest.json does not pin LeanLLVM at rev $expected_pin"
grep -Fq 'LeanLLVMJson' "$lakefile" &&
  fail "lakefile.toml declares a LeanLLVMJson library; this directory is an audit copy with no build target"
grep -Fq 'vendor/leanllvm-json' "$lakefile" &&
  fail "lakefile.toml still references vendor/leanllvm-json; this directory is not a build input"

# 8. Success.
pin_short=${pin_rev:0:7}
printf 'verify: closure=%d copied=%d claimed=%d pin-identical=%d sibling-differs=%d pin=%s ok\n' \
  "$rows" "$copied_yes" "$claimed_count" "$pin_identical_count" "$sibling_differs_count" "$pin_short"
