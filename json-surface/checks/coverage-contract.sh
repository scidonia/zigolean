#!/usr/bin/env bash
# Behavior contract for the JSON fragment coverage check.
#
# Exercises `json-surface/checks/coverage.sh` at its process boundary and
# asserts what a maintainer or CI observes:
#
#   1. the pinned-kernel run exits 0, writes nothing to stderr, and prints
#      exactly the pinned census and coverage block carried below;
#   2. an uncovered construct exits 1, names it with its file and line, and is
#      not reported as a designated rejection;
#   3. a designated zero form exits 0, is reported with its stable code, and is
#      not reported as uncovered;
#   4. a kernel whose bytes differ from the tracked manifest exits 3, names the
#      file and both digests, and prints no per-construct table.
#
# Each assertion prints one `ok` or `FAIL` line; the script exits nonzero if
# any assertion fails. It creates its own temporary directories outside the
# repository and removes them on exit, and it works from any caller directory.
set -o pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"

tmp="$(mktemp -d "${TMPDIR:-/tmp}/coverage-contract.XXXXXX")" || {
  echo "FAIL cannot create a temporary directory" >&2
  exit 1
}
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT

passes=0
failures=0
pass_line() { printf 'ok   %s\n' "$1"; passes=$((passes + 1)); }
fail_line() { printf 'FAIL %s\n' "$1"; failures=$((failures + 1)); }

# Assert two strings are equal.
assert_equal() { # <description> <expected> <actual>
  if [ "$2" = "$3" ]; then
    pass_line "$1"
  else
    fail_line "$1"
    printf '     expected: %s\n' "$2"
    printf '     actual:   %s\n' "$3"
  fi
}

# Assert an integer status equals the expected one.
assert_status() { # <description> <expected> <actual>
  if [ "$2" -eq "$3" ] 2>/dev/null; then
    pass_line "$1"
  else
    fail_line "$1"
    printf '     expected status: %s\n' "$2"
    printf '     actual status:   %s\n' "$3"
  fi
}

# Run the coverage check at the repository root. Sets run_status; stdout and
# stderr go to the two named files.
run_check() { # <stdout-file> <stderr-file> [args...]
  local out=$1 err=$2
  shift 2
  ( cd "$root" && bash json-surface/checks/coverage.sh "$@" ) >"$out" 2>"$err"
  run_status=$?
}

# Count whole lines matching a fixed string. Sets match_count.
count_fixed_lines() { # <file> <literal>
  match_count=$(grep -Fxc -- "$2" "$1" 2>/dev/null)
  [ -n "$match_count" ] || match_count=0
}

# ---------------------------------------------------------------- pinned run
run_check "$tmp/pinned.out" "$tmp/pinned.err"

assert_status "pinned run exits 0" 0 "$run_status"

if [ -s "$tmp/pinned.err" ]; then
  fail_line "pinned run writes nothing to stderr"
  sed 's/^/     stderr: /' "$tmp/pinned.err"
else
  pass_line "pinned run writes nothing to stderr"
fi

cat >"$tmp/pinned.expected" <<'PINNED'
## files
kernel/json/zig/walk.zig
kernel/json/zig/walk_matched.zig
kernel/json/zig/walk_parity.zig

## constructs
fn                23  kernel/json/zig/walk.zig:108
pub                4  kernel/json/zig/walk.zig:177
const            138  kernel/json/zig/walk.zig:43
var               45  kernel/json/zig/walk.zig:208
struct             6  kernel/json/zig/walk.zig:88
enum               0  -
union              0  -
extern             7  kernel/json/zig/walk.zig:88
export             0  -
callconv           2  kernel/json/zig/walk.zig:792
comptime          25  kernel/json/zig/walk.zig:101
inline             7  kernel/json/zig/walk.zig:207
noalias            0  -
if                90  kernel/json/zig/walk.zig:102
else              16  kernel/json/zig/walk.zig:218
while             10  kernel/json/zig/walk.zig:231
for                0  -
break              0  -
continue           0  -
return            66  kernel/json/zig/walk.zig:186
try                0  -
switch             0  -
catch              0  -
orelse             0  -
defer              0  -
errdefer           0  -
and               27  kernel/json/zig/walk.zig:210
or                11  kernel/json/zig/walk.zig:105
@export            5  kernel/json/zig/walk_matched.zig:26
@import            2  kernel/json/zig/walk_matched.zig:8
@intCast          58  kernel/json/zig/walk.zig:152
@truncate          1  kernel/json/zig/walk.zig:276
@bitCast           2  kernel/json/zig/walk.zig:215
@ptrCast           2  kernel/json/zig/walk.zig:214
@alignCast         0  -
@sizeOf            4  kernel/json/zig/walk.zig:102
@offsetOf          1  kernel/json/zig/walk.zig:104
@as               50  kernel/json/zig/walk.zig:213
@splat             2  kernel/json/zig/walk.zig:215
@Vector            4  kernel/json/zig/walk.zig:214
@ctz               1  kernel/json/zig/walk.zig:218
@compileError      5  kernel/json/zig/walk.zig:102
[*]               46  kernel/json/zig/walk.zig:109
*const             3  kernel/json/zig/walk.zig:716
*align             2  kernel/json/zig/walk.zig:214
?*                 0  -
?[                 0  -
## coverage
fn admitted
pub admitted
const admitted
var admitted
struct admitted
enum designated E_ENUM
union designated E_UNION
extern admitted
export designated E_EXPORT
callconv admitted
comptime admitted
inline admitted
noalias designated E_NOALIAS
if admitted
else admitted
while admitted
for designated E_FOR
break designated E_BREAK
continue designated E_CONTINUE
return admitted
try designated E_TRY
switch designated E_SWITCH
catch designated E_CATCH
orelse designated E_ORELSE
defer designated E_DEFER
errdefer designated E_ERRDEFER
and admitted
or admitted
@export admitted
@import admitted
@intCast admitted
@truncate admitted
@bitCast admitted
@ptrCast admitted
@alignCast designated E_ALIGNCAST
@sizeOf admitted
@offsetOf admitted
@as admitted
@splat admitted
@Vector admitted
@ctz admitted
@compileError admitted
[*] admitted
*const admitted
*align admitted
?* designated E_OPT_PTR
?[ designated E_OPT_SLICE
coverage rows=47 present=31 absent=16 admitted=31 designated_occurrences=0 uncovered_occurrences=0
PINNED

if cmp -s "$tmp/pinned.expected" "$tmp/pinned.out"; then
  pass_line "pinned run prints exactly the pinned census and coverage block"
else
  fail_line "pinned run prints exactly the pinned census and coverage block"
  diff -u "$tmp/pinned.expected" "$tmp/pinned.out" | sed 's/^/     /'
fi

# ------------------------------------------------------- uncovered construct
run_check "$tmp/uncovered.out" "$tmp/uncovered.err" \
  json-surface/checks/fixtures/uncovered.zig

assert_status "uncovered fixture exits 1" 1 "$run_status"

count_fixed_lines "$tmp/uncovered.out" \
  "uncovered async json-surface/checks/fixtures/uncovered.zig:2"
assert_equal "uncovered fixture names async with its file and line" 1 "$match_count"

if grep -Eq '^designated ' "$tmp/uncovered.out"; then
  fail_line "uncovered fixture is not reported as a designated rejection"
  grep -E '^designated ' "$tmp/uncovered.out" | sed 's/^/     designated: /'
else
  pass_line "uncovered fixture is not reported as a designated rejection"
fi

# ------------------------------------------------------ designated rejection
run_check "$tmp/designated.out" "$tmp/designated.err" \
  json-surface/checks/fixtures/designated-switch.zig

assert_status "designated fixture exits 0" 0 "$run_status"

count_fixed_lines "$tmp/designated.out" \
  "designated switch E_SWITCH json-surface/checks/fixtures/designated-switch.zig:3"
assert_equal "designated fixture reports switch with its stable code" 1 "$match_count"

if grep -Eq '^uncovered ' "$tmp/designated.out"; then
  fail_line "designated fixture is not reported as uncovered"
  grep -E '^uncovered ' "$tmp/designated.out" | sed 's/^/     uncovered: /'
else
  pass_line "designated fixture is not reported as uncovered"
fi

# --------------------------------------------------------------- hash pin
mutated_rel="json/zig/walk_parity.zig"
mkdir -p "$tmp/kernel"
cp -R "$root/json-surface/checks/kernel/." "$tmp/kernel/" 2>/dev/null
printf 'x' >>"$tmp/kernel/$mutated_rel"

expected_sha="$(
  awk -v f="$mutated_rel" '$2 == f { print $1 }' "$tmp/kernel/SHA256SUMS" 2>/dev/null
)"
actual_sha="$(sha256sum "$tmp/kernel/$mutated_rel" 2>/dev/null | cut -d' ' -f1)"

run_check "$tmp/hash.out" "$tmp/hash.err" --kernel "$tmp/kernel"

assert_status "mutated kernel exits 3" 3 "$run_status"

if [ -n "$expected_sha" ] && [ -n "$actual_sha" ] &&
   grep -Fq "hash mismatch $tmp/kernel/$mutated_rel expected $expected_sha got $actual_sha" \
     "$tmp/hash.err"; then
  pass_line "mutated kernel names the file and both digests"
else
  fail_line "mutated kernel names the file and both digests"
  printf '     expected: hash mismatch %s expected %s got %s\n' \
    "$tmp/kernel/$mutated_rel" "$expected_sha" "$actual_sha"
  sed 's/^/     stderr: /' "$tmp/hash.err"
fi

if grep -Eq '^## constructs' "$tmp/hash.out"; then
  fail_line "mutated kernel prints no per-construct table"
else
  pass_line "mutated kernel prints no per-construct table"
fi

# ------------------------------------------------------------------- result
printf '%s passed, %s failed\n' "$passes" "$failures"
[ "$failures" -eq 0 ]
