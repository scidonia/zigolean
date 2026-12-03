#!/usr/bin/env bash
# Checks the behaviour of json-surface/scan.sh as a black box: argument
# handling, .zig discovery, comment and literal stripping, token counting,
# and output shape. Reads only stdout, stderr, and exit status.
#
# Usage: bash json-surface/spec/scan-contract.sh
#
# Needs bash, find, awk, sort, printf, wc. Fixtures live in a temporary
# directory that is removed on exit; nothing is written outside it.

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
SCAN="$ROOT/json-surface/scan.sh"

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

failures=0
check=0

ok() {
  check=$((check + 1))
  printf 'ok %d - %s\n' "$check" "$1"
}

not_ok() {
  check=$((check + 1))
  printf 'not ok %d - %s\n' "$check" "$1"
  shift
  for line in "$@"; do
    printf '  %s\n' "$line"
  done
  failures=$((failures + 1))
}

# Runs the scan with the given arguments, capturing stdout, stderr, status.
run_scan() {
  STDOUT=$("$BASH" "$SCAN" "$@" 2>"$WORK/stderr")
  STATUS=$?
  STDERR=$(<"$WORK/stderr")
}

# --- fixtures ---------------------------------------------------------------

mkdir -p "$WORK/src/sub" "$WORK/empty" "$WORK/onlytxt" "$WORK/src_weird"

printf '%s\n' \
  '// @intCast fn for try enum switch defer export' \
  'const s: []u8 = "if else while @export fn const";' \
  'pub fn f(comptime x: i64) void {' \
  '    const y: u64 = @intCast(x) + @intCast(x);' \
  '    var z: u32 = @truncate(y);' \
  '}' > "$WORK/src/a.zig"

printf '%s\n' \
  '// @intCast fn for try' \
  'comptime { @export(&f, .{ .name = "g" }); }' > "$WORK/src/sub/b.zig"

: > "$WORK/onlytxt/note.txt"

printf '%s\n' \
  '// only a comment' \
  'const a = "unterminated' \
  '    \\ deferred multiline content' \
  "var b = 'x';" > "$WORK/src_weird/weird.zig"

# The scan reports paths as given on the command line, so run from the
# fixture parent and pass a relative directory.
cd "$WORK" || exit 1

# --- main fixture: success shape --------------------------------------------

run_scan src
main_out=$STDOUT
main_err=$STDERR
main_status=$STATUS

if [ "$main_status" -eq 0 ] && [ -z "$main_err" ]; then
  ok 'main fixture exits 0 with empty stderr'
else
  not_ok 'main fixture exits 0 with empty stderr' \
    "status: $main_status" \
    "stderr: $main_err"
fi

# ## files must list both files, proving recursive discovery and ordering.
files_listing=''
in_files=0
while IFS= read -r row; do
  if [ "$row" = '## files' ]; then
    in_files=1
    continue
  fi
  if [ "$in_files" -eq 1 ] && [ -z "$row" ]; then
    break
  fi
  if [ "$in_files" -eq 1 ]; then
    files_listing+=$row$'\n'
  fi
done <<< "$main_out"

expected_files=$'src/a.zig\nsrc/sub/b.zig\n'
if [ "$files_listing" = "$expected_files" ]; then
  ok '## files lists src/a.zig then src/sub/b.zig (recursive discovery)'
else
  not_ok '## files lists src/a.zig then src/sub/b.zig (recursive discovery)' \
    "expected: $expected_files" \
    "actual:   $files_listing"
fi

# Byte-exact whole stdout block: 47 construct rows in the pinned order with
# the pinned alignment, and '-' anchors for zero counts.
readarray -t expected_lines <<'EOF'
## files
src/a.zig
src/sub/b.zig

## constructs
fn                 1  src/a.zig:3
pub                1  src/a.zig:3
const              2  src/a.zig:2
var                1  src/a.zig:5
struct             0  -
enum               0  -
union              0  -
extern             0  -
export             0  -
callconv           0  -
comptime           2  src/a.zig:3
inline             0  -
noalias            0  -
if                 0  -
else               0  -
while              0  -
for                0  -
break              0  -
continue           0  -
return             0  -
try                0  -
switch             0  -
catch              0  -
orelse             0  -
defer              0  -
errdefer           0  -
and                0  -
or                 0  -
@export            1  src/sub/b.zig:2
@import            0  -
@intCast           2  src/a.zig:4
@truncate          1  src/a.zig:5
@bitCast           0  -
@ptrCast           0  -
@alignCast         0  -
@sizeOf            0  -
@offsetOf          0  -
@as                0  -
@splat             0  -
@Vector            0  -
@ctz               0  -
@compileError      0  -
[*]                0  -
*const             0  -
*align             0  -
?*                 0  -
?[                 0  -
EOF

readarray -t actual_lines <<< "$main_out"
block_ok=1
block_detail=()
if [ "${#expected_lines[@]}" -ne "${#actual_lines[@]}" ]; then
  block_ok=0
  block_detail+=("expected ${#expected_lines[@]} lines, got ${#actual_lines[@]}")
else
  for ((i = 0; i < ${#expected_lines[@]}; i++)); do
    if [ "${expected_lines[i]}" != "${actual_lines[i]}" ]; then
      block_ok=0
      block_detail+=("line $((i + 1)) expected [${expected_lines[i]}]")
      block_detail+=("line $((i + 1)) actual   [${actual_lines[i]}]")
      break
    fi
  done
fi

if [ "$block_ok" -eq 1 ]; then
  ok 'stdout is the exact 47-row construct block'
else
  not_ok 'stdout is the exact 47-row construct block' "${block_detail[@]}"
fi

# Every positive row's anchor must resolve: the file exists, the line is in
# range, and the original source line holds the token as a maximal run for
# keywords and builtins, or as a substring for type forms.
RUNDEF='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_@'
anchor_fail=()
positive=0
in_constructs=0
for row in "${actual_lines[@]}"; do
  if [ "$row" = '## constructs' ]; then
    in_constructs=1
    continue
  fi
  [ "$in_constructs" -eq 1 ] || continue
  read -r token count anchor <<< "$row"
  [ -n "${token:-}" ] && [ -n "${count:-}" ] || continue
  case "$count" in ''|*[!0-9]*) continue ;; esac
  [ "$count" -gt 0 ] || continue
  positive=$((positive + 1))

  case "$anchor" in
    *:*) ;;
    *) anchor_fail+=("$token: anchor [$anchor] is not file:line"); continue ;;
  esac
  file=${anchor%:*}
  line=${anchor##*:}

  if [ ! -f "$file" ]; then
    anchor_fail+=("$token: anchor file [$file] does not exist")
    continue
  fi
  case "$line" in
    ''|*[!0-9]*) anchor_fail+=("$token: anchor line [$line] is not a number"); continue ;;
  esac
  lines=$(wc -l < "$file")
  if [ "$line" -lt 1 ] || [ "$line" -gt "$lines" ]; then
    anchor_fail+=("$token: anchor line $line outside 1..$lines in $file")
    continue
  fi

  original=$(awk -v n="$line" 'NR == n { print; exit }' "$file")
  case "$token" in
    '[*]'|'*const'|'*align'|'?*'|'?[')
      case "$original" in
        *"$token"*) ;;
        *) anchor_fail+=("$token: line [$original] lacks the form") ;;
      esac
      ;;
    *)
      if ! awk -v token="$token" -v text="$original" -v runchars="$RUNDEF" '
        BEGIN {
          pos = 1
          while ((found = index(substr(text, pos), token)) > 0) {
            start = pos + found - 1
            before = (start > 1) ? substr(text, start - 1, 1) : ""
            afterpos = start + length(token)
            after = (afterpos <= length(text)) ? substr(text, afterpos, 1) : ""
            boundary_before = (before == "" || index(runchars, before) == 0)
            boundary_after = (after == "" || index(runchars, after) == 0)
            if (boundary_before && boundary_after) exit 0
            pos = start + 1
          }
          exit 1
        }'; then
        anchor_fail+=("$token: line [$original] lacks a maximal-run occurrence")
      fi
      ;;
  esac
done

if [ "$positive" -ne 8 ]; then
  anchor_fail+=("expected 8 positive rows, got $positive")
fi

if [ "${#anchor_fail[@]}" -eq 0 ]; then
  ok 'every positive row carries a resolvable anchor holding its token'
else
  not_ok 'every positive row carries a resolvable anchor holding its token' \
    "${anchor_fail[@]}"
fi

# --- determinism -------------------------------------------------------------

run_scan src
if [ "$STDOUT" = "$main_out" ] && [ "$STATUS" -eq "$main_status" ]; then
  ok 'two runs over the same tree produce identical output'
else
  not_ok 'two runs over the same tree produce identical output' \
    'stdout or status differed between runs'
fi

# --- empty directory ---------------------------------------------------------

run_scan empty
if [ "$STATUS" -eq 1 ] && [ -z "$STDOUT" ] && [ -n "$STDERR" ]; then
  ok 'empty directory exits 1, empty stdout, non-empty stderr'
else
  not_ok 'empty directory exits 1, empty stdout, non-empty stderr' \
    "status: $STATUS" \
    "stdout: [$STDOUT]" \
    "stderr: [$STDERR]"
fi

# --- non-.zig file only ------------------------------------------------------

run_scan onlytxt
if [ "$STATUS" -eq 1 ] && [ -z "$STDOUT" ]; then
  ok 'directory with only a non-.zig file exits 1 with empty stdout'
else
  not_ok 'directory with only a non-.zig file exits 1 with empty stdout' \
    "status: $STATUS" \
    "stdout: [$STDOUT]"
fi

# --- robustness --------------------------------------------------------------

run_scan src_weird
robust_out=$STDOUT
robust_err=$STDERR
robust_status=$STATUS

robust_fail=()
if [ "$robust_status" -ne 0 ]; then
  robust_fail+=("status: $robust_status")
fi
if [ -n "$robust_err" ]; then
  robust_fail+=("stderr: $robust_err")
fi

robust_row() {
  printf '%s\n' "$robust_out" |
    awk -v t="$1" 'NF >= 3 && $1 == t { print $1, $2, $3; exit }'
}

const_row=$(robust_row 'const') || const_row='const missing'
var_row=$(robust_row 'var') || var_row='var missing'
if [ "$const_row" != 'const 1 src_weird/weird.zig:2' ]; then
  robust_fail+=("const row: [$const_row]")
fi
if [ "$var_row" != 'var 1 src_weird/weird.zig:4' ]; then
  robust_fail+=("var row: [$var_row]")
fi

if printf '%s\n%s\n' "$robust_out" "$robust_err" |
  awk '/syntax error|unbound variable|command not found|line [0-9]+:/ { found = 1 } END { exit found ? 0 : 1 }'; then
  robust_fail+=('output contains a crash marker')
fi

if [ "${#robust_fail[@]}" -eq 0 ]; then
  ok 'comment, unterminated literal, multiline content, and char literal survive'
else
  not_ok 'comment, unterminated literal, multiline content, and char literal survive' \
    "${robust_fail[@]}"
fi

# --- argument surface --------------------------------------------------------

run_scan
if [ "$STATUS" -eq 2 ] && [ -z "$STDOUT" ]; then
  ok 'no argument exits 2 with empty stdout'
else
  not_ok 'no argument exits 2 with empty stdout' \
    "status: $STATUS" \
    "stdout: [$STDOUT]"
fi

run_scan "$WORK/onlytxt/note.txt"
if [ "$STATUS" -eq 2 ] && [ -z "$STDOUT" ]; then
  ok 'a path that is not a directory exits 2 with empty stdout'
else
  not_ok 'a path that is not a directory exits 2 with empty stdout' \
    "status: $STATUS" \
    "stdout: [$STDOUT]"
fi

# --- summary -----------------------------------------------------------------

if [ "$failures" -ne 0 ]; then
  printf '%d of %d checks failed\n' "$failures" "$check"
  exit 1
fi
printf 'all %d checks passed\n' "$check"
exit 0
