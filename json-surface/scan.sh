#!/usr/bin/env bash
# Count the Zig surface constructs a kernel uses.
#
# Usage: json-surface/scan.sh <zig-source-directory>
#
# Prints the sorted .zig file set under <zig-source-directory>, then one row
# per counted construct with its count and the original file:line of its first
# occurrence. Comments, string literals, character literals, and multiline
# string content are removed before counting; every remaining character keeps
# its original 1-based line number.
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: $0 <zig-source-directory>" >&2
  exit 2
fi

dir=$1
if [ ! -d "$dir" ] || [ ! -r "$dir" ]; then
  echo "error: not a readable directory: $dir" >&2
  exit 2
fi

# Normalise a trailing slash off the directory name.
while [ "$dir" != "/" ] && [ "${dir%/}" != "$dir" ]; do
  dir=${dir%/}
done

tmplist=$(mktemp) || {
  echo "error: failed to create a temporary file for the file list" >&2
  exit 2
}
trap 'rm -f "$tmplist"' EXIT

if ! find "$dir" -type f -name '*.zig' -print0 2>/dev/null | LC_ALL=C sort -z > "$tmplist"; then
  echo "error: failed to enumerate .zig files under $dir" >&2
  exit 2
fi

mapfile -d '' -t files < "$tmplist"

if [ "${#files[@]}" -eq 0 ]; then
  echo "no .zig files under $dir" >&2
  exit 1
fi

LC_ALL=C awk '
function row(t, k) {
  nrows++
  rowtok[nrows] = t
  kind[t] = k
}

function formrow(t) {
  row(t, "form")
  nform++
  formtok[nform] = t
}

# Two backslashes as the first non-blank characters start multiline-string
# content; the whole line is content, not source.
function is_multiline(line,   i, n, ch) {
  n = length(line)
  i = 1
  while (i <= n) {
    ch = substr(line, i, 1)
    if (ch != " " && ch != "\t") break
    i++
  }
  return (i <= n && substr(line, i, 1) == "\\" && substr(line, i + 1, 1) == "\\")
}

# Blank out each string and character literal with one space, drop a line
# comment that starts outside a literal, and leave all other characters in
# place. Honours backslash escapes; an unterminated literal runs to end of line.
function strip(line,   out, i, n, ch) {
  out = ""
  n = length(line)
  i = 1
  while (i <= n) {
    ch = substr(line, i, 1)
    if (ch == "\"") {
      out = out " "
      i++
      while (i <= n) {
        ch = substr(line, i, 1)
        if (ch == "\\") i += 2
        else if (ch == "\"") { i++; break }
        else i++
      }
    } else if (ch == SQ) {
      out = out " "
      i++
      while (i <= n) {
        ch = substr(line, i, 1)
        if (ch == "\\") i += 2
        else if (ch == SQ) { i++; break }
        else i++
      }
    } else if (ch == "/" && substr(line, i + 1, 1) == "/") {
      break
    } else {
      out = out ch
      i++
    }
  }
  return out
}

# Non-overlapping occurrences of a plain substring.
function countsub(s, t,   c, p, r) {
  c = 0
  p = 1
  while (1) {
    r = index(substr(s, p), t)
    if (r == 0) break
    c++
    p = p + r + length(t) - 1
  }
  return c
}

BEGIN {
  SQ = sprintf("%c", 39)
  RUNDEF = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_@"

  nrows = 0
  nform = 0
  row("fn", "kw"); row("pub", "kw"); row("const", "kw"); row("var", "kw")
  row("struct", "kw"); row("enum", "kw"); row("union", "kw")
  row("extern", "kw"); row("export", "kw"); row("callconv", "kw")
  row("comptime", "kw"); row("inline", "kw"); row("noalias", "kw")
  row("if", "kw"); row("else", "kw"); row("while", "kw"); row("for", "kw")
  row("break", "kw"); row("continue", "kw"); row("return", "kw"); row("try", "kw")
  row("switch", "kw"); row("catch", "kw"); row("orelse", "kw")
  row("defer", "kw"); row("errdefer", "kw"); row("and", "kw"); row("or", "kw")
  row("@export", "bi"); row("@import", "bi"); row("@intCast", "bi")
  row("@truncate", "bi"); row("@bitCast", "bi"); row("@ptrCast", "bi")
  row("@alignCast", "bi"); row("@sizeOf", "bi"); row("@offsetOf", "bi")
  row("@as", "bi"); row("@splat", "bi"); row("@Vector", "bi"); row("@ctz", "bi")
  row("@compileError", "bi")
  formrow("[*]"); formrow("*const"); formrow("*align"); formrow("?*"); formrow("?[")

  print "## files"
  for (i = 1; i < ARGC; i++) print ARGV[i]
  print ""
  print "## constructs"
}

{
  line = $0
  if (is_multiline(line)) next
  s = strip(line)

  n = length(s)
  i = 1
  while (i <= n) {
    ch = substr(s, i, 1)
    if (index(RUNDEF, ch) > 0) {
      j = i + 1
      while (j <= n && index(RUNDEF, substr(s, j, 1)) > 0) j++
      run = substr(s, i, j - i)
      if (run in kind) {
        count[run]++
        if (!(run in anchor)) anchor[run] = FILENAME ":" FNR
      }
      i = j
    } else {
      i++
    }
  }

  for (k = 1; k <= nform; k++) {
    f = formtok[k]
    c = countsub(s, f)
    if (c > 0) {
      count[f] += c
      if (!(f in anchor)) anchor[f] = FILENAME ":" FNR
    }
  }
}

END {
  for (i = 1; i <= nrows; i++) {
    t = rowtok[i]
    a = (t in anchor) ? anchor[t] : "-"
    printf "%-14s %5d  %s\n", t, count[t] + 0, a
  }
}
' "${files[@]}"
