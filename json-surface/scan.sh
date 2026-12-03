#!/usr/bin/env bash
# Report which Zig surface constructs a kernel actually uses.
# Usage: tools/zig-surface-scan.sh [kernel/json/zig directory]
# Prints one "count token first-file:line" row per construct, plus the file set.
set -euo pipefail
dir="${1:-}"
if [ -z "$dir" ] || [ ! -d "$dir" ]; then
  echo "usage: $0 <zig-source-directory>" >&2
  exit 2
fi
mapfile -t files < <(find "$dir" -maxdepth 1 -name '*.zig' -type f | sort)
if [ "${#files[@]}" -eq 0 ]; then
  echo "no .zig files under $dir" >&2
  exit 1
fi
echo "## files"
printf '%s\n' "${files[@]}"
echo
echo "## constructs"
tokens=(
  'fn ' 'const ' 'var ' 'struct' 'enum' 'union' 'extern' 'export'
  '@export' '@import' '@intCast' '@truncate' '@bitCast' '@ptrCast'
  '@alignCast' '@sizeOf' '@offsetOf' '@as' '@splat' '@Vector' '@ctz'
  'comptime' 'inline' 'callconv' 'noalias'
  'if ' 'else' 'while' 'for ' 'break' 'continue' 'return' 'try '
  'switch' 'catch' 'orelse' 'defer' 'errdefer' '?*' '?['
)
for t in "${tokens[@]}"; do
  n=0
  first=""
  for f in "${files[@]}"; do
    c=$(grep -cF -- "$t" "$f" || true)
    n=$((n + c))
    if [ -z "$first" ] && [ "$c" -gt 0 ]; then
      first="$f:$(grep -nF -m1 -- "$t" "$f" | cut -d: -f1)"
    fi
  done
  printf '%-10s %5d  %s\n' "$t" "$n" "$first"
done
