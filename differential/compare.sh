#!/usr/bin/env bash
# Compare the two observation streams.
#
#   bash differential/compare.sh
#   bash differential/compare.sh --control-word comma    # expected exit 1
#   bash differential/compare.sh --control-frame comma   # expected exit 1
#
# `--control-word <case>` biases the expected slot word by one;
# `--control-frame <case>` xors the parsed stock-Zig `after[0]` guard word with
# 0x100. Both controls are expected to fail the comparison.
set -euo pipefail

cd "$(dirname "$0")/.."

word=
frame=
while [ "$#" -gt 0 ]; do
  case "$1" in
    --control-word)
      [ "$#" -ge 2 ] || { echo "compare: --control-word needs a case" >&2; exit 2; }
      word=$2
      shift 2
      ;;
    --control-frame)
      [ "$#" -ge 2 ] || { echo "compare: --control-frame needs a case" >&2; exit 2; }
      frame=$2
      shift 2
      ;;
    *)
      echo "compare: unknown argument $1" >&2
      exit 2
      ;;
  esac
done

export DIFF_CONTROL_WORD="$word"
export DIFF_CONTROL_FRAME="$frame"

lake env lean --run differential/lean/Compare.lean
