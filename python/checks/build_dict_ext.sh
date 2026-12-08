#!/usr/bin/env bash
# Build the _zigolean_dict extension module into python/checks/_build/.
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "${SCRIPT_DIR}/../.." && pwd)"
cd "$REPO_ROOT"

ZIG="${ZIG:-zig}"
BUILD_DIR="python/checks/_build"
mkdir -p "$BUILD_DIR"

"$ZIG" build-lib -dynamic -fPIC -O ReleaseFast -fstrip \
  -target x86_64-linux-gnu.2.17 -mcpu baseline -lc -fallow-shlib-undefined \
  -femit-bin="$BUILD_DIR/_zigolean_dict.so" \
  python/src/zigolean_dict_ext.zig
