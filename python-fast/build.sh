#!/usr/bin/env bash
# Build the standalone fast extension in place. This is a prototype build;
# packaging comes after the builder reaches the performance gate.
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3.12}
CC=${CC:-cc}
INC=$("$PY" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
SUFFIX=$("$PY" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
"$CC" -O3 -std=c99 -fPIC -shared \
  -DYYJSON_DISABLE_UTF8_VALIDATION=1 \
  -I"$INC" -Ivendor/yyjson \
  src/_zigolean_fast.c vendor/yyjson/yyjson.c \
  -o "_zigolean_fast$SUFFIX"
echo "built python-fast/_zigolean_fast$SUFFIX"
