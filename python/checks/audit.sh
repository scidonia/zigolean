#!/usr/bin/env bash
# Record and check the wheel's identity, tags, and dynamic surface.
set -euo pipefail
whl=${1:?usage: audit.sh <wheel>}
PY=${ZIGOLEAN_PYTHON:?set ZIGOLEAN_PYTHON to a python3.12 executable}
sha256sum "$whl"
entries=$("$PY" -m zipfile -l "$whl")
printf '%s\n' "$entries"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$PY" -m zipfile -e "$whl" "$tmp"
so=$(find "$tmp" -name '*.so' -print -quit)

echo "--- file"
file "$so"
echo "--- dynamic section"
readelf -d "$so" | grep -E 'NEEDED|SONAME|RPATH|RUNPATH' || true
echo "--- undefined symbols"
nm -D --undefined-only "$so" | sort
echo "--- defined leanllvm/llzig symbols (self-contained parser object)"
nm -D --defined-only "$so" | grep -E ' (T|D|B) (leanllvm|llzig)_' || true
echo "--- required glibc symbol versions"
objdump -T "$so" | grep -o 'GLIBC_[0-9.]*' | sort -Vu | tail -1

fail=0
note() { echo "FAIL: $*"; fail=1; }

case "$(basename "$so")" in
  _zigolean_json.cpython-312-x86_64-linux-gnu.so) ;;
  *) note "extension name $(basename "$so") is not the cp312 glibc name" ;;
esac

needed=$(readelf -d "$so" | sed -n 's/.*Shared library: \[\(.*\)\]/\1/p')
if [ "$needed" != "libc.so.6" ]; then
  note "NEEDED is '$needed', expected only libc.so.6"
fi

glibc=$(objdump -T "$so" | grep -o 'GLIBC_[0-9.]*' | sort -Vu | tail -1)
case "$glibc" in
  GLIBC_2.2.5 | GLIBC_2.17) ;;
  *) note "max glibc symbol version is '$glibc', expected at most GLIBC_2.17" ;;
esac

if ! nm -D --defined-only "$so" | grep -q ' T leanllvm_json_tape_flat_zig$'; then
  note "the tape producer symbol is not defined"
fi
if ! nm -D --defined-only "$so" | grep -q ' T PyInit__zigolean_json$'; then
  note "the module initializer PyInit__zigolean_json is not defined"
fi

# Every unresolved symbol is CPython's API or one of the three libc entry
# points the extension names; anything else is a missing link input or a
# leaked dependency.
bad=$(nm -D --undefined-only "$so" | awk '{print $2}' | sed 's/@.*//' \
  | grep -vE '^(Py|_Py)' | grep -vxE 'malloc|free|clock_gettime' || true)
if [ -n "$bad" ]; then
  note "unexpected undefined symbols: $bad"
fi

dist_info="zigolean_json-0.1.0.dist-info"
for member in \
  "zigolean_json/__init__.py" \
  "zigolean_json/_zigolean_json.cpython-312-x86_64-linux-gnu.so" \
  "$dist_info/METADATA" "$dist_info/WHEEL" "$dist_info/RECORD"; do
  if ! printf '%s\n' "$entries" | awk '{print $1}' | grep -qxF "$member"; then
    note "wheel is missing $member"
  fi
done
if ! grep -qx 'Root-Is-Purelib: false' "$tmp/$dist_info/WHEEL"; then
  note "WHEEL does not declare Root-Is-Purelib: false"
fi
if ! grep -qx 'Tag: cp312-cp312-manylinux_2_17_x86_64' "$tmp/$dist_info/WHEEL"; then
  note "WHEEL tag is not cp312-cp312-manylinux_2_17_x86_64"
fi

if [ "$fail" -eq 0 ]; then
  echo "audit: PASS"
else
  echo "audit: FAIL"
  exit 1
fi
