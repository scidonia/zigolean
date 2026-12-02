#!/usr/bin/env bash
# Behavior check for the P9 native artifact and ABI evidence.
#
# From the repository root the scenario asserts, in order: every required
# artifact is present; every recorded program, fixture, harness, reference and
# self hash matches the manifest; the toolchain identity matches the recorded
# backend; the driver module and its imports are built in the tree; two renders
# of the packaged module are byte-identical and match the
# recorded IR hash; two object and binary builds in separate directories with
# the fixed relative names are byte-identical and match the recorded object and
# binary hashes; the C and Zig layout probes hold; the natively linked binary
# and the kernel reference driver agree on all four fixtures; an order-swapped
# reference is rejected by the same comparator; and a one-byte-mutated IR does
# not match its recorded hash. It prints the ABI probe line, the native fixture
# lines, both control results and PASS, and exits nonzero naming the first failed
# check with its observed and expected values.
#
# The Lean toolchain comes from ZIGOLEAN_LAKE_CMD and the Zig driver from
# ZIGOLEAN_ZIG, falling back to PATH and then the pinned store paths.

set -u
set -o pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 1

manifest=tests/native/manifest.tsv
fail() {
  printf 'p9-native: FAIL: %s\n' "$*" >&2
  exit 1
}

# 1. Required artifacts, before any build. The ABI module is named first so an
# absent artifact is reported by name rather than as a downstream build error.
for required in \
  Zigolean/Artifact/Pointer/ABI.lean \
  Zigolean/Artifact/Pointer/Module.lean \
  Zigolean/Artifact/Pointer/Driver.lean \
  docs/abi/node-layout.md \
  docs/abi/native-correspondence.md \
  "$manifest"; do
  [ -f "$required" ] || fail "missing required artifact: $required"
done

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Toolchain discovery: explicit override, then PATH, then the pinned store path.
ZIG=${ZIGOLEAN_ZIG:-}
if [ -z "$ZIG" ]; then
  ZIG=$(command -v zig 2>/dev/null || true)
fi
if [ -z "$ZIG" ]; then
  for candidate in /nix/store/*-zig-0.17.1/bin/zig; do
    if [ -x "$candidate" ]; then ZIG=$candidate; break; fi
  done
fi
[ -n "$ZIG" ] && [ -x "$ZIG" ] || fail "zig executable not found; set ZIGOLEAN_ZIG"

LAKE_CMD=${ZIGOLEAN_LAKE_CMD:-}
if [ -z "$LAKE_CMD" ]; then
  LAKE_CMD=$(command -v lake 2>/dev/null || true)
fi
if [ -z "$LAKE_CMD" ]; then
  for candidate in /nix/store/*-lean4-4.35.0/bin/lake; do
    if [ -x "$candidate" ]; then LAKE_CMD=$candidate; break; fi
  done
fi
[ -n "$LAKE_CMD" ] && [ -x "$LAKE_CMD" ] ||
  fail "lake executable not found; set ZIGOLEAN_LAKE_CMD"

manifest_value() { # kind name
  local kind=$1 name=$2 out
  out=$(awk -F'\t' -v k="$kind" -v n="$name" \
    '$1 == k && $2 == n { print $3 }' "$manifest")
  [ -n "$out" ] || return 1
  printf '%s\n' "$out"
}

check_file_hash() { # kind path
  local kind=$1 path=$2 expected actual
  expected=$(manifest_value "$kind" "$path") ||
    fail "manifest: no $kind hash row for $path"
  [ -f "$path" ] || fail "missing required artifact: $path"
  actual=$(sha256sum "$path" | awk '{print $1}')
  [ "$actual" = "$expected" ] ||
    fail "$kind hash for $path: observed $actual, expected $expected"
}

# 2. Program, fixture, harness, reference and self hashes.
for program in \
  Zigolean/Lowering/Reverse/Basic.lean \
  Zigolean/Artifact/Pointer/ABI.lean \
  Zigolean/Artifact/Pointer/Module.lean \
  Zigolean/Artifact/Pointer/Driver.lean; do
  check_file_hash program "$program"
done
for fixture in \
  tests/fixtures/list/Empty.lean \
  tests/fixtures/list/Singleton.lean \
  tests/fixtures/list/Repeated.lean \
  tests/fixtures/list/Noncontiguous.lean; do
  check_file_hash fixture "$fixture"
done
for harness in \
  tests/native/harness.c \
  tests/native/node_abi.c \
  tests/native/node_layout.zig; do
  check_file_hash harness "$harness"
done
check_file_hash reference tests/native/ReferenceDriver.lean
check_file_hash check tools/checks/p9-native.sh

# 3. Backend identity against the manifest.
zig_path_observed=$(realpath "$ZIG")
zig_path_expected=$(manifest_value backend zig-path) ||
  fail "manifest: no backend zig-path row"
[ "$zig_path_observed" = "$zig_path_expected" ] ||
  fail "backend zig-path: observed $zig_path_observed, expected $zig_path_expected"

zig_version_observed=$("$ZIG" version | head -n 1)
zig_version_expected=$(manifest_value backend zig-version) ||
  fail "manifest: no backend zig-version row"
[ "$zig_version_observed" = "$zig_version_expected" ] ||
  fail "backend zig-version: observed $zig_version_observed, expected $zig_version_expected"

printf 'int p9_target_probe;\n' > "$work/target-probe.c"
target_observed=$("$ZIG" cc -v -fsyntax-only "$work/target-probe.c" 2>&1 |
  sed -n 's/^Target: //p' | head -n 1)
target_expected=$(manifest_value backend target) ||
  fail "manifest: no backend target row"
[ -n "$target_observed" ] && [ "$target_observed" = "$target_expected" ] ||
  fail "backend target: observed '$target_observed', expected '$target_expected'"

compile_command_expected=$(manifest_value backend compile-command) ||
  fail "manifest: no backend compile-command row"
[ "$compile_command_expected" = "zig cc -O2 -std=c11" ] ||
  fail "backend compile-command: observed '$compile_command_expected', expected 'zig cc -O2 -std=c11'"

link_command_expected=$(manifest_value backend link-command) ||
  fail "manifest: no backend link-command row"
[ "$link_command_expected" = "zig cc -O2 -std=c11 -Wl,--build-id=none -s" ] ||
  fail "backend link-command: observed '$link_command_expected', expected 'zig cc -O2 -std=c11 -Wl,--build-id=none -s'"

lean_version_observed=$("$LAKE_CMD" env lean --version 2>/dev/null | head -n 1 |
  sed -n 's/.*version \([0-9][0-9.]*\).*/\1/p')
lean_version_expected=$(manifest_value backend lean-version) ||
  fail "manifest: no backend lean-version row"
[ -n "$lean_version_observed" ] && [ "$lean_version_observed" = "$lean_version_expected" ] ||
  fail "backend lean-version: observed '$lean_version_observed', expected '$lean_version_expected'"

leanllvm_rev_observed=$(sed -n 's/.*rev = "\([0-9a-f]\{40\}\)".*/\1/p' lakefile.toml | head -n 1)
leanllvm_rev_expected=$(manifest_value backend leanllvm-rev) ||
  fail "manifest: no backend leanllvm-rev row"
[ -n "$leanllvm_rev_observed" ] && [ "$leanllvm_rev_observed" = "$leanllvm_rev_expected" ] ||
  fail "backend leanllvm-rev: observed '$leanllvm_rev_observed', expected '$leanllvm_rev_expected'"

# 4. Build the driver module and its imports, so the render does not depend on
# prior build state in the tree.
"$LAKE_CMD" build Zigolean.Artifact.Pointer.Driver \
  > "$work/build.out" 2> "$work/build.err" || {
  echo "--- driver build stdout ---" >&2; cat "$work/build.out" >&2
  echo "--- driver build stderr ---" >&2; cat "$work/build.err" >&2
  fail "build of Zigolean.Artifact.Pointer.Driver failed"
}

# 5. Two IR renders, byte-identical and matching the recorded IR hash. Lean
# reports module errors on stdout, which is the IR redirect, so a failure shows
# both captured streams.
"$LAKE_CMD" env lean --run Zigolean/Artifact/Pointer/Driver.lean \
  > "$work/ir-one.ll" 2> "$work/ir-one.err" || {
  echo "--- IR render one stdout ---" >&2; cat "$work/ir-one.ll" >&2
  echo "--- IR render one stderr ---" >&2; cat "$work/ir-one.err" >&2
  fail "IR render one failed"
}
"$LAKE_CMD" env lean --run Zigolean/Artifact/Pointer/Driver.lean \
  > "$work/ir-two.ll" 2> "$work/ir-two.err" || {
  echo "--- IR render two stdout ---" >&2; cat "$work/ir-two.ll" >&2
  echo "--- IR render two stderr ---" >&2; cat "$work/ir-two.err" >&2
  fail "IR render two failed"
}
cmp -s "$work/ir-one.ll" "$work/ir-two.ll" || {
  echo "--- render one ---" >&2; cat "$work/ir-one.ll" >&2
  echo "--- render two ---" >&2; cat "$work/ir-two.ll" >&2
  fail "IR renders differ between the two runs"
}

grep -q '^define ptr @reverse(' "$work/ir-one.ll" ||
  fail "IR: no 'define ptr @reverse(' line in the rendered module"
getelementptr_count=$(grep -c 'getelementptr i8, ptr %r1, i64 8' "$work/ir-one.ll")
[ "$getelementptr_count" = "2" ] ||
  fail "IR: observed $getelementptr_count field-address getelementptr lines, expected 2"

ir_expected=$(manifest_value ir p9-reverse.ll) ||
  fail "manifest: no ir hash row for p9-reverse.ll"
ir_observed=$(sha256sum "$work/ir-one.ll" | awk '{print $1}')
[ "$ir_observed" = "$ir_expected" ] ||
  fail "IR hash for p9-reverse.ll: observed $ir_observed, expected $ir_expected"

# 6. Two object and binary builds in separate directories, fixed relative names.
build_artifacts() { # dir
  local dir=$1
  mkdir -p "$dir/tests/native" || return 1
  cp "$work/ir-one.ll" "$dir/p9-reverse.ll" || return 1
  cp "$root/tests/native/harness.c" "$dir/tests/native/harness.c" || return 1
  ( cd "$dir" && "$ZIG" cc -O2 -c p9-reverse.ll -o p9-reverse.o ) || return 1
  ( cd "$dir" &&
    "$ZIG" cc -O2 -std=c11 -Wl,--build-id=none -s \
      p9-reverse.o tests/native/harness.c -o p9-native ) || return 1
  sha256sum "$dir/p9-reverse.o" "$dir/p9-native" |
    awk '{print $1}' > "$dir/hashes" || return 1
}

build_artifacts "$work/one" || fail "artifact build failed in the first directory"
build_artifacts "$work/two" || fail "artifact build failed in the second directory"

mapfile -t hashes_one < "$work/one/hashes"
mapfile -t hashes_two < "$work/two/hashes"
obj_one=${hashes_one[0]}
bin_one=${hashes_one[1]}
obj_two=${hashes_two[0]}
bin_two=${hashes_two[1]}

obj_expected=$(manifest_value object p9-reverse.o) ||
  fail "manifest: no object hash row for p9-reverse.o"
bin_expected=$(manifest_value binary p9-native) ||
  fail "manifest: no binary hash row for p9-native"

[ "$obj_one" = "$obj_two" ] ||
  fail "object p9-reverse.o: first build $obj_one, second build $obj_two"
[ "$obj_one" = "$obj_expected" ] ||
  fail "object p9-reverse.o: observed $obj_one, expected $obj_expected"
[ "$bin_one" = "$bin_two" ] ||
  fail "binary p9-native: first build $bin_one, second build $bin_two"
[ "$bin_one" = "$bin_expected" ] ||
  fail "binary p9-native: observed $bin_one, expected $bin_expected"

# 7. C ABI probe, exact measured line.
"$ZIG" cc -O2 -std=c11 tests/native/node_abi.c -o "$work/node_abi" ||
  fail "C ABI probe failed to compile"
abi_line=$("$work/node_abi") || fail "C ABI probe exited nonzero"
[ "$abi_line" = "payload=0 next=8 size=16 align=8 ptr=8" ] ||
  fail "C ABI probe: observed '$abi_line', expected 'payload=0 next=8 size=16 align=8 ptr=8'"

# 8. Zig layout probe, its comptime assertions are the check.
"$ZIG" build-exe tests/native/node_layout.zig -femit-bin="$work/node_layout" ||
  fail "Zig layout probe failed its comptime assertions"
"$work/node_layout" || fail "Zig layout probe exited nonzero"

# 9. Native binary against the kernel reference, byte-identical for all fixtures.
"$work/one/p9-native" > "$work/native.out" 2> "$work/native.err" ||
  { cat "$work/native.err" >&2; fail "native binary exited nonzero"; }
"$LAKE_CMD" env lean --run tests/native/ReferenceDriver.lean \
  > "$work/reference.out" 2> "$work/reference.err" ||
  { cat "$work/reference.err" >&2; fail "kernel reference driver failed"; }
if ! cmp -s "$work/native.out" "$work/reference.out"; then
  diff -u "$work/reference.out" "$work/native.out" >&2
  fail "native output differs from the kernel reference"
fi

# 10. Order-swap control: the same comparator must reject the swapped post.
cp "$work/reference.out" "$work/swapped.out" ||
  fail "control: could not copy the reference output"
grep -qx 'noncontiguous reverse \[9, 7\]' "$work/swapped.out" ||
  fail "control: reference has no 'noncontiguous reverse [9, 7]' line to swap"
sed -i 's/^noncontiguous reverse \[9, 7\]$/noncontiguous reverse [7, 9]/' \
  "$work/swapped.out" || fail "control: could not build the swapped reference"
if cmp -s "$work/native.out" "$work/swapped.out"; then
  fail "control: order-swapped reference was accepted by the comparator"
fi

# 11. Hash control: a one-byte-mutated IR must not match the recorded hash.
cp "$work/ir-one.ll" "$work/mutated.ll" || fail "control: could not copy the IR"
printf 'X' | dd of="$work/mutated.ll" bs=1 seek=0 conv=notrunc status=none ||
  fail "control: could not mutate the IR"
mutated_hash=$(sha256sum "$work/mutated.ll" | awk '{print $1}')
[ "$mutated_hash" != "$ir_expected" ] ||
  fail "control: mutated IR still matches the recorded hash $ir_expected"

printf '%s\n' "$abi_line"
cat "$work/native.out"
printf 'control order-swap rejected\n'
printf 'control mutated-ir rejected\n'
printf 'PASS\n'
