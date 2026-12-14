/-
Textual source-anchor checks for the first N3 slice, in the pattern of
`Zigolean.Python.ProofChecks`: `#eval` verifies that every pinned source
expression occurs verbatim in the working Zig files.  This is a preflight for
the by-inspection source relation and is not a Zig parser or semantics; the
whole-file sha256 and blob are verified out of band (`sha256sum`,
`git hash-object`) and recorded in this module's doc comments and the final
report.

`python/src/zigolean_dumps.zig` blob `9087ad1e…`, sha256
`113ba1698843616d5ba54f739a83f26ca2895cd036c8a448fcd90a2ed9fee4b4`;
`python/src/zigolean_json_ext.zig` blob `103fefc8…`, sha256
`c8bf059934f203500cacde914dfc981a98b91210015a569611a6dd923254bdab`.
-/
import Zigolean.Theory.ZigSubset.Encoder.Relation
import Zigolean.Theory.ZigSubset.Encoder.EscapeSource
import Zigolean.Theory.ZigSubset.Encoder.OptionsSource

open Zigolean.Theory.ZigSubset.Encoder
open Zigolean.Python.Dumps
open LeanLLVM.JSON
open ByteString

/-- Anchors in `python/src/zigolean_dumps.zig` for `Options.fromBits`,
`storeWord`, `escape_table`, `writeEscape` and `needsEscape`. -/
def encoderDumpsAnchors : List String :=
  [ "pub const opt_indent_2: u64 = 1;",
    "pub const opt_non_str_keys: u64 = 4;",
    "pub const opt_sort_keys: u64 = 32;",
    "pub const opt_strict_integer: u64 = 64;",
    "pub const opt_append_newline: u64 = 1024;",
    "pub fn fromBits(bits: u64) Options {",
    ".indent_2 = bits & opt_indent_2 != 0,",
    ".non_str_keys = bits & opt_non_str_keys != 0,",
    ".sort_keys = bits & opt_sort_keys != 0,",
    ".strict_integer = bits & opt_strict_integer != 0,",
    ".append_newline = bits & opt_append_newline != 0,",
    "inline fn storeWord(p: [*]u8, word: u64) void {",
    "@as(*align(1) u64, @ptrCast(p)).* = word;",
    "const hex = \"0123456789abcdef\";",
    "const escape_table: [256][8]u8 = blk: {",
    "for (0..256) |i| table[i] = .{ 0, 0, 0, 0, 0, 0, 0, 0 };",
    "for (0..0x20) |i| {",
    "table[i] = .{ '\\\\', 'u', '0', '0', hex[i >> 4], hex[i & 0xf], 0, 6 };",
    "table['\"'] = .{ '\\\\', '\"', 0, 0, 0, 0, 0, 2 };",
    "table['\\\\'] = .{ '\\\\', '\\\\', 0, 0, 0, 0, 0, 2 };",
    "table[0x08] = .{ '\\\\', 'b', 0, 0, 0, 0, 0, 2 };",
    "table[0x09] = .{ '\\\\', 't', 0, 0, 0, 0, 0, 2 };",
    "table[0x0a] = .{ '\\\\', 'n', 0, 0, 0, 0, 0, 2 };",
    "table[0x0c] = .{ '\\\\', 'f', 0, 0, 0, 0, 0, 2 };",
    "table[0x0d] = .{ '\\\\', 'r', 0, 0, 0, 0, 0, 2 };",
    "inline fn writeEscape(p: [*]u8, b: u8) usize {",
    "const row = &escape_table[b];",
    "storeWord(p, @as(*align(1) const u64, @ptrCast(row)).*);",
    "return row[7];",
    "inline fn needsEscape(b: u8) bool {",
    "return escape_table[b][7] != 0;",
    writeEscapeSourceText,
    optionsFromBitsSourceText ]

/-- Anchors in `python/src/zigolean_json_ext.zig` for the dumps option adapter
and snapshot/refcount obligations that remain outside this slice. -/
def adapterAnchors : List String :=
  [ "fn optionFromObject(obj: ?*PyObject) ?json_encode.Options {",
    "return json_encode.Options.fromBits(bits);",
    "const RefSnapshot = struct {",
    "fn snapshotRefs(items: [*]*PyObject, count: usize) EncodeFailure!RefSnapshot {",
    "Py_IncRef(items[i]);",
    "fn releaseRefs(snap: RefSnapshot) void {",
    "Py_DecRef(items[i]);",
    "free(@ptrCast(items));",
    "fn encodeDocument(",
    "error.NeedsSnapshot => {" ]

def anchorsPresent (source : String) (anchors : List String) : Bool :=
  anchors.all (fun (a : String) => a.length > 0 && (source.splitOn a).length > 1)

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  if anchorsPresent dumps encoderDumpsAnchors then
    IO.println s!"N3 source anchors: all {encoderDumpsAnchors.length} occur in python/src/zigolean_dumps.zig"
  else
    let missing := encoderDumpsAnchors.filter
      (fun (a : String) => a.length == 0 || (dumps.splitOn a).length == 1)
    throw (IO.userError s!"N3 dumps source anchors missing: {missing}")
  let ext ← IO.FS.readFile "python/src/zigolean_json_ext.zig"
  if anchorsPresent ext adapterAnchors then
    IO.println s!"N3 adapter anchors: all {adapterAnchors.length} occur in python/src/zigolean_json_ext.zig"
  else
    let missing := adapterAnchors.filter
      (fun (a : String) => a.length == 0 || (ext.splitOn a).length == 1)
    throw (IO.userError s!"N3 adapter anchors missing: {missing}")

/-! ## Statement-wall witnesses -/

/-- A too-strong statement "`writeEscape`'s store footprint is its escape
length" is false: the quote row has escape length 2, and the implementation
stores and initializes 8 bytes. -/
theorem wall_escape_footprint_gt_length :
    rowLen 0x22 = 2 ∧ rowLen 0x22 < 8 ∧
      sourceEscapeRow 0x22 = [0x5C, 0x22, 0, 0, 0, 0, 0, 2] := by
  decide

/-- A too-strong statement "every byte goes through `writeEscape`" is false:
clean `A` (`0x41`) has row length 0 and D1 copies it raw. -/
theorem wall_clean_byte_is_not_writeEscape :
    rowLen 0x41 = 0 ∧ needsEscapeSrc 0x41 = false ∧
      Zigolean.Python.Dumps.escapeByte 0x41 = ByteString.literal [0x41] := by
  exact ⟨witness_escape_table_values.2.2.2.2.2.1,
    by decide, witness_escape_clean_literal⟩

/-- The depth boundary is `1024` open containers, not `1024` refused or
`1025` allowed: the D1 walk refuses an empty container at budget `0` and
accepts it at budget `1`; the abstract `GuardView` contract in
`Obligations.lean` states the corresponding source push boundary. -/
theorem wall_depth_budget_boundary :
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 0 [] 0 =
        .error .depthExceeded ∧
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 1 [] 0 =
        .ok (literal [0x5B, 0x5D]) := by
  decide

#print axioms wall_escape_footprint_gt_length
#print axioms wall_clean_byte_is_not_writeEscape
#print axioms wall_depth_budget_boundary
