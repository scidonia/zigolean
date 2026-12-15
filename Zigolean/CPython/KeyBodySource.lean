/-
Source-level denotation for the shipped object-key dispatch `keyBody` in
`python/src/zigolean_json_ext.zig` (`2650-2694`).

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source branch order over the observed type flags and call outcomes: an exact
string key is read through `unicodeSpan` before the non-string-key option is
consulted; a non-string key is refused unless `non_str_keys` is set; bool,
None, long and float keys then produce their text; only after those does the
capability gate return `NeedsSnapshot` when the walk is not Python-capable;
the datetime date/datetime/time adapters, UUID adapter and enum subtype check
run in source order; and any unmatched key or failed adapter call yields the
corresponding `PyFailure` or `NonStringKeyType` refusal.  The CPython attribute
and subtype call semantics remain the external X4 boundary;
`Encoder.Checks` verifies the source pin anchor and digest shape.
-/
import Zigolean.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.CPython

open Zigolean.Theory.ZigSubset.Encoder

/-- Exact text of `keyBody`
(`python/src/zigolean_json_ext.zig:2650-2694`),
sha256 `d28ca5429037ce5f5ce3a528eafcb5c2fd9be9d1c062178990705127e719830f`. -/
def keyBodySourceText : String :=
  "fn keyBody(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    key: *PyObject,\n" ++
  "    scratch: *[json_encode.key_text_cap]u8,\n" ++
  ") EncodeFailure!KeyBody {\n" ++
  "    const t = key.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {\n" ++
  "        return .{ .text = unicodeSpan(key) orelse return error.PyFailure };\n" ++
  "    }\n" ++
  "    if (!ctx.enc.opts.non_str_keys) {\n" ++
  "        setOffender(ctx, key);\n" ++
  "        return error.NonStringKey;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyBool_Type))) {\n" ++
  "        return .{ .text = if (key == &_Py_TrueStruct) \"true\" else \"false\" };\n" ++
  "    }\n" ++
  "    if (key == &_Py_NoneStruct) return .{ .text = \"null\" };\n" ++
  "    if (typeIs(t, @ptrCast(&PyLong_Type))) return .{ .text = try intKeyText(key, scratch) };\n" ++
  "    if (typeIs(t, @ptrCast(&PyFloat_Type))) {\n" ++
  "        const head: *const PyFloatPrefix = @ptrCast(key);\n" ++
  "        return .{ .text = try json_encode.keyFloatText(scratch, head.ob_fval) };\n" ++
  "    }\n" ++
  "    // These key forms read the object through Python (a datetime offset, a\n" ++
  "    // UUID string, an Enum value); the snapshot-free walk stops first.\n" ++
  "    if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "    if (datetime_types[0]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .date) };\n" ++
  "    }\n" ++
  "    if (datetime_types[1]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .datetime) };\n" ++
  "    }\n" ++
  "    if (datetime_types[2]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .time) };\n" ++
  "    }\n" ++
  "    if (uuid_type) |u| {\n" ++
  "        if (typeIs(t, u)) return .{ .text = try uuidKeyBody(scratch, key) };\n" ++
  "    }\n" ++
  "    if (enum_enum) |e| {\n" ++
  "        if (t) |known| {\n" ++
  "            if (PyType_IsSubtype(@ptrCast(@alignCast(known)), e) != 0) return enumKeyBody(ctx, key, scratch);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    setOffender(ctx, key);\n" ++
  "    return error.NonStringKeyType;\n" ++
  "}\n"

def keyBodySha256 : String :=
  "d28ca5429037ce5f5ce3a528eafcb5c2fd9be9d1c062178990705127e719830f"

theorem keyBodySource_pin_shape : keyBodySha256.length = 64 := by decide

/-- The returned key body: its text and whether the text owns a Python
reference (the enum-key route may hand one back). -/
structure KeyBodyResult where
  text : String
  owned : Bool := false
deriving Repr, DecidableEq

/-- The observed type flags and call outcomes `keyBody` branches on.  Adapter
matches are false when the cached adapter type is absent. -/
structure KeyBodyObs where
  unicodeType : Bool
  nonStrKeys : Bool
  nonStringKeyName : String
  boolType : Bool
  trueAddrMatch : Bool
  noneAddrMatch : Bool
  longType : Bool
  floatType : Bool
  pythonCapable : Bool
  dateMatch : Bool
  datetimeMatch : Bool
  timeMatch : Bool
  uuidMatch : Bool
  enumTypePresent : Bool
  enumSubtype : Bool
  unicodeSpan : Option String
  intKey : Except SourceError String
  floatKey : Except SourceError String
  dateKey : Except SourceError String
  datetimeKey : Except SourceError String
  timeKey : Except SourceError String
  uuidKey : Except SourceError String
  enumKey : Except SourceError KeyBodyResult
deriving Repr

def textResult (r : Except SourceError String) : Except SourceError KeyBodyResult :=
  match r with
  | .ok s => .ok { text := s, owned := false }
  | .error e => .error e

/-- Source `keyBody` dispatch in source order. -/
def keyBodySource (o : KeyBodyObs) : Except SourceError KeyBodyResult :=
  if o.unicodeType then
    match o.unicodeSpan with
    | some s => .ok { text := s, owned := false }
    | none => .error .pyFailure
  else if o.nonStrKeys = false then
    .error (.nonStringKey o.nonStringKeyName)
  else if o.boolType then
    .ok { text := (if o.trueAddrMatch then "true" else "false"), owned := false }
  else if o.noneAddrMatch then
    .ok { text := "null", owned := false }
  else if o.longType then
    textResult o.intKey
  else if o.floatType then
    textResult o.floatKey
  else if o.pythonCapable = false then
    .error .needsSnapshot
  else if o.dateMatch then
    textResult o.dateKey
  else if o.datetimeMatch then
    textResult o.datetimeKey
  else if o.timeMatch then
    textResult o.timeKey
  else if o.uuidMatch then
    textResult o.uuidKey
  else if (o.enumTypePresent && o.enumSubtype) = true then
    o.enumKey
  else
    .error .nonStringKeyType

/-- An exact string key is handled first, before the `non_str_keys` gate, and
its missing span is `error.PyFailure`. -/
theorem keyBodySource_string (o : KeyBodyObs) (huni : o.unicodeType = true) :
    keyBodySource o =
      match o.unicodeSpan with
      | some s => .ok { text := s, owned := false }
      | none => .error .pyFailure := by
  unfold keyBodySource
  simp [huni]

/-- Without `OPT_NON_STR_KEYS`, every non-string key is the `NonStringKey`
refusal before any other type test or adapter call. -/
theorem keyBodySource_non_str_refused (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = false) :
    keyBodySource o = .error (.nonStringKey o.nonStringKeyName) := by
  unfold keyBodySource
  simp [huni, hnon]

/-- With the flag set, bool and None keys produce their fixed spellings. -/
theorem keyBodySource_bool (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = true) :
    keyBodySource o =
      .ok { text := (if o.trueAddrMatch then "true" else "false"), owned := false } := by
  unfold keyBodySource
  simp [huni, hnon, hbool]

theorem keyBodySource_none (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = true) :
    keyBodySource o = .ok { text := "null", owned := false } := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone]

/-- Long and float keys delegate to their text helpers in source order. -/
theorem keyBodySource_long (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = false) (hlong : o.longType = true) :
    keyBodySource o = textResult o.intKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong]

theorem keyBodySource_float (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = false) (hlong : o.longType = false)
    (hfloat : o.floatType = true) :
    keyBodySource o = textResult o.floatKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat]

/-- A non-scalar key in a snapshot-free walk stops with `NeedsSnapshot`
before any adapter attribute or subtype call. -/
theorem keyBodySource_needs_snapshot (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = false) :
    keyBodySource o = .error .needsSnapshot := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap]

/-- The adapter dispatch order: date, datetime, time, UUID, enum. -/
theorem keyBodySource_date (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = true) :
    keyBodySource o = textResult o.dateKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate]

theorem keyBodySource_datetime (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = true) :
    keyBodySource o = textResult o.datetimeKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt]

theorem keyBodySource_time (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = false) (htime : o.timeMatch = true) :
    keyBodySource o = textResult o.timeKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt, htime]

theorem keyBodySource_uuid (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = false) (htime : o.timeMatch = false)
    (huuid : o.uuidMatch = true) :
    keyBodySource o = textResult o.uuidKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt, htime, huuid]

theorem keyBodySource_enum (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = false) (htime : o.timeMatch = false)
    (huuid : o.uuidMatch = false) (henumT : o.enumTypePresent = true)
    (henumS : o.enumSubtype = true) :
    keyBodySource o = o.enumKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt, htime,
    huuid, henumT, henumS]

/-- An unmatched non-scalar key is refused as `NonStringKeyType`. -/
theorem keyBodySource_unmatched (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = false) (htime : o.timeMatch = false)
    (huuid : o.uuidMatch = false)
    (henum : (o.enumTypePresent && o.enumSubtype) = false) :
    keyBodySource o = .error .nonStringKeyType := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt, htime,
    huuid, henum]

/-- An enum subclass check requires both the present object type and a nonzero
subtype result; without them the key falls through to the refusal. -/
theorem keyBodySource_enum_missing_type (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hcap : o.pythonCapable = true) (hdate : o.dateMatch = false)
    (hdt : o.datetimeMatch = false) (htime : o.timeMatch = false)
    (huuid : o.uuidMatch = false) (hnotT : o.enumTypePresent = false) :
    keyBodySource o = .error .nonStringKeyType := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hcap, hdate, hdt, htime,
    huuid, hnotT]

#print axioms keyBodySource_pin_shape
#print axioms keyBodySource_string
#print axioms keyBodySource_non_str_refused
#print axioms keyBodySource_bool
#print axioms keyBodySource_none
#print axioms keyBodySource_long
#print axioms keyBodySource_float
#print axioms keyBodySource_needs_snapshot
#print axioms keyBodySource_date
#print axioms keyBodySource_datetime
#print axioms keyBodySource_time
#print axioms keyBodySource_uuid
#print axioms keyBodySource_enum
#print axioms keyBodySource_unmatched
#print axioms keyBodySource_enum_missing_type

end Zigolean.CPython
