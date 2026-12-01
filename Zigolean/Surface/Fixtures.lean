/-
Source fixtures for the admitted surface.

One fixture per admitted form, plus the demonstration kernel from the project
handoff. Each fixture is a complete module source; `allFixtures` enumerates
them by name for the "every fixture parses" sweep.
-/

namespace Zigolean.Surface

namespace Fixtures

/-- The demonstration kernel from the project handoff, verbatim. -/
def demoKernel : String :=
  "fn packNonzero(src: []const u8, dst: []u8) usize {\n" ++
  "    var i: usize = 0;\n" ++
  "    var k: usize = 0;\n" ++
  "    while (i < src.len) {\n" ++
  "        const b = src[i];\n" ++
  "        if (b != 0) {\n" ++
  "            dst[k] = b;\n" ++
  "            k = k + 1;\n" ++
  "        }\n" ++
  "        i = i + 1;\n" ++
  "    }\n" ++
  "    return k;\n" ++
  "}"

/-! ## Types -/

def tyBool : String := "fn f(x: bool) bool { return x; }"

def tyU8 : String := "fn f(x: u8) u8 { return x; }"

def tyU32 : String := "fn f(x: u32) u32 { return x; }"

def tyU64 : String := "fn f(x: u64) u64 { return x; }"

def tyUsize : String := "fn f(x: usize) usize { return x; }"

def tySliceConst : String := "fn f(x: []const u8) []const u8 { return x; }"

def tySliceMut : String := "fn f(x: []u8) []u8 { return x; }"

/-! ## Expressions -/

def intLit : String := "fn f() u64 { return 42; }"

def boolLit : String := "fn f() bool { return true; }"

def varExpr : String := "fn f(x: u64) u64 { return x; }"

def eq : String := "fn f(x: u64, y: u64) bool { return x == y; }"

def ne : String := "fn f(x: u64, y: u64) bool { return x != y; }"

def lt : String := "fn f(x: u64, y: u64) bool { return x < y; }"

def le : String := "fn f(x: u64, y: u64) bool { return x <= y; }"

def gt : String := "fn f(x: u64, y: u64) bool { return x > y; }"

def ge : String := "fn f(x: u64, y: u64) bool { return x >= y; }"

def add : String := "fn f(x: u64, y: u64) u64 { return x + y; }"

def addWrap : String := "fn f(x: u64, y: u64) u64 { return x +% y; }"

def sub : String := "fn f(x: u64, y: u64) u64 { return x - y; }"

def lenExpr : String := "fn f(x: []const u8) usize { return x.len; }"

def indexExpr : String := "fn f(x: []u8) u8 { return x[0]; }"

def subsliceExpr : String := "fn f(x: []u8) []u8 { return x[0..1]; }"

def asExpr : String := "fn f(x: u8) u8 { return @as(u8, x); }"

def intCastExpr : String := "fn f(x: u64) u8 { return @intCast(x); }"

/-! ## Statements -/

def letConstInferred : String := "fn f() u64 { const x = 1; return x; }"

def letConstTyped : String := "fn f() u64 { const x: u64 = 1; return x; }"

def letVarTyped : String := "fn f() u64 { var x: u64 = 1; return x; }"

def letVarInferred : String := "fn f() u64 { var x = 1; return x; }"

def assignLocal : String := "fn f() u64 { var x = 1; x = 2; return x; }"

def assignStore : String := "fn f(x: []u8) u8 { x[0] = 1; return x[0]; }"

def assignStoreChain : String := "fn f(y: []u8) u8 { y[0..1][0] = 1; return y[0]; }"

def nestedBlock : String := "fn f() u64 { { const x = 1; } return 0; }"

def ifNoElse : String := "fn f(x: u64) u64 { if (x == 0) { return 1; } return 2; }"

def ifElse : String := "fn f(x: u64) u64 { if (x == 0) { return 1; } else { return 2; } }"

def elseIf : String :=
  "fn f(x: u64) u64 { if (x == 0) { return 1; } else if (x == 1) { return 2; } else { return 3; } }"

def whileStmt : String :=
  "fn f(x: u64) u64 { while (x < 1) { x = x + 1; } return x; }"

def retStmt : String := "fn f() u64 { return 0; }"

/-! ## Module -/

def twoFunctions : String := "fn a() u64 { return 0; } fn b() u64 { return 1; }"

/-- Every fixture as `(name, source)`, in inventory order: the demo kernel,
the seven type forms, the seventeen expression forms, the thirteen statement
forms, and the two-function module. -/
def allFixtures : Array (String × String) := #[
  ("demoKernel", demoKernel),
  ("tyBool", tyBool),
  ("tyU8", tyU8),
  ("tyU32", tyU32),
  ("tyU64", tyU64),
  ("tyUsize", tyUsize),
  ("tySliceConst", tySliceConst),
  ("tySliceMut", tySliceMut),
  ("intLit", intLit),
  ("boolLit", boolLit),
  ("varExpr", varExpr),
  ("eq", eq),
  ("ne", ne),
  ("lt", lt),
  ("le", le),
  ("gt", gt),
  ("ge", ge),
  ("add", add),
  ("addWrap", addWrap),
  ("sub", sub),
  ("lenExpr", lenExpr),
  ("indexExpr", indexExpr),
  ("subsliceExpr", subsliceExpr),
  ("asExpr", asExpr),
  ("intCastExpr", intCastExpr),
  ("letConstInferred", letConstInferred),
  ("letConstTyped", letConstTyped),
  ("letVarTyped", letVarTyped),
  ("letVarInferred", letVarInferred),
  ("assignLocal", assignLocal),
  ("assignStore", assignStore),
  ("assignStoreChain", assignStoreChain),
  ("nestedBlock", nestedBlock),
  ("ifNoElse", ifNoElse),
  ("ifElse", ifElse),
  ("elseIf", elseIf),
  ("whileStmt", whileStmt),
  ("retStmt", retStmt),
  ("twoFunctions", twoFunctions)
]

end Fixtures

end Zigolean.Surface
