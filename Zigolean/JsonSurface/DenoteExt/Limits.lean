/-
The admitted and rejected forms of the extended denotation.

This module states the L5 pointer and call subset and supersedes, for
`DenoteExt.denote` only, the L3 limits text that places pointers and calls
outside the denotation. `Zigolean.JsonSurface.Denote.Denote`'s own limits
remain the L3 record and are not edited.

Pointer forms admitted by resolution: `[*]T`, `[*]const T`, `*T`, and
`*const T` over the element types `u8`, `u32`, and `u64`, as parameters and in
local declarations. Pointer arithmetic `p + i`, `p - i` (many-item pointer,
`usize` index), loads `p[i]`, `p.*`, and stores `p[i] = v`, `p.* = v` through
non-const pointers are admitted when the store base is a local identifier of
that pointer type. An aligned pointer `*align(N) T` and any other element type
are `D_TYPE` at the type or element span. Scalar (`u8`, `u32`, `u64`, `usize`,
`bool`) parameters and local declarations remain admitted, as do the L3 slice
types in those positions. A pointer or slice return type is rejected: an
admitted one fails the entry well-formedness check (`D_NON_WF` at the function
span), and an unadmitted element type is `D_TYPE` at its span.

Calls admitted: a call is executable only at a statement root - the whole
initializer of a `const`/`var`, the whole returned value, or the whole
expression statement - and only to a body-carrying function resolved earlier
in source order. The extended machine executes such a call with a call frame:
the callee's parameters are bound in a fresh environment, the caller's
environment and continuation are saved, and the returned value is bound as the
result local that the continuation observes. Recursion is unrepresentable in
the inline callee term and is rejected, as are forward calls, extern calls,
calls to unknown names, calls whose argument count differs from the callee's
parameter count, and nested calls: `D_CALL` at the call expression's span.
Extern signatures are recorded into the module's `externs` table
(`Denote.ExternDecl`) as their surface parameter and return syntax, checked
only for comptime parameters; they are not resolved to core types, and an
extern is never a call target.

The entry of a denoted module is the last body-carrying function in source
order; every body-carrying function is resolved, and earlier functions are
callable. Only the entry is well-formedness-checked (`EFunc.wf`); earlier
resolved functions are type-checked by resolution but not `EFunc.wf`-checked,
so the return-type rejection above applies to the entry alone. A module with
no body-carrying function denotes with no surface body and no entry.
-/

import Zigolean.JsonSurface.DenoteExt.Denote
