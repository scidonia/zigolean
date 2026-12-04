/-
The source/memory model for the extern call identity: the pinned-call argument
AST, the concrete layout memory and its T3 `Mem` bridge, the site constructions
and derived memory preconditions, the `walkBody`/`scalarAt` model pre/outcome
theorems, and the concrete witness.

This module only imports the others; it declares nothing.
-/
import Zigolean.ParserProof.SourceModel.Ast
import Zigolean.ParserProof.SourceModel.Layout
import Zigolean.ParserProof.SourceModel.Sites
import Zigolean.ParserProof.SourceModel.WalkBody
import Zigolean.ParserProof.SourceModel.ScalarAt
import Zigolean.ParserProof.SourceModel.Witness
