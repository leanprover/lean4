/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.InferType
import Lean.Meta.Sym.ExprPtr
import Lean.Meta.AppBuilder

/-!
Construction of `defeqCongr` casts, which tell the kernel where definitional unfolding is needed
when checking a term against an expected type that differs from its type.
-/

namespace Lean.Meta

/--
Returns `e : aType` as a term of type `expected` using `defeqCongr`, so that the kernel compares
`aType` and `expected` lazily. If `ascribe` is true, `e` is wrapped in `@id aType`, so that the
kernel compares exactly `aType`, not the type it infers for `e`.
-/
public def mkDefeqCongr (expected aType e : Expr) (ascribe := true) : MetaM Expr := do
  if Sym.isSameExpr aType expected || aType == expected then return e
  let e ← if ascribe then mkExpectedTypeHint e aType else pure e
  return mkApp2 (mkConst ``defeqCongr [← getLevel expected]) expected e

end Lean.Meta
