/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Attributes

public section

namespace Lean

builtin_initialize computedGotoAttr : TagAttribute ←
  registerTagAttribute `computed_goto "instruct the C backend to compile each `match` on an inductive type in the function to a jump through a table of label addresses"

partial def hasComputedGotoAttribute (env : Environment) (n : Name) : Bool :=
  computedGotoAttr.hasTag env n || (n.isInternal && hasComputedGotoAttribute env n.getPrefix)

end Lean
