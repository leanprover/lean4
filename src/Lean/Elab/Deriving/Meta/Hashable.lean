/-
Copyright (c) 2026 Robin Arnez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Arnez
-/
module

prelude
public import Lean.Elab.Deriving.Meta.Util

public section

namespace Lean.Meta.Deriving

open Lean Elab Command

def deriveHashable : DerivingHandler :=
  mkInductiveDerivingHandler ``Hashable do
    deriveTransformationInstPerConstructor fun ival cval fields _ctorApp => do
      let mut hash? : Option Expr := none
      unless ival.ctors matches [_] do
        hash? := toExpr cval.cidx.toUInt64
      for field in fields do
        let type ← inferType field
        let u ← getLevel type
        if u.isAlwaysZero then
          continue
        let inst ← synthInstanceDeriving (.app (.const ``Hashable [u]) type)
        let fieldHash := mkApp3 (.const ``hash [u]) type inst field
        if let some hash := hash? then
          hash? := mkApp2 (.const ``mixHash []) hash fieldHash
        else
          hash? := fieldHash
      return hash?.getD (toExpr (0 : UInt64))

builtin_initialize
  registerDerivingHandler ``Hashable deriveHashable
  registerTraceClass `Elab.Deriving.hashable
