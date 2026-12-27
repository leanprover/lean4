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

def deriveToExpr : DerivingHandler :=
  mkInductiveDerivingHandler ``ToExpr do
    let levels ← (← read).indLParams.mapM toToLevelExpr
    let levels ← mkListLit (.const ``Level []) levels
    let params ← (← read).indParams.mapM toToExprExpr
    makeInstancesUsingCtor fun
      | ``ToExpr.toExpr =>
        .cases fun _ cval fields _ _ => do
          let fields ← fields.mapM toToExprExpr
          let res := mkApp2 (.const ``Expr.const []) (toExpr cval.name) levels
          return (params ++ fields).foldl (mkApp2 (.const ``Expr.app [])) res
      | ``ToExpr.toTypeExpr => fun input => do
        let indInfo ← getConstInfoInduct input.induct
        let indices ← (input.typeApp.getAppArgsN indInfo.numIndices).mapM toToExprExpr
        let res := mkApp2 (.const ``Expr.const []) (toExpr input.induct) levels
        return .inline <| (params ++ indices).foldl (mkApp2 (.const ``Expr.app [])) res
      | _ => .unhandled
    return true
where
  toToLevelExpr (u : Level) : DerivingM Expr := do
    let inst ← synthInstanceDeriving (.const ``ToLevel [u])
    return .app (.const ``toLevel [u]) inst

  toToExprExpr (param : Expr) : DerivingM Expr := do
    let type ← inferType param
    if let .sort u ← whnfR type then
      let some u ← decLevel? u
        | throwError "Can't decrement level {u} for type{indentExpr type}"
      let inst ← synthInstanceDeriving (.app (.const ``ToExpr [u]) param)
      return mkApp2 (.const ``toTypeExpr [u]) param inst
    else
      let some u ← getDecLevel? type
        | throwError "Can't decrement level {← getLevel type} for type{indentExpr type}"
      let inst ← synthInstanceDeriving (.app (.const ``ToExpr [u]) type)
      return mkApp3 (.const ``toExpr [u]) type inst param

builtin_initialize registerDerivingHandler ``ToExpr deriveToExpr

end Lean.Meta.Deriving
