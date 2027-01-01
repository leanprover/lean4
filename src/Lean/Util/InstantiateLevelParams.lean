/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Util.ReplaceExpr

public section

namespace Lean.Expr

/--
Instantiate level parameters
-/
@[specialize] def instantiateLevelParamsCore (s : Name → Option Level) (e : Expr) : Expr :=
  e.replace replaceFn
where
  @[specialize] replaceFn (e : Expr) : Option Expr :=
    if !e.hasLevelParam then e else match e with
    | const _ us => e.updateConst! (us.map fun u => u.substParams s)
    | sort u => e.updateSort! (u.substParams s)
    | _ => none

/--
Native implementation of `instantiateLevelParamsCore (Level.getParamSubst paramNames lvls) e`: the
same traversal and results, without a closure call for every visited node.
-/
@[extern "lean_expr_instantiate_level_params"]
private opaque instantiateLevelParamsImpl (e : @& Expr) (paramNames : @& List Name)
    (lvls : @& List Level) : Expr

/--
Instantiate universe level parameters names `paramNames` with `lvls` in `e`.
If the two lists have different length, the smallest one is used.
-/
def instantiateLevelParams (e : Expr) (paramNames : List Name) (lvls : List Level) : Expr :=
  if !e.hasLevelParam || paramNames.isEmpty || lvls.isEmpty then e else
    instantiateLevelParamsImpl e paramNames lvls

/--
Instantiate universe level parameters names `paramNames` with `lvls` in `e`.
If the two lists have different length, the smallest one is used.
-/
def instantiateLevelParamsNoCache (e : Expr) (paramNames : List Name) (lvls : List Level) : Expr :=
  if !e.hasLevelParam || paramNames.isEmpty || lvls.isEmpty then e else
    instantiateLevelParamsImpl e paramNames lvls

/--
Instantiate universe level parameters names `paramNames` with `lvls` in `e`.
If the two arrays have different length, the smallest one is used.
-/
def instantiateLevelParamsArray (e : Expr) (paramNames : Array Name) (lvls : Array Level) : Expr :=
  if !e.hasLevelParam || paramNames.isEmpty || lvls.isEmpty then e else
    instantiateLevelParamsImpl e paramNames.toList lvls.toList
