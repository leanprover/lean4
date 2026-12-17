/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module


prelude
public import Lean.Meta.Basic
import Lean.Meta.Tactic.Split
import Lean.Meta.Tactic.Refl
import Lean.Meta.DefeqCongr
import Lean.Meta.Tactic.Delta
import Lean.Meta.Tactic.SplitIf
import Lean.Meta.Tactic.Contradiction

/-!
This module contains helpers useful to prove unfolding and/or equational theorems.
-/

namespace Lean.Elab.Eqns
open Meta

public def simpMatch? (mvarId : MVarId) : MetaM (Option MVarId) := do
  let mvarId' ← Split.simpMatchTarget mvarId
  if mvarId != mvarId' then return some mvarId' else return none

/--
Simplify `if-then-expression`s in the goal target.
If `useNewSemantics` is `true`, the flag `backward.split` is ignored.
-/
public def simpIf? (mvarId : MVarId) (useNewSemantics := false) : MetaM (Option MVarId) := do
  let mvarId' ← simpIfTarget mvarId (useDecide := true) (useNewSemantics := useNewSemantics)
  if mvarId != mvarId' then return some mvarId' else return none

/-- Try to close goal using `rfl` with smart unfolding turned off. -/
public def tryURefl (mvarId : MVarId) : MetaM Bool :=
  withOptions (smartUnfolding.set · false) do
    try mvarId.refl; return true catch _ => return false

/--
Unfolds `e`, an unfolding of an application of the structurally recursive `declName`, through
`brecOn` and the auxiliary definitions of `declName` until its head is something else, or the
head `rhsFn` of the right-hand side.
-/
partial def unfoldRecApp (declName : Name) (rhsFn : Expr) (e : Expr) (fuel : Nat := 64) :
    MetaM Expr := do
  let e ← whnfCore e
  let .const c _ := e.getAppFn | return e
  if fuel == 0 || e.getAppFn == rhsFn then return e
  unless declName.isPrefixOf c || c.getString!.startsWith "brecOn" do return e
  let some e' ← unfoldDefinition? e | return e
  unfoldRecApp declName rhsFn e' (fuel - 1)

/--
Proves `lhs = rhs`, where `lhs` is an application of the structurally recursive function
`declName` and `rhs` contains a recursive call, by `Eq.refl u` for the unfolding `u` of `lhs`,
cast with `defeqCongr`. Example (#15987):
```
def f : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f n ((x * 1103515245) % 5)

theorem f.eq_2 (x n : Nat) : f (n+1) x = f n (x * 1103515245 % 5)
```
Here `u` is `(Nat.rec … n).1 (x * 1103515245 % 5)`. The kernel compares `u = u` with
`lhs = rhs` lazily, so it compares `u` with `lhs` and `u` with `rhs`, each of which has a
different head, by ordinary unfolding. It never compares the arguments of two applications of
`f`, such as `x =?= x * 1103515245 % 5`, which would reduce `x * 1103515245` with a free `x`.
-/
public def tryDefeqCongrRefl (mvarId : MVarId) (declName : Name) : MetaM Bool :=
  withOptions (smartUnfolding.set · false) do
    try
      mvarId.withContext do
        let target ← mvarId.getType'
        let_expr f@Eq α lhs rhs := target | throwError "not an equation"
        let lhs ← instantiateMVars lhs
        let rhs ← instantiateMVars rhs
        unless lhs.isAppOf declName && (rhs.find? (·.isConstOf declName)).isSome do
          throwError "not a recursive equation"
        unless (← isDefEq lhs rhs) do throwError "not definitionally equal"
        let some lhs' ← delta? lhs (· == declName) | throwError "cannot unfold"
        let u ← unfoldRecApp declName rhs.getAppFn lhs'
        let refl := mkApp2 (mkConst ``Eq.refl f.constLevels!) α u
        mvarId.assign (← mkDefeqCongr (mkApp3 f α lhs rhs) (mkApp3 f α u u) refl (ascribe := false))
      return true
    catch _ => return false

/-- Delta reduce the equation left-hand-side -/
public def deltaLHS (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let target ← mvarId.getType'
  let some (_, lhs, rhs) := target.eq? | throwTacticEx `deltaLHS mvarId "equality expected"
  let some lhs ← delta? lhs | throwTacticEx `deltaLHS mvarId "failed to delta reduce lhs"
  mvarId.replaceTargetDefEq (← mkEq lhs rhs)

public def tryContradiction (mvarId : MVarId) : MetaM Bool := do
  mvarId.contradictionCore { useDecide := false, genDiseq := true }

partial def whnfAux (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  let f := e.getAppFn
  match f with
  | .proj _ _ s => return mkAppN (f.updateProj! (← whnfAux s)) e.getAppArgs
  | _ => return e

/-- Apply `whnfR` to lhs, return `none` if `lhs` was not modified -/
public def whnfReducibleLHS? (mvarId : MVarId) : MetaM (Option MVarId) := mvarId.withContext do
  let target ← mvarId.getType'
  let some (_, lhs, rhs) := target.eq? | return none
  let lhs' ← whnfAux lhs
  if lhs' != lhs then
    return some (← mvarId.replaceTargetDefEq (← mkEq lhs' rhs))
  else
    return none

end Lean.Elab.Eqns
