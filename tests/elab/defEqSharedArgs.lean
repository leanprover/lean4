module
import Lean
import all Lean.Meta.ExprDefEq

/-! Test matching applications with repeated arguments, including postponed implicit constraints. -/

open Lean Meta

inductive Box (α : Type) [Inhabited α] (x : α) (y : α) : Type where
  | mk

run_meta do
  let nat := mkConst ``Nat
  let zero := mkNatLit 0
  let one := mkNatLit 1
  let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) nat)
  let f := mkConst ``Box
  let xs := #[nat, inst, zero, zero]
  let test (a b : Array Expr) (expected : Bool) := do
    unless (← isDefEqArgs f a b) == expected do throwError "incorrect argument comparison"
  test xs xs true
  test xs (xs.set! 3 one) false
  test (xs.set! 2 one) xs false
  test xs xs.pop false
  let m ← mkFreshExprMVar nat
  test (xs.set! 2 m) (xs.set! 2 m) true
  if ← m.mvarId!.isAssigned then throwError "assigned identical arguments"
  test (xs.set! 2 m) (xs.set! 2 one) true
  unless (← instantiateMVars m) == one do throwError "skipped an explicit argument"
  let t ← mkFreshExprMVar (mkSort 1)
  test (xs.set! 0 t) xs true
  unless (← instantiateMVars t) == nat do throwError "skipped an implicit argument"
  let i ← mkFreshExprMVar (← inferType inst)
  test xs (xs.set! 1 i) true
  unless (← instantiateMVars i) == inst do throwError "skipped an instance argument"
