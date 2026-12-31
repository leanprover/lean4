module

import Lean

/-! Check projection types with several universe parameters, dependent fields, and a function-valued parameter. -/

open Lean Meta

universe u v
structure Family (α : Type u) (β : α → Type v) where
  x : α
  y : β x
  eq : y = y
  pair : (a : α) × β a
  n : Nat

run_meta do
  let family := mkConst ``Family [0, 1]
  let fn := mkLambda `x .default (mkConst ``Nat) (mkApp (mkConst ``ULift [1, 0]) (mkApp (mkConst ``Fin) (mkBVar 0)))
  let ty := mkApp2 family (mkConst ``Nat) fn
  withLocalDeclD `s ty fun s => do
    let proj (i : Nat) := mkProj ``Family i s
    guard ((← inferType (proj 0)) == mkConst ``Nat)
    guard ((← inferType (proj 1)) == fn.beta #[proj 0])
    guard ((← inferType (proj 2)) == (← mkEq (proj 1) (proj 1)))
    guard (← isDefEq (← inferType (proj 3)) (mkApp2 (mkConst ``Sigma [0, 1]) (mkConst ``Nat) fn))
    guard ((← inferType (proj 4)) == mkConst ``Nat)
    guard (← observing? (inferType (proj 5))).isNone
    guard (← observing? (inferType (mkProj ``Prod 0 s))).isNone
