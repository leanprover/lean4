module
import Lean

/-! Check repeated comparisons, differing partners and searches across expression cache growth. -/

open Lean

@[noinline] private def lambdas (n : Nat) (lastName : Name) : Array Expr :=
  (Array.range n).map fun i =>
    mkLambda (if i + 1 == n then lastName else `x) .default (mkConst (.num `T i)) (mkBVar 0)

#eval show IO Unit from do
  for n in #[1, 7, 8, 9, 17, 65, 129, 513] do
    let xs := lambdas n `x
    let ys := lambdas n `y
    let zs := lambdas n `x
    let f := mkConst `f
    let a := mkAppN f (xs ++ xs)
    let b := mkAppN f (ys ++ zs)
    let c := mkAppN f (zs ++ zs)
    unless a.eqv b && !a.equal b && a.equal c do
      throw <| IO.userError s!"incorrect binder comparison at {n}"
    unless (← a.eqvBudgeted b 1000000) == .true && (← a.equalBudgeted b 1000000) == .false &&
        (← a.equalBudgeted c 1000000) == .true do
      throw <| IO.userError s!"incorrect budgeted comparison at {n}"
    let target := mkConst (.num `T (n-1))
    unless a.find? (· == target) == some target && (a.find? (· == mkConst `missing)).isNone do
      throw <| IO.userError s!"incorrect search at {n}"
