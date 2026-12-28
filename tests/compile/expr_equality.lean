module
import Lean.Expr

/-! Exercise pointer, hash and structural expression comparisons with and without binder information. -/

open Lean

@[noinline] private def same (x y : Expr) : Bool × Bool := (x == y, x.equal y)

public def main (args : List String) : IO Unit := do
  let ty := mkConst ``Nat
  let f := mkLambda `x .default ty (mkBVar 0)
  let g := mkLambda `y .implicit ty (mkBVar 0)
  let h := mkLambda `x .default ty (mkBVar 1)
  for i in [:64] do
    let x := mkNatLit (args.length + i)
    let a := mkApp f x
    let b := mkApp g x
    unless hash a == hash b && same a b == (true, false) &&
        same a a == (true, true) && same a (mkApp h x) == (false, false) &&
        same a (mkApp (mkLambda `x .default ty (mkBVar 0)) x) == (true, true) do
      throw <| IO.userError "incorrect expression equality"
