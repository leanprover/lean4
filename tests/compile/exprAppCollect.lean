module
import Lean.Expr

/-! Check application argument order, metadata boundaries and ownership after releasing a spine. -/

open Lean

@[noinline] def collect (head : Expr) (xs : Array Expr) : Array Expr :=
  (mkAppN head xs).getAppArgs

public def main : IO Unit := do
  let a := mkApp (mkConst `foo) (mkNatLit (2^100))
  let head := mkMData {} a
  for n in [0, 1, 2, 7, 256, 8193] do
    let xs := (Array.range n).map fun i => if i % 3 == 0 then a else mkNatLit (2^80 + i)
    let e := mkAppN head xs
    let ys := collect head xs
    unless ys == xs && ys == e.getAppArgs && (ys.push head).back! == head &&
        e.getAppFn == head && e.getAppArgs == xs do
      throw <| IO.userError "argument order or ownership changed"
    let zs := (mkAppN a xs).getAppArgs
    unless zs == #[a.appArg!] ++ xs do
      throw <| IO.userError "missed inner argument"
