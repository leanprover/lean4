module
import Lean.Expr

/-!
Check forward and reverse argument order, ownership and metadata boundaries for shared and fresh applications.
-/

open Lean

@[noinline] def collectVia (collect : Expr → Array Expr) (e : Expr) := collect e

@[noinline] def collectFresh (args : Array Expr) : Array Expr :=
  (mkAppN (mkConst `f) args).getAppArgs

@[noinline] def collectFreshRev (args : Array Expr) : Array Expr :=
  (mkAppN (mkConst `f) args).getAppRevArgs

public def main : IO Unit := do
  let a := mkApp (mkConst `g) (mkConst `a)
  let head := mkMData {} a
  let empty := head.getAppArgs
  unless empty.push a == #[a] && head.getAppRevArgs.push head == #[head] && empty.isEmpty do
    throw <| IO.userError "incorrect result after extending an empty array"
  for n in [0, 1, 2, 3, 31, 32, 257, 8192, 65536] do
    let args := (Array.range n).map fun i => if i % 3 == 0 then a else mkBVar i
    let e := mkAppN head args
    let collected := e.getAppArgs
    let larger := (mkApp e e).getAppArgs
    unless collected == args && collectFresh args == args && larger == args.push e do
      throw <| IO.userError "incorrect argument order"
    let rev := args.reverse
    unless e.getAppRevArgs == rev && collectFreshRev args == rev &&
        collectVia Expr.getAppRevArgs e == rev && (mkApp e e).getAppRevArgs == larger.reverse do
      throw <| IO.userError "incorrect reverse argument order"
    unless collectVia Expr.getAppArgs e == args && e.getAppFn == head do
      throw <| IO.userError "shared application modified"
