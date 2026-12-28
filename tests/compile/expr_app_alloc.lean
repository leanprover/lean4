module
import Lean.Expr

/-! Check packed application data and field order on deep spines, including reused arguments. -/

open Lean

@[noinline] private def build (f a : Expr) := Expr.app f a

public def main : IO Unit := do
  let mut f := mkConst `head [mkLevelParam `u]
  let args := #[mkSort (mkLevelMVar ⟨`v⟩), mkBVar 1048574, mkFVar ⟨`x⟩, mkMVar ⟨`y⟩,
    mkConst `other, mkNatLit 37]
  for n in [:4096] do
    let a := args[n % args.size]!
    let e := build f a
    let .app g b := e | throw <| IO.userError "wrong tag"
    unless g == f && b == a && e.data == Expr.mkAppData f.data a.data do
      throw <| IO.userError "wrong application fields or metadata"
    f := e
  unless f.data.approxDepth == 255 && f.data.looseBVarRange == 1048575 && f.data.hasFVar &&
      f.data.hasExprMVar && f.data.hasLevelMVar && f.data.hasLevelParam do
    throw <| IO.userError "wrong depth, range or flags"
  let more := args ++ #[mkBVar 254, mkBVar 255, mkBVar 4096, f]
  for left in more do
    for right in more do
      let t := build left right
      unless t.data == Expr.mkAppData left.data right.data do
        throw <| IO.userError "incorrect flags, range or depth"
