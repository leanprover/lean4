module
import Lean

/-! Exercise expression visitors with zero, one, and multiple captured arguments. -/

open Lean

@[noinline] private def matchesName (name : Name) (e : Expr) := e.isConstOf name

@[noinline] private def visit (name : Name) (e : Expr) : Expr.FindStep :=
  if e.isConstOf name then .found else .visit

@[noinline] private def replaceConst (name : Name) (value e : Expr) : Option Expr :=
  if e.isConstOf name then some value else none

public def main (args : List String) : IO Unit := do
  let name := Name.num `x args.length
  let x := mkConst name
  let y := mkFVar ⟨`y⟩
  let e := mkApp2 (mkConst `f) (mkBVar 0) x
  let p := matchesName name
  let q := visit name
  let r := replaceConst name y
  for _ in [:100] do
    unless e.find? Expr.isBVar == some (mkBVar 0) && e.find? p == some x &&
        e.findExt? q == some x && e.replace r == mkApp2 (mkConst `f) (mkBVar 0) y do
      throw <| IO.userError "unexpected traversal result"
