module
import Lean.Expr

/-! Test the hash and cached flags for constants with multiple and shared universe levels. -/

open Lean

@[noinline] def check (name : Name) (us : List Level) : IO Unit := do
  let expected := Expr.mkData (mixHash 5 <| mixHash (hash name) (hash us)).toUInt32
    0 0 false false (us.any Level.hasMVar) (us.any Level.hasParam)
  unless (Expr.const name us).data == expected && Expr.mkConstData name us == expected do
    throw <| IO.userError "wrong constant data"

public def main : IO Unit := do
  let p := Level.param `u
  let m := Level.mvar ⟨`m⟩
  let levels := [Level.zero, .succ .zero, p, m, .succ m, .imax p m, .max m p]
  for n in [Name.anonymous, `C, `A.B.C, Name.num `A 1] do
    check n []
    for v in levels do
      check n [v]
      for w in levels do
        check n [v,w]
        check n [v,v,w,v,.zero,.succ w]
    check n (List.replicate 2000 p ++ [m])
