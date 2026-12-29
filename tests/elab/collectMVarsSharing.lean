module
import Lean

/-! Check ordering and deduplication of shared and separately allocated metavariables. -/

open Lean

@[noinline] private def var (n : Name) := mkMVar ⟨n⟩

#eval show IO Unit from do
  let xs := (Array.range 128).map fun i => var (.num `m i)
  let a := var `a
  let b := var `b
  let t := mkLet `v a b (mkAppN (mkConst `f) (xs ++ xs.reverse))
  let shared := (List.range 30).foldl (fun e _ => mkApp e e) t
  let base := shared.collectMVars {}
  let expected := (#[a, b] ++ xs).map Expr.mvarId!
  unless base.result == expected do throw <| IO.userError "unexpected order"
  let u := mkLambda `x .default (mkProj `p 0 shared) (mkApp (var `a) (mkMData {} (var `z)))
  let more := u.collectMVars base
  unless more.result == expected.push (var `z).mvarId! && base.result == expected do
    throw <| IO.userError "state sharing"
  unless (CollectMVars.visit (var (.num `m 70)) base).result == expected do
    throw <| IO.userError "repeated metavariable"
