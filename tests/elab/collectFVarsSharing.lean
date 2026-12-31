module
import Lean

/-! Check the order and sharing of free variables when reusing a collector state across terms. -/

open Lean

@[noinline] private def var (n : Name) := mkFVar ⟨n⟩

#eval show IO Unit from do
  let x := var `x
  let y := var `y
  let z := var `z
  let a := var `a
  let someFVars := mkLet `u x y (mkApp (mkBVar 0) z)
  let shared := (List.range 30).foldl (fun e _ => mkApp e e) someFVars
  let base := collectFVars {} shared
  let alt := collectFVars base (mkApp shared a)
  let excluded := CollectFVars.State.ofFVarSet (({} : FVarIdSet).insert y.fvarId!)
  let e := mkForall `f .default (mkMData {} a)
    (mkLambda `x .default (mkProj `foo 2 shared) (mkApp (var `x) shared))
  let filtered := collectFVars excluded e
  let check (s : CollectFVars.State) (xs : Array Expr) := do
    let ids := xs.map Expr.fvarId!
    unless s.fvarIds == ids && ids.all s.fvarSet.contains do
      throw <| IO.userError "wrong free variables"
  check base #[x,y,z]
  check alt #[x,y,z,a]
  check (collectFVars base e) #[x,y,z,a]
  check filtered #[a,x,z]
  check (CollectFVars.visit (mkConst `f) base) #[x,y,z]
  check (CollectFVars.visit (var `x) base) #[x,y,z]
  unless filtered.fvarSet.contains y.fvarId! && !base.fvarSet.contains a.fvarId! do
    throw <| IO.userError "bad initial state or mutated snapshot"
  let many := (Array.range 128).map (fun i => var (.num `var i))
  let term := mkAppN (mkConst `f) (many ++ many.reverse)
  let result := collectFVars {} term
  check result many
  check (collectFVars result term) many
  check (CollectFVars.visit (var (.num `var 71)) result) many
