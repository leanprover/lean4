module
import Lean

/-! Check that cached and skipped expression leaves stay alive when a temporary root is dropped. -/

open Lean

private def leaves (k : Nat) : Array Expr := #[
  mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`m⟩, mkSort (.param `u), mkConst `c [.param `u],
  mkNatLit k, mkApp (mkConst `g) (mkBVar 0), mkProj `P 1 (mkBVar 0),
  mkLambda `a .default (mkSort .zero) (mkBVar 1),
  mkForall `a .default (mkSort .zero) (mkBVar 1),
  mkLet `a (mkSort .zero) (mkBVar 0) (mkBVar 1), .mdata {} (mkBVar 0)]

private def tree (k : Nat) :=
  let xs := leaves k
  mkAppN (mkConst `f) (xs ++ xs)

run_meta do
  for k in [:50] do
    let t := (tree k).instantiate1 (mkNatLit k)
    let t := t.instantiateLevelParams [`u] [.zero]
    let t := t.replace fun e => if e == mkNatLit k then some (mkConst `v) else none
    let ys := t.getAppArgs
    let n := (leaves k).size
    unless ys.size == 2*n && ys[0]! == mkConst `v && ys[3]! == mkSort .zero do
      throwError "incorrect traversal"
    for i in [:n] do
      unless ys[i]! == ys[n+i]! do throwError "changed expression at {i}"
