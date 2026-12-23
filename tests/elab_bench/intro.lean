module

import Lean

/-!
Test the cost of a generated `intro` naming all binders in
`∀ x₁ … xₙ : Nat, x₁ = x₁ → … → xₙ = xₙ → xₙ = xₙ`.
-/

open Lean Elab

set_option maxRecDepth 100000

private def introCost (n : Nat) : TermElabM Nat := do
  let eq (i : Nat) := mkNatEq (mkBVar i) (mkBVar i)
  let mut type := eq n
  for _ in [:n] do
    type := mkForall `h .default (eq (n - 1)) type
  for _ in [:n] do
    type := mkForall `x .default (mkConst ``Nat) type
  let names := (Array.range (2 * n)).map fun i => mkIdent ((`x).appendIndexAfter i)
  let stx ← `(by intro $names*; exact $(names.back!))
  let start ← IO.getNumHeartbeats
  let e ← Term.elabTermEnsuringType stx type
  Term.synthesizeSyntheticMVarsNoPostponing
  let cost := (← IO.getNumHeartbeats) - start
  Meta.checkWithKernel (← instantiateMVars e)
  return cost

set_option maxHeartbeats 0 in
run_elab do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 1000 else 300
  let small ← introCost n
  let large ← introCost (2 * n)
  unless large ≤ 3 * small do
    throwError "doubling the number of binders used {large} heartbeats after {small}"
