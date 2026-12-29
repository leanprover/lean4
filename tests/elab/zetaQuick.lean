module
import Lean
import all Lean.Meta.ExprDefEq

/-! Check the fast path for expressions without a leading let and all unused-let modes. -/

open Lean Meta

run_meta do
  let t := mkConst ``Nat
  let a := mkNatLit 1
  let b := mkApp (mkConst ``Nat.succ) a
  let used := mkLet `x t a (mkBVar 0)
  let unused := mkLet `x t a b
  let nondep := mkLet `x t a b (nondep := true)
  let nested := mkLet `y t a nondep
  for z in [false, true] do
    for u in [false, true] do
      for h in [false, true] do
        withConfig (fun cfg => { cfg with zeta := z, zetaUnused := u, zetaHave := h }) do
          for e in [t, a, b, used, unused, nondep, nested, mkApp (mkConst ``Nat.succ) unused] do
            let expected := if z || u then consumeUnusedLet e (u || h) else e
            unless (← consumeLetIfZeta e) == expected do throwError "unexpected reduction of {e}"
          for (e, reduce) in [(unused, z || u), (nondep, u || (z && h)), (nested, u || (z && h))] do
            for (lhs, rhs) in [(e, b), (b, e)] do
              unless ((← isDefEqQuick lhs rhs) == .true) == reduce do
                throwError "unexpected quick result for {lhs} and {rhs}"
