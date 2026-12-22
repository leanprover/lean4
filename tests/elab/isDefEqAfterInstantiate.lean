module
import Lean

/-!
After instantiation makes two wide applications identical, defeq should not visit each
argument separately, even if the common argument still contains a metavariable.
-/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let n := 512
  let ty := Nat.iterate (mkForall `_ .default nat) n nat
  withLocalDeclD `f ty fun f => do
    for arg in #[mkNatLit 0, ← mkFreshExprMVar nat] do
      let m ← mkFreshExprMVar nat
      let lhs := mkAppN f (Array.replicate n m)
      let rhs := mkAppN f (Array.replicate n arg)
      m.mvarId!.assign arg
      let start ← IO.getNumHeartbeats
      unless (← isDefEq lhs rhs) && (← isDefEq rhs lhs) do
        throwError "expected equal applications"
      if (← IO.getNumHeartbeats) - start > 10000 then
        throwError "unexpected work comparing identical applications"
