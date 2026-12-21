module
import Lean

/-!
Check repeated WHNF of constant-headed applications, including numeral reduction,
overapplication, and changes to transparency.
-/

open Lean Meta

run_meta do
  withLocalDeclD `α (mkSort 1) fun α => do
    let e := mkApp (mkConst ``List [0]) α
    guard ((← whnf e) == e)
    let start ← IO.getNumHeartbeats
    for _ in [:1000] do
      guard ((← whnf e) == e)
    if (← IO.getNumHeartbeats) - start > 7000 then
      throwError "unexpected work reducing an inductive application"

run_meta do
  let nat := mkConst ``Nat
  let succ := mkConst ``Nat.succ
  let idFn := mkApp (mkConst ``id [1]) (← mkArrow nat nat)
  withLocalDeclD `n nat fun n => do
    for arg in [n, mkRawNatLit 1] do
      let e := mkApp2 idFn succ arg
      let s := mkApp succ arg
      guard ((← whnfCore e) == e)
      guard ((← withTransparency .none <| whnf e) == e)
      guard ((← whnf e) == (if arg.isFVar then s else mkRawNatLit 2))
      guard ((← withCanUnfoldPred (fun _ _ => pure false) <| whnf e) == e)
