module
import Lean

/-!
Check reuse of an open weak-head reduction and invalidation by local declarations,
metavariable assignments, transparency and zeta tracking.
-/

open Lean Meta

private def unwrap (n : Nat) := n

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let e := Nat.iterate (mkApp (mkConst ``unwrap)) 8 x
    guard ((← whnf e) == x)
    let start ← IO.getNumHeartbeats
    for _ in [:100] do
      guard ((← whnf e) == x)
    if (← IO.getNumHeartbeats) - start > 3000 then
      throwError "unexpected work repeating a reduction in the same context"
    guard ((← withReducible <| whnf e) == e)
    guard ((← withCanUnfoldPred (fun _ _ => pure false) <| whnf e) == e)
    guard ((← whnf e) == x)

run_meta do
  let nat := mkConst ``Nat
  let x ← mkFreshFVarId
  let e := mkApp (mkConst ``unwrap) (mkFVar x)
  let lctx ← getLCtx
  withLCtx (lctx.mkLocalDecl x `x nat) #[] do
    guard ((← whnf e) == mkFVar x)
    guard ((← whnf e) == mkFVar x)
  -- The same ID can denote a let after a context switch.
  let m ← mkFreshExprMVar nat
  withLCtx (lctx.mkLetDecl x `x nat m) #[] do
    guard ((← whnf e) == m)
    let saved ← Meta.saveState
    m.mvarId!.assign (mkRawNatLit 1)
    guard ((← whnf e) == mkRawNatLit 1)
    saved.restore
    m.mvarId!.assign (mkRawNatLit 2)
    guard ((← whnf e) == mkRawNatLit 2)
    withTrackingZetaDelta do
      guard ((← whnf e) == mkRawNatLit 2)
      guard ((← getZetaDeltaFVarIds).contains x)
