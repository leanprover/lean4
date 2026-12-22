module
import Lean

/-!
Check reuse of open WHNFs across context extensions and cache exclusions for
local definitions, metavariables, transparency and zeta tracking.
-/

open Lean Meta

private def unwrap (n : Nat) := n

private def isCached (e : Expr) : MetaM Bool := do
  let key ← mkExprConfigCacheKey e
  return (← get).cache.whnf.contains key

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let e := Nat.iterate (mkApp (mkConst ``unwrap)) 8 x
    guard ((← whnf e) == x)
    guard (← isCached e)
    let deeper := mkApp (mkConst ``unwrap) e
    guard ((← whnf deeper) == x)
    guard (!(← isCached deeper))
    withLocalDeclD `y (mkConst ``Nat) fun _ => do
      guard ((← whnf e) == x)
      guard (← isCached e)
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
  let m ← mkFreshExprMVar nat
  withLetDecl `x nat m fun x => do
    let e := mkApp (mkConst ``unwrap) x
    guard ((← whnf e) == m)
    let saved ← Meta.saveState
    m.mvarId!.assign (mkRawNatLit 1)
    guard ((← whnf e) == mkRawNatLit 1)
    guard (!(← isCached e))
    saved.restore
    m.mvarId!.assign (mkRawNatLit 2)
    guard ((← whnf e) == mkRawNatLit 2)
    withTrackingZetaDelta do
      guard ((← whnf e) == mkRawNatLit 2)
      guard ((← getZetaDeltaFVarIds).contains x.fvarId!)

private def first (x _ : Nat) := x

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    -- The discarded argument still makes the input ineligible.
    let e := mkApp2 (mkConst ``first) x (← mkFreshExprMVar nat)
    guard ((← whnf e) == x)
    guard (!(← isCached e))
  let type ← mkFreshExprMVar (mkSort 1)
  type.mvarId!.assign nat
  withLocalDeclD `x type fun x => do
    -- Only the local declaration's type contains a metavariable.
    let e := mkApp (mkConst ``unwrap) x
    guard (!e.hasMVar)
    guard ((← whnf e) == x)
    guard (!(← isCached e))

private abbrev ClassFor (_ : Nat) := Inhabited Nat

run_meta do
  -- Qq calls `isClass?` on types from a local context before installing it.
  let type := mkApp (mkConst ``ClassFor) (mkFVar (← mkFreshFVarId))
  guard ((← isClass? type) == some ``Inhabited)
  guard (!(← withReducible <| isCached type))

run_meta do
  let nat := mkConst ``Nat
  let lctx ← getLCtx
  withLocalDeclD `x nat fun x => do
    let e := mkApp (mkConst ``unwrap) x
    guard ((← whnf e) == x)
    guard (← isCached e)
    -- Like Qq's `makeZetaReduce`, give an existing variable a value in a separate context.
    let other := lctx.mkLetDecl x.fvarId! `x nat (mkRawNatLit 7)
    withFreshCache <| withLCtx other #[] do
      guard ((← whnf e) == mkRawNatLit 7)
      guard (!(← isCached e))
    guard (← isCached e)
    guard ((← whnf e) == x)
