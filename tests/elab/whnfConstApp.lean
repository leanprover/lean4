module
import Lean

/-!
Check WHNF of constant-headed applications, including imported inductives and
constructors, numeral reduction, overapplication, transparency and instance projections.
-/

open Lean Meta

run_meta do
  resetCache
  let nat := mkConst ``Nat
  let succ := mkApp (mkConst ``Nat.succ) (mkRawNatLit 1)
  let someNat := mkApp2 (mkConst ``Option.some [0]) nat succ
  for e in [nat, mkApp (mkConst ``Option [0]) nat, someNat] do
    guard ((← whnf e) == e)
    guard (!(← get).cache.whnf.contains (← mkExprConfigCacheKey e))
  guard ((← whnf succ) == mkRawNatLit 2)

run_meta do
  -- A local argument keeps the application out of the WHNF result cache.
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
    -- The first iteration populates `noIota` for `Nat.succ` before we try a literal.
    for arg in [n, mkRawNatLit 1] do
      let e := mkApp2 idFn succ arg
      let s := mkApp succ arg
      guard ((← whnfCore e) == e)
      guard ((← withTransparency .none <| whnf e) == e)
      guard ((← whnf e) == (if arg.isFVar then s else mkRawNatLit 2))
      guard ((← withCanUnfoldPred (fun _ _ => pure false) <| whnf e) == e)

run_meta do
  resetCache
  let n : Nat := 2^128
  let e := mkApp2 (mkConst ``Nat.add) (mkRawNatLit n) (mkRawNatLit (n + 1))
  guard ((← whnfCore e) == e)
  guard ((← get).cache.noIota.contains (← getEnv) ``Nat.add)
  -- Only primitive reduction can produce the sum with unfolding disabled.
  withTransparency .none do
    guard ((← whnf e) == mkRawNatLit (2 * n + 1))

run_meta do
  resetCache
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    let e := mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) a b
    guard ((← whnfCore e) == e)
    guard ((← get).cache.noIota.contains (← getEnv) ``LE.le)
    withTransparency .instances do
      guard (!(← canUnfold (← getConstInfo ``LE.le)))
      guard ((← whnf e) == mkApp2 (mkConst ``Nat.LE) a b)
