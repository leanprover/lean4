module
import Lean

/-!
Check that `synthPendingImplicits` finds a non-final instance argument in a nested
application without computing function information for each prefix.
-/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let instTy := mkApp (mkConst ``Inhabited [Level.one]) nat
  let ty := mkForall `inst .instImplicit instTy (Nat.iterate (mkForall `_ .default nat) 4 nat)
  withLocalDeclD `f ty fun f => do
    let inst ← mkFreshExprMVar instTy
    let x ← mkFreshExprMVar nat
    let app := mkApp5 f inst x x x x
    synthPendingImplicits (mkApp (mkConst ``Nat.succ) app)
    unless ← inst.mvarId!.isAssigned do
      throwError "instance argument was not synthesized"
    let mut arities := #[]
    for i in [1:6] do
      let key ← mkInfoCacheKey f (some i)
      if ((← get).cache.funInfo.find? key).isSome then
        arities := arities.push i
    unless arities == #[5] do
      throwError "unexpected cached arities: {arities}"
