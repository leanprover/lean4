module

import Lean
import all Lean.Meta.Basic
import all Lean.Meta.ExprDefEq

/-!
Tests for `withImplicitConfig`, `withExactInstancesConfig`, `ConfigWithKey.withProjYesWithDeltaI`,
and per-side `whnfCoreAtDefEq`:
1. Exhaustive key and configuration equivalence of `withImplicitConfig`, `withExactInstancesConfig`,
   and `ConfigWithKey.withProjYesWithDeltaI` against rebuilt `Config.toConfigWithKey`.
2. Per-side `whnfCoreAtDefEq` reduction when only one operand admits `whnfCore` reduction (left-only
   and right-only), under both `backward.isDefEq.lazyWhnfCore` settings.
-/

open Lean Meta

private def refWithImplicitConfig (x : MetaM α) : MetaM α := do
  withAtLeastTransparency .implicit do
    withConfig (fun cfg => {
      cfg with
      beta := true, iota := true, zeta := true, zetaHave := true,
      zetaDelta := true, proj := .yesWithDelta
    }) x

private def refWithExactInstancesConfig (x : MetaM α) : MetaM α := do
  withTransparency .instances do
    withConfig (fun cfg => {
      cfg with
      beta := true, iota := true, zeta := true, zetaHave := true,
      zetaDelta := true, proj := .yesWithDelta
    }) x

-- 1. Exhaustive `Config` and `configKey` equivalence across 4,608 configurations
run_meta do
  let modes : List TransparencyMode := [.all, .default, .reducible, .instances, .none, .implicit]
  let projs : List ProjReductionKind := [.no, .yes, .yesWithDelta, .yesWithDeltaI]
  let etas : List EtaStructMode := [.all, .notClasses, .none]
  let preds : List CanUnfoldPredicateConfig := [.default, .atMatcher]
  for transparency in modes do
    for proj in projs do
      for etaStruct in etas do
        for canUnfoldPredicateConfig in preds do
          for mask in [:32] do
            let b0 := (mask &&& 1) != 0
            let b1 := (mask &&& 2) != 0
            let b2 := (mask &&& 4) != 0
            let b3 := (mask &&& 8) != 0
            let b4 := (mask &&& 16) != 0
            let cfg : Config := {
              transparency, proj, etaStruct, canUnfoldPredicateConfig
              beta := b0, iota := b1, zeta := b2, zetaHave := b3, zetaDelta := b4
              foApprox := b0, isDefEqStuckEx := b1, unificationHints := b2
              proofIrrelevance := b3, assignSyntheticOpaque := b4
              zetaUnused := !b0, stringLitToCtor := !b1, univApprox := !b2, offsetCnstrs := !b3
            }
            withConfig (fun _ => cfg) do
              let (cImp1, kImp1) ← withImplicitConfig do
                return ((← getConfig), (← read).configKey)
              let (cImp2, kImp2) ← refWithImplicitConfig do
                return ((← getConfig), (← read).configKey)
              assert! kImp1 == kImp2
              assert! cImp1.toKey == kImp1
              assert! cImp1.transparency == cImp2.transparency
              assert! cImp1.etaStruct == cImp2.etaStruct
              assert! cImp1.proj == cImp2.proj

              let (cInst1, kInst1) ← withExactInstancesConfig do
                return ((← getConfig), (← read).configKey)
              let (cInst2, kInst2) ← refWithExactInstancesConfig do
                return ((← getConfig), (← read).configKey)
              assert! kInst1 == kInst2
              assert! cInst1.toKey == kInst1
              assert! cInst1.transparency == .instances
              assert! cInst1.etaStruct == cInst2.etaStruct
              assert! cInst1.proj == .yesWithDelta

              let kc := (← read).keyedConfig.withProjYesWithDeltaI
              assert! kc.key == ({ cfg with proj := .yesWithDeltaI } : Config).toKey

-- 2. Per-side `whnfCoreAtDefEq` with one core-irreducible operand and one reducible operand
structure PairBox where
  fst : Nat
  snd : Nat

@[instance_reducible] def mkPairInst (n : Nat) : PairBox := ⟨n, n + 1⟩
def mkPairDefault (n : Nat) : PairBox := ⟨n, n + 1⟩

run_meta do
  let nat := mkConst ``Nat
  let five := mkRawNatLit 5
  -- Warm `NoIotaCache` for `Nat.add` so `Nat.add x 1` satisfies `noCoreReduction`
  withLocalDeclD `x nat fun x => do
    let rhs := mkApp2 (mkConst ``Nat.add) x (mkRawNatLit 1)
    discard <| whnfCore rhs
    assert! (← noCoreReduction rhs)
    let lhsLet := Expr.letE `y nat x (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkRawNatLit 1)) false
    let lhsBeta := mkApp (.lam `y nat (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkRawNatLit 1)) .default) x
    assert! !(← noCoreReduction lhsLet)
    assert! !(← noCoreReduction lhsBeta)

    for e in [lhsLet, lhsBeta] do
      let (l1, r1) ← whnfCoreAtDefEq e rhs
      assert! l1 == rhs && Expr.equal r1 rhs
      let (l2, r2) ← whnfCoreAtDefEq rhs e
      assert! Expr.equal l2 rhs && r2 == rhs
      assert! (← isDefEq e rhs)
      assert! (← isDefEq rhs e)

  -- Projection reduction under `lazyWhnfCore` (`true` uses `.yesWithDeltaI`, `false` keeps `.yesWithDelta`)
  let projInst := Expr.proj ``PairBox 0 (mkApp (mkConst ``mkPairInst) five)
  let projDef := Expr.proj ``PairBox 0 (mkApp (mkConst ``mkPairDefault) five)
  withReducibleAndInstances do
    let (p1, f1) ← whnfCoreAtDefEq projInst five
    assert! p1 == five && f1 == five
    let (f2, p2) ← whnfCoreAtDefEq five projInst
    assert! f2 == five && p2 == five

  withDefault do
    let (pDefLazy, _) ← withOptions (backward.isDefEq.lazyWhnfCore.set · true) do
      whnfCoreAtDefEq projDef five
    -- Under `lazyWhnfCore = true`, `.yesWithDeltaI` caps projection delta at `.instances`, so `mkPairDefault` stays unreduced in `whnfCoreAtDefEq`
    assert! pDefLazy == projDef
    let (pDefEager, _) ← withOptions (backward.isDefEq.lazyWhnfCore.set · false) do
      whnfCoreAtDefEq projDef five
    assert! pDefEager == five
