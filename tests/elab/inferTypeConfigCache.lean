module
public import Lean

/-!
Tests for `inferType`, `withInferTypeConfig`, `mkInferTypeCacheKey`, and `inferAppTypeCore`:
1. Regression test ensuring `InferTypeCache`, `WhnfCache`, and `FunInfoCache` preserve
   `Config.unificationHints` across cold-off, warm-on, warm-off (and reverse) queries.
2. Equivalence of `withInferTypeConfig` key and configuration updates across transparency,
   projection, structure-eta, and reduction/unification flags.
3. Structural equality (`Expr.equal`) between `inferType` (`inferAppTypeCore`) and `inferAppType`
   across monomorphic and polymorphic constants, `!hasLooseBVars`, `.bvar idx` argument projections,
   1-argument lambda and non-lambda beta instantiation (including `.mdata`-wrapped lambdas),
   mid-spine `whnf` unfolding, and error cases.
-/

open Lean Meta

public section

@[expose] def hintLhs (x : Nat) := x
@[expose] def hintRhs (x : Nat) := x

unif_hint (x : Nat) where
  ⊢ hintLhs x =?= hintRhs x

theorem hintEq : hintLhs 0 = hintRhs 0 := rfl

attribute [irreducible] hintLhs hintRhs

def hiddenFnType : Type :=
  @Eq.rec Nat (hintLhs 0) (fun _ _ => Type) (Nat → Nat) (hintRhs 0) hintEq

axiom hiddenFn : hiddenFnType

def canInfer (e : Expr) : MetaM Bool := do
  try
    discard <| inferType e
    return true
  catch _ =>
    return false

-- 1. Cross-configuration cache isolation for `unificationHints`
run_meta do
  let app := mkApp (mkConst ``hiddenFn) (mkRawNatLit 0)
  withLocalDeclD `g (mkConst ``hiddenFnType) fun g => do
    let checkOffOnOff (job : MetaM Bool) : MetaM Unit := withFreshCache do
      let off := withConfig ({ · with unificationHints := false }) job
      let coldOff ← withFreshCache off
      let warmOn ← job
      let warmOff ← off
      assert! [coldOff, warmOn, warmOff] == [false, true, false]

    let checkOnOffOn (job : MetaM Bool) : MetaM Unit := withFreshCache do
      let off := withConfig ({ · with unificationHints := false }) job
      let coldOn ← withFreshCache job
      let warmOff ← off
      let warmOn ← job
      assert! [coldOn, warmOff, warmOn] == [true, false, true]

    for checkDir in [checkOffOnOff, checkOnOffOn] do
      checkDir do
        return (← whnf (mkConst ``hiddenFnType)).isForall
      checkDir do
        modifyCache fun c => { c with whnf := {} }
        canInfer app
      checkDir do
        modifyCache fun c => { c with whnf := {}, inferType := {} }
        return (← getFunInfo g).getArity == 1

-- 2. Exhaustive `withInferTypeConfig` key and field equivalence against rebuilt `Config`
def refWithInferTypeConfig (x : MetaM α) : MetaM α :=
  withAtLeastTransparency .default do
    withConfig (fun cfg => {
      cfg with
      beta := true, iota := true, zeta := true, zetaHave := true,
      zetaDelta := true, proj := .yesWithDelta, etaStruct := .all
    }) x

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
              let got ← withInferTypeConfig getConfigWithKey
              let expected ← refWithInferTypeConfig getConfigWithKey
              let direct := cfg.toConfigWithKey.toInferType
              assert! got.key == expected.key
              assert! direct.key == expected.key
              assert! direct.key == direct.config.toConfigWithKey.key
              assert! got.config.transparency == expected.config.transparency
              assert! got.config.proj == expected.config.proj
              assert! got.config.etaStruct == expected.config.etaStruct
              assert! got.config.beta && got.config.iota && got.config.zeta
              assert! got.config.zetaHave && got.config.zetaDelta
              assert! got.config.unificationHints == expected.config.unificationHints
              assert! got.config.isDefEqStuckEx == expected.config.isDefEqStuckEx
              assert! got.config.canUnfoldPredicateConfig.toBool == expected.config.canUnfoldPredicateConfig.toBool
              assert! got.config.stringLitToCtor == expected.config.stringLitToCtor

-- 3. `inferAppTypeCore` structural equality (`Expr.equal`) against `inferAppType`
def monoNoBVar (a b : Nat) : Nat := a + b
def monoDep1 (P : Nat → Type) (h : P 0) : P 0 := h
def polyProj0.{u} (α : Type u) (_ : α) : Type u := α
def polyProjLast.{u, v} (α : Type u) (β : Type v) (_ : α) : Type v := β
@[expose] def HiddenArrow : Type := Nat → Nat → Bool
def midWhnfFn : Nat → HiddenArrow := fun x y z => x + y == z

run_meta do
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let zero := mkConst ``Nat.zero
  let one := mkApp (mkConst ``Nat.succ) zero
  let pTy ← mkArrow nat (mkSort 1)
  let fnTy ← mkArrow nat bool
  let checkAppEq (e : Expr) : MetaM Unit := do
    let t1 ← withFreshCache <| inferType e
    let t2 ← withFreshCache <| withInferTypeConfig <| inferAppType e.getAppFn e.getAppArgs
    assert! Expr.equal t1 t2

  withLocalDeclD `x nat fun x =>
  withLocalDeclD `p pTy fun p =>
  withLocalDeclD `hp (mkApp p zero) fun hp =>
  withLocalDeclD `fn fnTy fun fn => do
    -- Monomorphic `.const c []`: `!hasLooseBVars`, 1-arg non-lambda, 1-arg lambda, 1-arg mdata lambda, 2-arg
    checkAppEq (mkApp (mkConst ``Nat.succ) x)
    checkAppEq (mkApp2 (mkConst ``monoNoBVar) x one)
    checkAppEq (mkApp (mkConst ``monoDep1) p)
    let lamMotive := Lean.mkLambda `n .default nat (mkApp p (.bvar 0))
    checkAppEq (mkApp (mkConst ``monoDep1) lamMotive)
    checkAppEq (mkApp (mkConst ``monoDep1) (mkMData {} lamMotive))
    checkAppEq (mkApp2 (mkConst ``monoDep1) p hp)

    -- Polymorphic `.const c us`: `!hasLooseBVars`, `.bvar idx` at different positions, partial apps
    checkAppEq (mkApp3 (mkConst ``Eq [1]) nat x zero)
    checkAppEq (mkApp2 (mkConst ``id [1]) nat x)
    checkAppEq (mkApp2 (mkConst ``polyProj0 [1]) nat x)
    checkAppEq (mkApp3 (mkConst ``polyProjLast [1, 1]) nat bool x)
    checkAppEq (mkApp (mkConst ``id [1]) nat)

    -- Mid-spine `whnf` unfolding (`start < nargs`)
    checkAppEq (mkApp3 (mkConst ``midWhnfFn) x zero one)

    -- Non-constant heads (`.fvar`, `.mdata`-wrapped `.const`, `.mvar`)
    checkAppEq (mkApp fn x)
    checkAppEq (mkApp2 (mkMData {} (mkConst ``id [1])) nat x)
    let mf ← mkFreshExprMVar fnTy
    checkAppEq (mkApp mf x)

    -- Error cases: level arity mismatch, non-function application, loose bvar
    assert! !(← canInfer (mkApp (mkConst ``List.nil []) nat))
    assert! !(← canInfer (mkConst ``Nat.zero [.zero]))
    assert! !(← canInfer (mkApp zero zero))
    assert! !(← canInfer (mkBVar 0))

    -- `.const c us` uses `Core.instLevelType` and must not double-cache in `InferTypeCache`,
    -- while compound ground expressions still populate `InferTypeCache`
    withFreshCache do
      let idConst := mkConst ``id [1]
      discard <| inferType idConst
      let keyConst := mkInferTypeCacheKey idConst (← read).configKey
      let hitConst ← (← get).cache.inferType.find? keyConst (fun _ => pure ())
      assert! hitConst.isNone
      let appGround := mkApp (mkConst ``Nat.succ) zero
      discard <| inferType appGround
      let keyApp := mkInferTypeCacheKey appGround (← read).configKey
      let hitApp ← (← get).cache.inferType.find? keyApp (fun _ => pure ())
      assert! hitApp == some nat

    -- Nested recursive `inferTypeAux` calls (app, proj, forall, lambda, let) entered from a
    -- restricted ambient `Config` must match inference under default `Config` and populate
    -- `InferTypeCache` under the normalized `inferTypeConfigKey`
    let pairTerm := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x one
    let projTerm := mkProj ``Prod 0 pairTerm
    let nestedLam := Lean.mkLambda `a .default nat <|
      Lean.mkLet `b nat projTerm (mkApp (Lean.mkLambda `z .default nat (.bvar 0)) (.bvar 0)) false
    let nestedForall := Lean.mkForall `a .default (mkApp (Lean.mkLambda `t .default (mkSort 1) (.bvar 0)) nat)
      (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) projTerm)
    let restrictedCfg : Config := {
      transparency := .reducible, beta := false, iota := false,
      zeta := false, zetaDelta := false, zetaHave := false,
      proj := .no, etaStruct := .none
    }
    for term in [projTerm, nestedLam, nestedForall] do
      let expected ← withFreshCache <| inferType term
      let got ← withFreshCache <| withConfig (fun _ => restrictedCfg) <| inferType term
      assert! Expr.equal got expected
    let lvlExpected ← withFreshCache <| getLevel nestedForall
    let lvlGot ← withFreshCache <| withConfig (fun _ => restrictedCfg) <| getLevel nestedForall
    assert! lvlGot == lvlExpected
    let projExpected ← withFreshCache <| inferProjType ``Prod 0 pairTerm
    let projGot ← withFreshCache <| withConfig (fun _ => restrictedCfg) <| inferProjType ``Prod 0 pairTerm
    assert! Expr.equal projGot projExpected
    assert! Expr.equal projGot nat
