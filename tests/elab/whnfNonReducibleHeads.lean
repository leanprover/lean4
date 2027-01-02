module

import Lean
public import Lean.Meta.WHNF
import all Lean.Meta.WHNF
import all Init.Core
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Bitwise.Basic

/-!
Tests for `whnf` non-reducible head fast paths and `NoIotaCache` handling of theorems and opaques:
1. All constants reduced by `reduceNat?` are `.ctorInfo` (`Nat.succ`) or `.defnInfo` (or `.axiomInfo`
   when unexposed under `isExporting`), never `.thmInfo` or `.opaqueInfo`.
2. `whnf` on `.forallE`, `.lam`, `.sort`, `.lit`, `.mdata`-wrapped heads, projections on string and
   byte-array literals, and beta redexes `(fun x => b) a`.
3. `whnf` and `whnfCore` on `ByteArray.size`, `ByteArray.getAsNat!`, and `Nat.succ` (cold, warm, and
   `.mdata`-wrapped after warming `NoIotaCache`).
4. `whnf` and `whnfCore` on imported and local theorems (including `Prop`-valued class projection
   theorems) and `opaque` declarations across all `TransparencyMode`s and custom unfold predicates,
   including `NoIotaCache` population and `withExporting` axiom-diagnostic isolation.
-/

open Lean Meta

theorem localThm (x : Nat) : x = x := rfl

opaque localOpq (x : Nat) : Nat := x + 1

class LocalPropClass (α : Type) : Prop where
  reflEq : ∀ x : α, x = x

instance : LocalPropClass Nat where
  reflEq _ := rfl

private def allModes : List TransparencyMode :=
  [.none, .reducible, .instances, .implicit, .default, .all]

private def checkWhnfUnchangedAllModes (e : Expr) : MetaM Unit := do
  for m in allModes do
    withFreshCache do
      let r ← withTransparency m <| whnf e
      assert! Expr.equal r e
  withFreshCache do
    let r ← withCanUnfoldPred (fun _ _ => return true) <| whnf e
    assert! Expr.equal r e

-- 1. Verify `ConstantInfo` kinds of all `reduceNat?` head constants in private and public views
run_meta do
  let reduceNatDefns : List Name := [
    ``ByteArray.size, ``ByteArray.getAsNat!,
    ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd,
    ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight
  ]
  withoutExporting do
    let env ← getEnv
    assert! (env.find? ``Nat.succ) matches some (.ctorInfo _)
    for n in reduceNatDefns do
      unless (env.find? n) matches some (.defnInfo _) do
        throwError "expected `{n}` to be `.defnInfo` in private view"
  withExporting do
    let env ← getEnv
    assert! (env.find? ``Nat.succ) matches some (.ctorInfo _)
    for n in reduceNatDefns do
      unless (env.find? n) matches some (.defnInfo _) | some (.axiomInfo _) do
        throwError "expected `{n}` to be `.defnInfo` or `.axiomInfo` in public view"

-- 2. `.forallE`, `.lam`, `.sort`, `.lit`, `.mdata`, literal projections, and beta-redexes
run_meta do
  let nat := mkConst ``Nat
  let ba := ByteArray.mk #[10, 20, 30]
  let heads : List Expr := [
    .forallE `x nat nat .default,
    .lam `x nat (.bvar 0) .default,
    .sort 0,
    .sort (.succ (.param `u)),
    .lit (.natVal 42),
    .lit (.strVal "hello"),
    .lit (.byteArrayVal ba)
  ]
  for h in heads do
    checkWhnfUnchangedAllModes h
    let rNoCtor ← withConfig ({ · with stringLitToCtor := false }) <| whnf h
    assert! Expr.equal rNoCtor h
    let md := mkMData ((MData.empty).setBool `tag true) h
    let rMd ← whnf md
    assert! Expr.equal rMd h

  -- Beta-redex `.app (.lam ..) arg` has `.lam` as `getAppFn`, but `e` itself is `.app` and must reduce
  let redex := mkApp (.lam `x nat (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkRawNatLit 1)) .default) (mkRawNatLit 8)
  assert! (← whnfCore redex) == mkApp2 (mkConst ``Nat.add) (mkRawNatLit 8) (mkRawNatLit 1)
  assert! (← whnf redex) == mkRawNatLit 9

  -- Kernel projection on string literals reduces normally and throws `stringLitToCtor` when disabled
  let strProj := Expr.proj ``String 0 (.lit (.strVal "AB"))
  assert! (← whnf strProj) == .lit (.byteArrayVal "AB".toUTF8)
  let threw ← try
    discard <| withConfig ({ · with stringLitToCtor := false }) <| whnf strProj
    pure false
  catch ex =>
    pure (match ex with | .internal id _ => id == stringLitToCtorExceptionId | _ => false)
  assert! threw

-- 3. `ByteArray.size`, `ByteArray.getAsNat!`, and `Nat.succ` (direct and via `NoIotaCache`)
run_meta do
  let nat := mkConst ``Nat
  let baLit := Expr.lit (.byteArrayVal (ByteArray.mk #[10, 20, 30]))
  let mkTagged (e : Expr) : Expr := mkMData ((MData.empty).setBool `tag true) e

  let szApp := mkApp (mkConst ``ByteArray.size) baLit
  let get1App := mkApp2 (mkConst ``ByteArray.getAsNat!) baLit (mkRawNatLit 1)
  let getOobApp := mkApp2 (mkConst ``ByteArray.getAsNat!) baLit (mkRawNatLit 9)
  let succLit := mkApp (mkConst ``Nat.succ) (mkRawNatLit 41)

  for m in allModes do
    withFreshCache do
      assert! (← withTransparency m <| whnf szApp) == mkRawNatLit 3
      assert! (← withTransparency m <| whnf get1App) == mkRawNatLit 20
      assert! (← withTransparency m <| whnf getOobApp) == mkRawNatLit 0
      assert! (← withTransparency m <| whnf succLit) == mkRawNatLit 42
      assert! (← withTransparency m <| whnf (mkConst ``Nat.succ)) == mkConst ``Nat.succ

  -- Warm `NoIotaCache` via `whnfCore`, then exercise `whnfUncached`'s `noIota.contains` branch via `.mdata`
  resetCache
  for e in [szApp, get1App, succLit] do
    assert! (← whnfCore e) == e
    assert! (← get).cache.noIota.contains (← getEnv) e.getAppFn.constName!
  assert! (← whnf (mkTagged szApp)) == mkRawNatLit 3
  assert! (← whnf (mkTagged get1App)) == mkRawNatLit 20
  assert! (← whnf (mkTagged succLit)) == mkRawNatLit 42

  withLocalDeclD `x nat fun x => do
    let symSucc := mkApp (mkConst ``Nat.succ) x
    checkWhnfUnchangedAllModes symSucc
    assert! (← whnf (mkTagged symSucc)) == symSucc

-- 4. Theorems (including `Prop`-valued class projections) and `opaque` declarations
run_meta withoutExporting do
  let env ← getEnv
  let nat := mkConst ``Nat
  let mkTagged (e : Expr) : Expr := mkMData ((MData.empty).setBool `tag true) e

  -- Verify declaration kinds in the private environment view
  assert! (env.find? ``Nat.add_comm) matches some (.thmInfo _)
  assert! (env.find? ``Subsingleton.allEq) matches some (.thmInfo _)
  assert! (← isProjInst ``Subsingleton.allEq)
  assert! (env.find? ``opaqueId) matches some (.opaqueInfo _)
  assert! (env.find? ``localThm) matches some (.thmInfo _)
  assert! (env.find? ``LocalPropClass.reflEq) matches some (.thmInfo _)
  assert! (← isProjInst ``LocalPropClass.reflEq)
  assert! (env.find? ``localOpq) matches some (.opaqueInfo _)

  withLocalDeclD `a nat fun a =>
  withLocalDeclD `b nat fun b =>
  withLocalDeclD `instSub (mkApp (mkConst ``Subsingleton [1]) nat) fun instSub => do
    let impThmConst := mkConst ``Nat.add_comm
    let impThmApp := mkApp2 impThmConst a b
    let impProjThmApp := mkApp4 (mkConst ``Subsingleton.allEq [1]) nat instSub a b
    let impOpqConst := mkConst ``opaqueId [1]
    let impOpqApp := mkApp2 impOpqConst nat (mkRawNatLit 5)

    let locThmConst := mkConst ``localThm
    let locThmApp := mkApp locThmConst (mkRawNatLit 5)
    let locProjThmApp := mkApp3 (mkConst ``LocalPropClass.reflEq) nat (mkConst ``instLocalPropClassNat) (mkRawNatLit 5)
    let locOpqConst := mkConst ``localOpq
    let locOpqApp := mkApp locOpqConst (mkRawNatLit 5)

    for e in [impThmConst, impThmApp, impProjThmApp, impOpqConst, impOpqApp,
              locThmConst, locThmApp, locProjThmApp, locOpqConst, locOpqApp] do
      checkWhnfUnchangedAllModes e

    -- Verify `withExporting` still records axiom diagnostics after warming private `NoIotaCache`
    withOptions (diagnostics.set · true) do
      resetCache
      discard <| whnfCore impThmApp
      discard <| whnfCore impOpqApp
      withExporting do
        assert! ((← getEnv).find? ``Nat.add_comm) matches some (.axiomInfo _)
        assert! ((← getEnv).find? ``opaqueId) matches some (.axiomInfo _)
        resetUnfoldAxiom
        for _ in [:2] do
          assert! (← whnfCore impThmApp) == impThmApp
          assert! (← whnfCore impOpqApp) == impOpqApp
        assert! (← get).diag.unfoldAxiomCounter.find? ``Nat.add_comm == some 2
        assert! (← get).diag.unfoldAxiomCounter.find? ``opaqueId == some 2

    -- Verify `NoIotaCache` records imported theorems and opaques, but never local ones
    resetCache
    for e in [impThmApp, impProjThmApp, impOpqApp] do
      assert! (← whnfCore e) == e
      assert! (← get).cache.noIota.contains (← getEnv) e.getAppFn.constName!
      assert! Expr.equal (← whnf (mkTagged e)) e

    for e in [locThmApp, locProjThmApp, locOpqApp] do
      assert! (← whnfCore e) == e
      assert! !(← get).cache.noIota.contains (← getEnv) e.getAppFn.constName!
      assert! Expr.equal (← whnf (mkTagged e)) e
