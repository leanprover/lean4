module

import Lean
public import Lean.Meta.WHNF
import all Lean.Meta.WHNF

/-!
Test the cache of imported heads that cannot perform iota reduction in `whnfCore`.
After rollback, cached names must not block a new recursor or suppress axiom diagnostics.
-/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let one := mkRawNatLit 1
  let add := mkApp (mkConst ``Nat.add) one
  resetCache
  for e in [add, mkApp (mkConst ``Nat.succ) one, mkApp (mkConst ``List [.zero]) nat] do
    guard ((← whnfCore e) == e)
    guard ((← get).cache.noIota.contains (← getEnv) e.getAppFn.constName!)
  let sum := mkApp add one
  guard ((← whnfCore sum) == sum)
  guard ((← whnf sum) == mkRawNatLit 2)

  -- A stuck auxiliary recursor can reduce after assigning its major premise.
  let m ← mkFreshExprMVar nat
  let motive := mkLambda `n .default nat nat
  let succ := mkLambda `n .default nat (mkBVar 0)
  let e := mkApp4 (mkConst ``Nat.casesOn [.succ .zero]) motive m one succ
  discard <| whnfCore e
  guard (!(← get).cache.noIota.contains (← getEnv) ``Nat.casesOn)
  m.mvarId!.assign (mkConst ``Nat.zero)
  guard ((← whnfCore e) == one)

-- Both declarations are added inside one MetaM computation.
run_meta do
  let nat := mkConst ``Nat
  let seven := mkRawNatLit 7
  let saved ← Meta.saveState
  -- First use D.rec as the name of an ordinary definition.
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `D.rec [] (← mkArrow nat nat) id .abbrev)
  let e := mkApp (mkConst `D.rec) seven
  guard ((← whnfCore e) == e)
  saved.restore

  -- Adding D generates a recursor with the same name.
  let d := mkConst `D
  addDecl <| .inductDecl [] 0 [{
    name := `D, type := mkSort 1, ctors := [{ name := `D.mk, type := d }]
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false,
    hasLargeElim := true }] false
  let motive := mkLambda `_ .default d nat
  let e := mkApp3 (mkConst `D.rec [1]) motive seven (mkConst `D.mk)
  unless (← whnfCore e) == seven do
    throwError "D.rec failed to reduce after rollback"

run_meta do
  let name := ``Meta.isAuxDef
  let e := mkApp (mkConst name) (toExpr ``Nat)
  withOptions (diagnostics.set · true) do
    withExporting do
      let some (.axiomInfo _) := (← getEnv).find? name | throwError "expected an axiom"
      let saved ← Meta.saveState
      modifyEnv (·.setExporting false)
      let privateEnv ← getEnv
      let some (.defnInfo _) := privateEnv.find? name | throwError "expected a definition"
      discard <| whnfCore e
      saved.restore
      discard <| whnfCore (mkApp (mkConst ``Nat.succ) (mkRawNatLit 1))
      let cache := (← get).cache.noIota
      guard (cache.contains privateEnv name)
      guard (cache.contains (← getEnv) ``Nat.succ)
      resetUnfoldAxiom
      for _ in [:2] do
        guard ((← whnfCore e) == e)
      guard ((← get).diag.unfoldAxiomCounter.find? name == some 2)

-- A no-iota hit must carry the declaration for the same export view.
run_meta do
  resetCache
  let env ← getEnv
  for n in [``Nat.succ, ``Nat.add, ``List] do
    let lvls := if n == ``List then [Level.zero] else []
    let f := mkConst n lvls
    let arg := if n == ``List then mkConst ``Nat else mkRawNatLit 1
    discard <| whnfCore (mkApp f arg)
    let some info := (← get).cache.noIota.find? env n | throwError "no entry for {n}"
    guard (info.name == n)
    guard ((← get).cache.noIota.find? (env.setExporting (!env.isExporting)) n).isNone
  guard ((← whnf (mkApp (mkConst ``Nat.succ) (mkRawNatLit 7))) == mkRawNatLit 8)
  guard ((← whnf (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 1))) == mkRawNatLit 3)
