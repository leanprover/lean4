module

import Lean

/-!
Test `hasExprMVar` guards in `MetavarContext` (`findExprDependsOn`, `findLocalDeclDependsOn`,
`MkBinding.elimMVarDeps`, and `mkForallFVars`) on terms carrying universe metavariables, and test
`LocalContext.isSubPrefixOf` fast paths against `LocalContext.isSubPrefixOfAux` across shared roots,
shared tails, erased entries, and non-empty `exceptFVars`.
-/

open Lean Meta

private def checkSubPrefix (lctx₁ lctx₂ : LocalContext) (exceptFVars : Array Expr := #[]) : MetaM Unit := do
  let got := lctx₁.isSubPrefixOf lctx₂ exceptFVars
  let expected := LocalContext.isSubPrefixOfAux lctx₁.decls lctx₂.decls exceptFVars 0 0
  unless got == expected do
    throwError "isSubPrefixOf mismatch (exceptFVars.size = {exceptFVars.size}): got {got}, expected {expected}"

run_meta do
  -- 1. `LocalContext.isSubPrefixOf` agrees with `isSubPrefixOfAux` across shared pointers, shared
  --    `PArray` roots (> 32 decls so `tailOff > 0`), erased slots, and non-empty `exceptFVars`.
  let nat := mkConst ``Nat
  let mut base : LocalContext := {}
  let mut fvars : Array Expr := #[]
  for i in [:40] do
    let fvId ← mkFreshFVarId
    base := base.mkLocalDecl fvId (.num `x i) nat
    fvars := fvars.push (mkFVar fvId)

  -- Empty and identical contexts (with and without `exceptFVars`).
  checkSubPrefix {} base
  checkSubPrefix base {}
  checkSubPrefix base base
  checkSubPrefix base base #[fvars[0]!, fvars[15]!, fvars[35]!]

  -- Erased entries at slot 0 and slot 31 (`tailOff - 1`) while sharing `root` across distinct tails.
  let baseErased := (base.erase fvars[0]!.fvarId!).erase fvars[31]!.fvarId!
  let extraA ← mkFreshFVarId
  let extraB ← mkFreshFVarId
  let lctxA := baseErased.mkLocalDecl extraA `a nat
  let lctxB := (baseErased.mkLocalDecl extraB `b nat).mkLocalDecl extraA `a nat
  let lctxClone := baseErased.mkLocalDecl extraA `a nat
  unless lctxA.decls.tailOff == 32 && lctxB.decls.tailOff == 32 do
    throwError "expected tailOff == 32 on 38-decl LocalContext"
  for ex in #[#[], #[fvars[5]!], #[fvars[35]!], #[mkFVar extraA], #[fvars[5]!, mkFVar extraB]] do
    checkSubPrefix baseErased lctxA ex
    checkSubPrefix lctxA lctxB ex
    checkSubPrefix lctxB lctxA ex
    checkSubPrefix lctxA lctxClone ex

  -- Case where `lctx₁` and `lctx₂` share `root` (`tailOff == 32`), an fvar in `root` is in
  -- `exceptFVars`, and `lctx₁`'s tail matches an element that only exists in `lctx₁`/`lctx₂`'s tail
  -- or fails to match when `tailOff` would have skipped differently.
  let mut root32 : LocalContext := {}
  for i in [:32] do
    root32 := root32.mkLocalDecl fvars[i]!.fvarId! (.num `r i) nat
  -- Push a 33rd element so `root32` flushes its first 32 elements into `decls.root` (`tailOff == 32`).
  let tail1 := root32.mkLocalDecl fvars[32]!.fvarId! `t32 nat
  let tail2 := root32.mkLocalDecl fvars[33]!.fvarId! `t33 nat
  unless tail1.decls.tailOff == 32 && tail2.decls.tailOff == 32 do
    throwError "expected tailOff == 32 after 33rd push"
  checkSubPrefix tail1 tail2 #[]
  checkSubPrefix tail1 tail2 #[fvars[10]!]
  checkSubPrefix tail1 tail2 #[fvars[32]!]
  checkSubPrefix tail1 tail2 #[fvars[10]!, fvars[32]!]

  -- 2. `findExprDependsOn` and `findLocalDeclDependsOn` on universe-metavariable-bearing terms.
  let u ← mkFreshLevelMVar
  let listUNat := mkApp (mkConst ``List [u]) (mkSort u)
  unless listUNat.hasMVar && !listUNat.hasExprMVar && !listUNat.hasFVar do
    throwError "expected universe mvar only on listUNat"
  withLocalDeclD `x listUNat fun x => do
    let appU := mkApp2 (mkConst ``List.cons [u]) (mkSort u) (mkSort u)
    unless !(← findExprDependsOn listUNat (· == x.fvarId!)) do
      throwError "unexpected fvar dependency on closed univ-mvar term"
    let xApp := mkApp (mkLambda `y .default listUNat x) listUNat
    unless (← findExprDependsOn xApp (· == x.fvarId!)) do
      throwError "missed fvar dependency in univ-mvar term"
    withLetDecl `z listUNat appU (nondep := false) fun z => do
      let zDecl ← z.fvarId!.getDecl
      unless !(← findLocalDeclDependsOn zDecl (· == x.fvarId!) (generalizeNondepLet := false)) do
        throwError "unexpected dependency in closed univ-mvar let decl"
    withLetDecl `z2 listUNat x (nondep := false) fun z2 => do
      let z2Decl ← z2.fvarId!.getDecl
      unless (← findLocalDeclDependsOn z2Decl (· == x.fvarId!) (generalizeNondepLet := false)) do
        throwError "missed value dependency in univ-mvar let decl"

  -- 3. `elimMVarDeps` / `mkForallFVars` on universe-metavariable terms without and with expr mvars.
  withLocalDeclD `a (mkSort (.succ u)) fun a => do
    let bodyNoExprMVar := mkApp2 (mkConst ``Eq [.succ u]) (mkSort u) a
    unless bodyNoExprMVar.hasMVar && !bodyNoExprMVar.hasExprMVar do
      throwError "expected universe mvar without expr mvar"
    let res ← elimMVarDeps #[a] bodyNoExprMVar
    unless res == bodyNoExprMVar do
      throwError "elimMVarDeps changed expr-mvar-free term"
    -- Now include an unassigned expr mvar depending on `a` whose type also carries universe mvar `u`.
    let m ← mkFreshExprMVar (mkApp2 (mkConst ``Eq [.succ u]) (mkSort u) a)
    let f ← mkForallFVars #[a] (mkApp2 (mkConst ``Eq [.succ u]) a m)
    unless !f.hasFVar && f.hasExprMVar && f.hasLevelMVar do
      throwError "unexpected flags after mkForallFVars over univ+expr mvar"
