module
import Lean

/-!
Verify that `is_atomic_core` in `src/kernel/expr.h` (exercised by `replace_atoms` in
`instantiateLevelParams`, `abstract`, `liftLooseBVars`, and `instantiate`) and `Expr.isAtomic`
agree with the inductive definition of `Lean.Expr` for every constructor.

Reflecting over `Lean.Expr`'s constructors ensures that adding a new composite (or atomic)
constructor to `Expr` automatically tests whether `is_atomic_core` classifies it properly.
-/

open Lean

private def termConstA : Expr :=
  mkApp2 (mkConst ``Expr.const) (toExpr (`a : Name)) (mkApp (mkConst ``List.nil [0]) (mkConst ``Level))

private def termSortU : Expr :=
  mkApp (mkConst ``Expr.sort) (mkApp (mkConst ``Level.param) (toExpr (`u : Name)))

private def termSort1 : Expr :=
  mkApp (mkConst ``Expr.sort) (mkApp (mkConst ``Level.succ) (mkConst ``Level.zero))

private def termFVar : Expr :=
  mkApp (mkConst ``Expr.fvar) (mkApp (mkConst ``FVarId.mk) (toExpr (`fv : Name)))

private def termBVar1 : Expr :=
  mkApp (mkConst ``Expr.bvar) (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))

private def defaultFieldTerm (ctorName : Name) (ty : Expr) : MetaM Expr := do
  if ty == mkConst ``Nat then
    return mkConst ``Nat.zero
  else if ty == mkConst ``Name then
    return toExpr (`x : Name)
  else if ty == mkConst ``FVarId then
    return mkApp (mkConst ``FVarId.mk) (toExpr (`fv : Name))
  else if ty == mkConst ``MVarId then
    return mkApp (mkConst ``MVarId.mk) (toExpr (`mv : Name))
  else if ty == mkConst ``Level then
    return mkApp (mkConst ``Level.param) (toExpr (`u : Name))
  else if ty == mkApp (mkConst ``List [0]) (mkConst ``Level) then
    return mkApp3 (mkConst ``List.cons [0]) (mkConst ``Level)
      (mkApp (mkConst ``Level.param) (toExpr (`u : Name)))
      (mkApp (mkConst ``List.nil [0]) (mkConst ``Level))
  else if ty == mkConst ``BinderInfo then
    return mkConst ``BinderInfo.default
  else if ty == mkConst ``Bool then
    return mkConst ``Bool.false
  else if ty == mkConst ``Literal then
    return mkApp (mkConst ``Literal.natVal) (mkConst ``Nat.zero)
  else if ty == mkConst ``MData then
    return mkConst ``MData.empty
  else
    throwError "unhandled field type `{ty}` in `{ctorName}`; update this test and check `is_atomic_core` in `src/kernel/expr.h`"

private def buildCtorExpr (ctorName : Name) (fieldTypes : Array Expr)
    (targetIdx? : Option Nat) (targetTerm : Expr) : MetaM Expr := do
  let mut args : Array Expr := #[]
  for i in [:fieldTypes.size] do
    let ty := fieldTypes[i]!
    if ty == mkConst ``Expr then
      args := args.push (if targetIdx? == some i then targetTerm else termConstA)
    else if (ty.find? (·.isConstOf ``Expr)).isSome then
      throwError "unhandled composite field type `{ty}` in `{ctorName}`; update this test and check `is_atomic_core` in `src/kernel/expr.h`"
    else
      args := args.push (← defaultFieldTerm ctorName ty)
  unsafe Meta.evalExpr Expr (mkConst ``Expr) (mkAppN (mkConst ctorName) args)

run_meta do
  let indVal ← getConstInfoInduct ``Expr
  for ctorName in indVal.ctors do
    let ctorVal ← getConstInfoCtor ctorName
    let fieldTypes ← Meta.forallTelescope ctorVal.type fun xs _ =>
      xs.mapM fun x => Meta.inferType x
    let mut exprFields : Array Nat := #[]
    for i in [:fieldTypes.size] do
      let ty := fieldTypes[i]!
      if ty == mkConst ``Expr then
        exprFields := exprFields.push i
      else if (ty.find? (·.isConstOf ``Expr)).isSome then
        throwError "unhandled composite field type `{ty}` in `{ctorName}`; update this test and check `is_atomic_core` in `src/kernel/expr.h`"

    if exprFields.isEmpty then
      let e ← buildCtorExpr ctorName fieldTypes none termConstA
      unless e.isAtomic do
        throwError "`{ctorName}` has no `Expr` fields, expected `isAtomic = true`"
      if e.isBVar then
        unless e.instantiate1 (mkConst `v) == mkConst `v do
          throwError "`instantiate1` failed on `{ctorName}`"
        unless e.liftLooseBVars 0 1 == mkBVar 1 do
          throwError "`liftLooseBVars` failed on `{ctorName}`"
        unless (mkBVar 1).lowerLooseBVars 1 1 == mkBVar 0 do
          throwError "`lowerLooseBVars` failed on `{ctorName}`"
      else if e.isFVar || e.isMVar then
        unless e.abstract #[e] == mkBVar 0 do
          throwError "`abstract` failed on `{ctorName}`"
        let shared := mkApp e e
        unless shared.abstract #[e] == mkApp (mkBVar 0) (mkBVar 0) do
          throwError "`abstract` failed on shared `{ctorName}`"
      else if e.isSort || e.isConst then
        let r := e.instantiateLevelParams [`u] [1]
        unless r != e && !r.hasLevelParam do
          throwError "`instantiateLevelParams` failed on `{ctorName}`"
        let shared := mkApp e e
        let rShared := shared.instantiateLevelParams [`u] [1]
        unless rShared == mkApp r r && (unsafe ptrEq rShared.appFn! rShared.appArg!) do
          throwError "`instantiateLevelParams` failed on shared `{ctorName}`"
      else if e.isLit then
        unless (e.replace fun _ => some (mkConst `v)) == mkConst `v do
          throwError "`replace` failed on `{ctorName}`"
      else
        throwError "unhandled atomic `Expr` constructor `{ctorName}`; update this test and check `is_atomic_core` in `src/kernel/expr.h`"
    else
      for i in exprFields do
        let e ← buildCtorExpr ctorName fieldTypes (some i) termSortU
        let expected ← buildCtorExpr ctorName fieldTypes (some i) termSort1
        if e.isAtomic then
          throwError "`{ctorName}` has `Expr` field #{i}, expected `isAtomic = false`"
        -- If `is_atomic_core` wrongly returned true for `{ctorName}`, `replace_atoms` would stop
        -- without visiting children and leave `e` unchanged.
        unless e.instantiateLevelParams [`u] [1] == expected do
          throwError "`instantiateLevelParams` did not traverse field #{i} of `{ctorName}`"
        let shared := mkApp e e
        let rShared := shared.instantiateLevelParams [`u] [1]
        unless rShared == mkApp expected expected && (unsafe ptrEq rShared.appFn! rShared.appArg!) do
          throwError "`instantiateLevelParams` did not traverse shared field #{i} of `{ctorName}`"

        let eFVar ← buildCtorExpr ctorName fieldTypes (some i) termFVar
        let rFVar := eFVar.abstract #[mkFVar ⟨`fv⟩]
        unless !rFVar.hasFVar && rFVar.hasLooseBVars do
          throwError "`abstract` did not traverse field #{i} of `{ctorName}`"

        let eBVar ← buildCtorExpr ctorName fieldTypes (some i) termBVar1
        unless eBVar.liftLooseBVars 0 1 != eBVar do
          throwError "`liftLooseBVars` did not traverse field #{i} of `{ctorName}`"
        unless eBVar.instantiate #[mkConst `v0, mkConst `v1] != eBVar do
          throwError "`instantiate` did not traverse field #{i} of `{ctorName}`"
