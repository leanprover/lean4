/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Basic
import Lean.Meta.Tactic.Refl
import Lean.Meta.Tactic.Assumption
import Lean.Meta.SameCtorUtils
import Init.Omega
import Lean.Meta.Tactic.Subst
import Lean.Meta.Tactic.Simp.Attr
import Lean.OriginalConstKind
public section
namespace Lean.Meta

private def mkAnd? (args : Array Expr) : Option Expr := Id.run do
  if args.isEmpty then
    return none
  else
    let mut result := args.back!
    for arg in args.reverse[1...*] do
      result := mkApp2 (mkConst ``And) arg result
    return result

def elimOptParam (type : Expr) : CoreM Expr := do
  Core.transform type fun e =>
    if e.isAppOfArity ``optParam 2 then
      return TransformStep.visit (e.getArg! 0)
    else
      return .continue

private def mkEqs (args1 args2 : Array Expr) (skipIfPropOrEq : Bool := true) : MetaM (Array Expr) := do
  let mut eqs := #[]
  for arg1 in args1, arg2 in args2 do
    let arg1Type ← inferType arg1
    if !skipIfPropOrEq then
      eqs := eqs.push (← mkEqHEq arg1 arg2)
    else if !(← isProp arg1Type) && arg1 != arg2 then
      eqs := eqs.push (← mkEqHEq arg1 arg2)
  return eqs

private def injTheoremFailureHeader (ctorName : Name) : MessageData :=
  m!"failed to prove injectivity theorem for constructor `{ctorName}`, use 'set_option genInjectivity false' to disable the generation"

private def throwInjectiveTheoremFailure {α} (ctorName : Name) (mvarId : MVarId) : MetaM α :=
  throwError "{injTheoremFailureHeader ctorName}{indentD <| MessageData.ofGoal mvarId}"

private def splitAndAssumption (mvarId : MVarId) (ctorName : Name) : MetaM Unit := do
  (←  mvarId.splitAnd).forM fun mvarId =>
    unless (← mvarId.assumptionCore) do
      throwInjectiveTheoremFailure ctorName mvarId

def mkInjectiveTheoremNameFor (ctorName : Name) : Name :=
  ctorName ++ `inj

def mkInjectiveEqTheoremNameFor (ctorName : Name) : Name :=
  ctorName ++ `injEq

/-!
For each constructor, `mkInjectiveTheoremsFor` builds a single telescope for `.inj` and `.injEq`.
It contains the parameters, the arguments on the left, and fresh arguments on the right for
fields that are not fixed by the result indices. Both sides share the remaining arguments.

While the telescope is open, we build the equality of constructor applications `eq` and the
conjunction of field equalities `andEqs` once. We use them to construct both the statements
and proofs of `.inj` (`eq → andEqs`) and `.injEq` (`eq = andEqs`) without reopening either
theorem type. Only `.inj` makes all the binders implicit.
-/

private def mkInjectiveTheorem (ctorVal : ConstructorVal) (xs : Array Expr)
    (eq andEqs : Expr) : MetaM Unit := do
  let name := mkInjectiveTheoremNameFor ctorVal.name
  withTraceNode `Meta.injective (msg := (fun _ => return m!"generating `{name}`")) do
  withImplicitBinderInfos xs do
  let type ← mkForallFVars xs (← mkArrow eq andEqs)
  trace[Meta.injective] "type: {type}"
  let value ← withLocalDeclD (← mkFreshUserName `x) eq fun h => do
    let nc ← withTransparency .default <| mkNoConfusion andEqs h
    let kType := (← whnfForall (← inferType nc)).bindingDomain!
    forallTelescope kType fun hs _ => do
      let mut proofs := #[]
      for h in hs do
        let t ← inferType h
        -- Fields fixed by the result indices have no conjunct in the conclusion.
        if let some (_, a, b) := t.eq? then
          if a == b then continue
        else if let some (α, a, β, b) := t.heq? then
          if a == b then continue
          if ← isDefEq α β then
            proofs := proofs.push (← mkEqOfHEq h (check := false))
            continue
        proofs := proofs.push h
      let k ← mkLambdaFVars hs (← mkAndIntroN proofs.toList)
      mkLambdaFVars (xs.push h) (mkApp nc k)
  addDecl <| .thmDecl { name, levelParams := ctorVal.levelParams, type, value }

/-- For independent fields, apply congruence to the constructor one argument at a time. -/
private def mkCtorCongr (ctor andEqs : Expr) (numFields : Nat) : MetaM Expr :=
  withLocalDeclD `h andEqs fun h => do
    let mut proof ← mkEqRefl ctor
    let mut eqs := h
    for _ in [:numFields - 1] do
      proof ← mkCongr proof (mkProj ``And 0 eqs)
      eqs := mkProj ``And 1 eqs
    mkLambdaFVars #[h] (← mkCongr proof eqs)

private def mkCtorEqBySubst (ctorName : Name) (eq andEqs : Expr) : MetaM Expr := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar (← mkArrow andEqs eq)
  let mut goal := mvar.mvarId!
  while true do
    let t ← goal.getType
    let some (conj, body) := t.arrow? | break
    match_expr conj with
    | And lhs rhs =>
      let [goal'] ← goal.applyN (mkApp3 (mkConst `Lean.injEq_helper) lhs rhs body) 1
        | throwError (injTheoremFailureHeader ctorName)
      goal := goal'
    | _ => pure ()
    (_, goal) ← introSubstEq goal
  try goal.refl catch _ => throwError (injTheoremFailureHeader ctorName)
  instantiateMVars mvar

private def mkInjectiveEqTheorem (ctorVal : ConstructorVal) (xs : Array Expr)
    (ctor eq andEqs : Expr) (useCongr : Bool) : MetaM Unit := do
  let name := mkInjectiveEqTheoremNameFor ctorVal.name
  withTraceNode `Meta.injective (msg := (fun _ => return m!"generating `{name}`")) do
  let type ← mkForallFVars xs (← mkEq eq andEqs)
  trace[Meta.injective] "type: {type}"
  let inj := mkConst (mkInjectiveTheoremNameFor ctorVal.name) (ctorVal.levelParams.map mkLevelParam)
  let rev ← if useCongr then
    mkCtorCongr ctor andEqs ctorVal.numFields
  else
    mkCtorEqBySubst ctorVal.name eq andEqs
  let value ← mkLambdaFVars xs (mkApp4 (mkConst ``Eq.propIntro) eq andEqs (mkAppN inj xs) rev)
  addDecl <| .thmDecl { name, levelParams := ctorVal.levelParams, type, value }
  addSimpTheorem (ext := simpExtension) name (post := true) (inv := false) AttributeKind.global (prio := eval_prio default)

private def mkInjectiveTheoremsFor (ctorVal : ConstructorVal) : MetaM Unit := do
  let us := ctorVal.levelParams.map mkLevelParam
  let ctorType ← elimOptParam ctorVal.type
  forallBoundedTelescope ctorType ctorVal.numParams fun params type =>
  forallTelescope type fun args1 resultType => do
    let rec mkArgs2 (i : Nat) (type : Expr) (args2 args2New : Array Expr) (nondep : Bool) : MetaM Unit := do
      if h : i < args1.size then
        let .forallE n d b _ ← whnf type | throwError "unexpected constructor type for `{ctorVal.name}`"
        let arg1 := args1[i]
        if occursOrInType (← getLCtx) arg1 resultType then
          mkArgs2 (i+1) (b.instantiate1 arg1) (args2.push arg1) args2New false
        else
          withLocalDeclD n d fun arg2 =>
            mkArgs2 (i+1) (b.instantiate1 arg2) (args2.push arg2) (args2New.push arg2)
              (nondep && type.isArrow)
      else
        let eqs ← mkEqs args1 args2
        let some andEqs := mkAnd? eqs | return
        let ctor := mkAppN (mkConst ctorVal.name us) params
        let eq ← mkEq (mkAppN ctor args1) (mkAppN ctor args2)
        let xs := params ++ args1 ++ args2New
        mkInjectiveTheorem ctorVal xs eq andEqs
        mkInjectiveEqTheorem ctorVal xs ctor eq andEqs (nondep && eqs.size == ctorVal.numFields)
    -- An optional parameter's default can depend on an earlier field in the actual constructor.
    mkArgs2 0 type #[] #[] (ctorType == ctorVal.type)

register_builtin_option genInjectivity : Bool := {
  defValue := true
  descr    := "generate injectivity theorems for inductive datatype constructors. \
    Temporarily (for bootstrapping reasons) also controls the generation of the
    `ctorIdx` definition."
}

def mkInjectiveTheorems (declName : Name) : MetaM Unit := do
  if (← getEnv).contains ``Eq.propIntro && genInjectivity.get (← getOptions) &&  !(← isInductivePredicate declName) &&
      (← isLargeEliminating declName) then
    withTraceNode `Meta.injective (fun _ => return m!"{declName}") do
    let info ← getConstInfoInduct declName
    unless info.isUnsafe do
      -- Generated proofs must not capture hypotheses from the surrounding context (#2188).
      withLCtx {} {} do
      for ctor in info.ctors do
        withExporting (isExporting := !isPrivateName ctor && !isAbstractInductive (← getEnv) declName) do
          let ctorVal ← getConstInfoCtor ctor
          if ctorVal.numFields > 0 then
            mkInjectiveTheoremsFor ctorVal

builtin_initialize
  registerTraceClass `Meta.injective

def getCtorAppIndices? (ctorApp : Expr) : MetaM (Option (Array Expr)) := do
  let type ← whnfD (← inferType ctorApp)
  type.withApp fun typeFn typeArgs => do
    let .const declName _ := typeFn | return none
    let .inductInfo val ← getConstInfo declName | return none
    if val.numIndices == 0 then return some #[]
    return some typeArgs[val.numParams...*].toArray

private structure MkHInjTypeResult where
  thmType : Expr
  us : List Level
  numIndices : Nat

private def mkHInjType? (ctorVal : ConstructorVal) : MetaM (Option MkHInjTypeResult) := do
  let us := ctorVal.levelParams.map mkLevelParam
  let type ← elimOptParam ctorVal.type
  forallTelescope type fun args1 _ =>
  withImplicitBinderInfos args1 do
    let params1 := args1[:ctorVal.numParams]
    let k (args2 : Array Expr) : MetaM (Option MkHInjTypeResult) := do
      let params2 := args2[:ctorVal.numParams]
      let lhs := mkAppN (mkConst ctorVal.name us) args1
      let rhs := mkAppN (mkConst ctorVal.name us) args2
      let eq ← mkEqHEq lhs rhs
      let eqs ← mkEqs args1 args2
      if let some andEqs := mkAnd? eqs then
        let result ← mkArrow eq andEqs
        let some idxs1 ← getCtorAppIndices? lhs | return none
        let some idxs2 ← getCtorAppIndices? rhs | return none
        -- **Note**: We dot not skip here because the type of `noConfusion` does not.
        let idxEqs ← mkEqs (params1 ++ idxs1) (params2 ++ idxs2) (skipIfPropOrEq := false)
        let result ← mkArrowN idxEqs result
        let thmType ← mkForallFVars args1 (← mkForallFVars args2 result)
        return some { thmType, us, numIndices := idxs1.size }
      else
        return none
    let rec mkArgs2 (i : Nat) (type : Expr) (args2 : Array Expr) : MetaM (Option MkHInjTypeResult) := do
      if h : i < args1.size then
        let .forallE n d b _  ← whnf type | throwError "unexpected constructor type for `{ctorVal.name}`"
        let arg1 := args1[i]
        withLocalDecl n .implicit d fun arg2 =>
          mkArgs2 (i + 1) (b.instantiate1 arg2) (args2.push arg2)
      else
        k args2
    mkArgs2 0 type #[]

private def failedToGenHInj (ctorVal : ConstructorVal) : MetaM α :=
  throwError "failed to generate heterogeneous injectivity theorem for `{ctorVal.name}`"

private partial def mkHInjectiveTheoremValue? (ctorVal : ConstructorVal) (typeInfo : MkHInjTypeResult) : MetaM (Option Expr) := do
  forallTelescopeReducing typeInfo.thmType fun xs type => do
    let noConfusionName := ctorVal.induct.str "noConfusion"
    let noConfusion := mkConst noConfusionName (0 :: typeInfo.us)
    let noConfusion := mkApp noConfusion type
    let n := xs.size - ctorVal.numParams - typeInfo.numIndices - 1
    let eqs := xs[n...*].toArray
    let eqExprs ← eqs.mapM fun x => do
      match_expr (← inferType x) with
      | Eq _ lhs rhs => return (lhs, rhs)
      | HEq _ lhs _ rhs => return (lhs, rhs)
      | _ => failedToGenHInj ctorVal
    let (args₁, args₂) := eqExprs.unzip
    let noConfusion := mkAppN (mkAppN (mkAppN noConfusion args₁) args₂) eqs
    let .forallE _ d _ _ ← whnf (← inferType noConfusion) | failedToGenHInj ctorVal
    let mvar ← mkFreshExprSyntheticOpaqueMVar d
    let noConfusion := mkApp noConfusion mvar
    let mvarId := mvar.mvarId!
    let (_, mvarId) ← mvarId.intros
    splitAndAssumption mvarId ctorVal.name
    let result ← instantiateMVars noConfusion
    mkLambdaFVars xs result

private def hinjSuffix := "hinj"

def mkHInjectiveTheoremNameFor (ctorName : Name) : Name :=
  ctorName.str hinjSuffix

private def mkHInjectiveTheorem? (thmName : Name) (ctorVal : ConstructorVal) : MetaM (Option TheoremVal) := do
  let some typeInfo ← mkHInjType? ctorVal | return none
  let some value ← mkHInjectiveTheoremValue? ctorVal typeInfo | return none
  return some { name := thmName, value, levelParams := ctorVal.levelParams, type := typeInfo.thmType }

builtin_initialize registerReservedNamePredicate (· == hinjSuffix) fun env n =>
  match n with
  | .str p "hinj" =>
    if let some (.ctorInfo ctorVal) := env.find? p then
      env.find? ctorVal.induct matches some (.inductInfo { hasLargeElim := true, .. })
    else
      false
  | _ => false

builtin_initialize
  registerReservedNameAction fun name => do
    let .str p "hinj" := name | return false
    let some (.ctorInfo ctorVal) := (← getEnv).find? p | return false
    unless (← isLargeEliminating ctorVal.induct) do return false
    MetaM.run' do
    if (← mkHInjType? ctorVal).isNone then return false
    realizeConst p name do
      let some thmVal ← mkHInjectiveTheorem? name ctorVal | failedToGenHInj ctorVal
      addDecl (← mkThmOrUnsafeDef thmVal)
    return true

end Lean.Meta
