/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Data.Array
public import Lean.Elab.PreDefinition.Basic
public import Lean.Elab.PreDefinition.WF.Basic
public import Lean.Meta.ArgsPacker
public import Lean.Meta.Match.MatcherApp.Transform
public import Lean.Meta.Tactic.Cleanup
public import Lean.Util.HasConstCache

public section

namespace Lean.Elab.WF
open Lean Meta

register_builtin_option debug.definition.wf.replaceRecApps : Bool := {
    defValue := false
    descr    := "Type check every step of the well-founded definition translation"
  }

/--
Creates a subgoal for a recursive call, as an unsolved `MVar`. The goal is cleaned up, and
the current syntax reference is stored in the `MVar`’s type as a `RecApp` marker, for
use by `solveDecreasingGoals` below.
-/
private def mkDecreasingProof (decreasingProp : Expr) : TermElabM Expr := do
  -- We store the current Ref in the MVar as a RecApp annotation around the type
  let ref ← getRef
  let ty := mkRecAppWithSyntax decreasingProp ref
  let mvar ← mkFreshExprSyntheticOpaqueMVar ty
  let mvarId := mvar.mvarId!
  let _mvarId ← mvarId.cleanup
  return mvar

/--
Below we need a way to identify local contexts, and check if one is included in the other.
We use the last free variable for that. This works because

* the code below never sees an empty context
* contexts are extended with fresh variable names
* we do not clear free variable in this code
-/
private def LCtxId := FVarId

private def getLCtxId : MetaM LCtxId := do
  let lctx := (← getLCtx)
  if lctx.isEmpty then
    throwError "unexpected empty local context"
  return lctx.decls[lctx.size - 1]!.get!.fvarId

private def LCtxId.isValid (lctxid : LCtxId) : MetaM Bool :=
  return (← getLCtx).contains lctxid

/--
Since `replaceRecApp` looks at the whole context (by way of `mkDecreasingProof`), a cache entry
for it is only valid in the current local context, or a sub-context. We use a `LctxId` to track
that, and ignore cache entries that come from a deeper context.

In the case where we first see a recursive application in a deeper context, and later the same
call in a less deep context, we thus get two proof obligations. We catch that situation later in
`assignSubsumed` and the user should only see the more general one.
-/
private abbrev RecM (recFnName : Name) :=
  StateRefT (HasConstCache #[recFnName]) $ StateRefT (ExprMap (Expr × LCtxId)) TermElabM

private partial def replaceRecApps (recFnName : Name) (fixedPrefixSize : Nat) (F : Expr) (e : Expr) : TermElabM Expr := do
  trace[Elab.definition.wf] "replaceRecApps:{indentExpr e}"
  trace[Elab.definition.wf] "type of functorial {F} is{indentExpr (← inferType F)}"
  let e ← loop F e |>.run' {} |>.run' {}
  return e
where
  processRec (F : Expr) (e : Expr) : RecM recFnName Expr := do
    if e.getAppNumArgs < fixedPrefixSize + 1 then
      trace[Elab.definition.wf] "replaceRecApp: eta-expanding{indentExpr e}"
      loop F (← etaExpand e)
    else
      let args := e.getAppArgs
      let r := mkApp F (← loop F args[fixedPrefixSize]!)
      let decreasingProp := (← whnf (← inferType r)).bindingDomain!
      let r := mkApp r (← mkDecreasingProof decreasingProp)
      return mkAppN r (← args[fixedPrefixSize<...*].toArray.mapM (loop F))

  processApp (F : Expr) (e : Expr) : RecM recFnName Expr := do
    if e.isAppOf recFnName then
      processRec F e
    else
      e.withApp fun f args => return mkAppN (← loop F f) (← args.mapM (loop F))

  containsRecFn (e : Expr) : RecM recFnName Bool := do
    modifyGet (HasConstCache.contains e |>.run)

  loop (F : Expr) (e : Expr) : RecM recFnName Expr := do
    if !(← containsRecFn e) then
      return e
    if let some (newE, lctxId) := (← getThe (ExprMap _)).get? e then
      -- only use if the local context is still valid, else ignore and override
      if (← LCtxId.isValid lctxId) then
        return newE
    let e' ← loopGo F e
    -- we only ever extend the local context in this procedure
    -- so it should suffice to check the last fvar
    -- (note that we assume here that the local context is not empty)
    let lctxId ← getLCtxId
    modifyThe (ExprMap _) fun map => map.insert e (e', lctxId)
    if (debug.definition.wf.replaceRecApps.get (← getOptions)) then
      withTransparency .all do withNewMCtxDepth do
        unless (← isTypeCorrect e') do
          throwError "Type error introduced when transforming{indentExpr e}\nto{indentExpr e'}"
        let t1 ← inferType e
        let t2 ← inferType e'
        unless (← isDefEq t1 t2) do
          let (t1, t2) ← addPPExplicitToExposeDiff t1 t2
          throwError "Type not preserved transforming{indentExpr e}\nto{indentExpr e'}\nType was{indentExpr t1}\nand now is{indentExpr t2}"
    return e'

  loopGo (F : Expr) (e : Expr) : RecM recFnName Expr := do
    match e with
    | Expr.lam n d b c =>
      withLocalDecl n c (← loop F d) fun x => do
        mkLambdaFVars #[x] (← loop F (b.instantiate1 x))
    | Expr.forallE n d b c =>
      withLocalDecl n c (← loop F d) fun x => do
        mkForallFVars #[x] (← loop F (b.instantiate1 x))
    | Expr.letE n type val body nondep =>
      mapLetDecl n (← loop F type) (← loop F val) (nondep := nondep) (usedLetOnly := false) fun x => do
        loop F (body.instantiate1 x)
    | Expr.mdata d b =>
      if let some stx := getRecAppSyntax? e then
        withRef stx <| loop F b
      else
        return mkMData d (← loop F b)
    | Expr.proj n i e => return mkProj n i (← loop F e)
    | Expr.const .. => if e.isConstOf recFnName then processRec F e else return e
    | Expr.app .. =>
      match (← matchMatcherApp? (alsoCasesOn := true) e) with
      | some matcherApp =>
        if let some matcherApp ← matcherApp.addArg? F then
          let altsNew ← matcherApp.alts.zipWithM (bs := matcherApp.altNumParams) fun alt numParams =>
            lambdaBoundedTelescope alt (numParams + 1) fun xs altBody => do
              unless xs.size = (numParams + 1) do
                throwError "unexpected matcher application alternative{indentExpr alt}\nat application{indentExpr e}"
              let FAlt := xs[numParams]!
              let altBody' ← loop FAlt altBody
              mkLambdaFVars xs altBody'
          return { matcherApp with alts := altsNew, discrs := (← matcherApp.discrs.mapM (loop F)) }.toExpr
        else
          processApp F e
      | none => processApp F e
    | e =>
      ensureNoRecFn #[recFnName] e
      pure e

/-- Refine `F` over `PSum.casesOn` -/
private partial def processSumCasesOn (x F val : Expr) (k : (x : Expr) → (F : Expr) → (val : Expr) → TermElabM Expr) : TermElabM Expr := do
  if x.isFVar && val.isAppOfArity ``PSum.casesOn 6 && val.getArg! 3 == x && (val.getArg! 4).isLambda && (val.getArg! 5).isLambda then
    let args := val.getAppArgs
    let α := args[0]!
    let β := args[1]!
    let FDecl ← F.fvarId!.getDecl
    let (motiveNew, u) ← lambdaTelescope args[2]! fun xs type => do
      let type ← mkArrow (FDecl.type.replaceFVar x xs[0]!) type
      return (← mkLambdaFVars xs type, ← getLevel type)
    let mkMinorNew (ctorName : Name) (minor : Expr) : TermElabM Expr :=
      lambdaBoundedTelescope minor 1 fun xs body => do
        let xNew := xs[0]!
        let FTypeNew := FDecl.type.replaceFVar x (← mkAppOptM ctorName #[α, β, xNew])
        withLocalDeclD FDecl.userName FTypeNew fun FNew => do
          mkLambdaFVars #[xNew, FNew] (← processSumCasesOn xNew FNew body k)
    let minorLeft ← mkMinorNew ``PSum.inl args[4]!
    let minorRight ← mkMinorNew ``PSum.inr args[5]!
    let result := mkAppN (mkConst ``PSum.casesOn [u, (← getLevel α), (← getLevel β)]) #[α, β, motiveNew, x, minorLeft, minorRight, F]
    return result
  else
    k x F val

/-- Refine `F` over `PSigma.casesOn` -/
private partial def processPSigmaCasesOn (x F val : Expr) (k : (F : Expr) → (val : Expr) → TermElabM Expr) : TermElabM Expr := do
  if x.isFVar && val.isAppOfArity ``PSigma.casesOn 5 && val.getArg! 3 == x && (val.getArg! 4).isLambda && (val.getArg! 4).bindingBody!.isLambda then
    let args := val.getAppArgs
    let [_, u, v] := val.getAppFn.constLevels! | unreachable!
    let α := args[0]!
    let β := args[1]!
    let FDecl ← F.fvarId!.getDecl
    let (motiveNew, w) ← lambdaTelescope args[2]! fun xs type => do
      let type ← mkArrow (FDecl.type.replaceFVar x xs[0]!) type
      return (← mkLambdaFVars xs type, ← getLevel type)
    let minor ← lambdaTelescope args[4]! fun xs body => do
        let a := xs[0]!
        let xNew := xs[1]!
        let valNew ← mkLambdaFVars xs[2...*] body
        let FTypeNew := FDecl.type.replaceFVar x (← mkAppOptM `PSigma.mk #[α, β, a, xNew])
        withLocalDeclD FDecl.userName FTypeNew fun FNew => do
          mkLambdaFVars #[a, xNew, FNew] (← processPSigmaCasesOn xNew FNew valNew k)
    let result := mkAppN (mkConst ``PSigma.casesOn [w, u, v]) #[α, β, motiveNew, x, minor, F]
    return result
  else
    k F val

private def applyDefaultDecrTactic (mvarId : MVarId) : TermElabM Unit := do
  let remainingGoals ← Tactic.run mvarId do
    applyCleanWfTactic
    Tactic.evalTactic (← `(tactic| decreasing_tactic))
  unless remainingGoals.isEmpty do
    Term.reportUnsolvedGoals remainingGoals

/--
Given an array of MVars, assign MVars with equal type and subsumed local context to each other.
Returns those MVar that did not get assigned.
-/
def assignSubsumed (mvars : Array MVarId) : MetaM (Array MVarId) :=
  mvars.filterPairsM fun mv₁ mv₂ => do
    let mvdecl₁ ← mv₁.getDecl
    let mvdecl₂ ← mv₂.getDecl
    if mvdecl₁.type == mvdecl₂.type then
      -- same goals; check contexts.
        if mvdecl₁.lctx.isSubPrefixOf mvdecl₂.lctx then
          -- mv₁ is better
          mv₂.assign (.mvar mv₁)
          return (true, false)
        if mvdecl₂.lctx.isSubPrefixOf mvdecl₁.lctx then
          -- mv₂ is better
          mv₁.assign (.mvar mv₂)
          return (false, true)
    return (true, true)

/--
The subgoals, created by `mkDecreasingProof`, are of the form `[data _recApp: rel arg param]`, where
`param` is the `PackMutual`'ed parameter of the current function, and thus we can peek at that to
know which function is making the call.
The close coupling with how arguments are packed and termination goals look like is not great,
but it works for now.
-/
def groupGoalsByFunction (argsPacker : ArgsPacker) (numFuncs : Nat) (goals : Array MVarId) : MetaM (Array (Array MVarId)) := do
  let mut r := .replicate numFuncs #[]
  for goal in goals do
    let type ← goal.getType
    let (.mdata _ (.app _ param)) := type
        | throwError "MVar does not look like a recursive call:{indentExpr type}"
    let some (funidx, _) := argsPacker.unpack param
        | throwError "Cannot unpack param, unexpected expression:{indentExpr param}"
    r := r.modify funidx (·.push goal)
  return r

/--
Runs `k` on fresh copies of `goals`, then assigns each goal the proof found for its copy, without
a top-level type hint. `clean_wf` only changes the goal definitionally, so it leaves such a hint
with the original goal type, which mentions the measure of the whole function block. Without it,
the auxiliary lemmas that the proofs are abstracted into get the cleaned-up type instead.
-/
private def withGoalCopies (goals : Array MVarId) (k : Array MVarId → TermElabM Unit) :
    TermElabM Unit := do
  let copies ← goals.mapM fun goal => goal.withContext do
    return (← mkFreshExprSyntheticOpaqueMVar (← goal.getType) (← goal.getTag)).mvarId!
  k copies
  for goal in goals, copy in copies do
    let proof ← instantiateMVars (.mvar copy)
    goal.assign (if proof.isAppOfArity ``id 2 then proof.appArg! else proof)

def solveDecreasingGoals (funNames : Array Name) (argsPacker : ArgsPacker) (decrTactics : Array (Option DecreasingBy)) (value : Expr) : MetaM Expr :=
  -- entering proof
  withoutExporting do
  let goals ← getMVarsNoDelayed value
  let goals ← assignSubsumed goals
  let goalss ← groupGoalsByFunction argsPacker decrTactics.size goals
  for funName in funNames, goals in goalss, decrTactic? in decrTactics do
    Lean.Elab.Term.TermElabM.run' do
    Term.withDeclName funName do
      match decrTactic? with
      | none => do
        for goal in goals do
          let type ← goal.getType
          let some ref := getRecAppSyntax? (← goal.getType)
            | throwError "MVar not annotated as a recursive call:{indentExpr type}"
          goal.setType type.mdataExpr!
          withGoalCopies #[goal] fun copies => withRef ref <| applyDefaultDecrTactic copies[0]!
      | some decrTactic => withRef decrTactic.ref do
        goals.forM fun goal => do goal.setType (← goal.getType).mdataExpr!
        unless goals.isEmpty do -- unlikely to be empty
          withGoalCopies goals fun goals => do
            -- make info from `runTactic` available
            goals.forM fun goal => pushInfoTree (.hole goal)
            let remainingGoals ← Tactic.run goals[0]! do
              Tactic.setGoals goals.toList
              applyCleanWfTactic
              Tactic.withTacticInfoContext decrTactic.ref do
                Tactic.evalTactic decrTactic.tactic
            unless remainingGoals.isEmpty do
              Term.reportUnsolvedGoals remainingGoals
  instantiateMVars value

def isNatLtWF (wfRel : Expr) : MetaM (Option Expr) := do
  match_expr wfRel with
  | WellFoundedRelation.invImage _ β f wfRelβ =>
    unless (← isDefEq β (mkConst ``Nat)) do return none
    unless (← isDefEq wfRelβ (mkConst ``Nat.wellFoundedRelation)) do return none
    return f
  | _ => return none

def mkFix (preDef : PreDefinition) (prefixArgs : Array Expr) (argsPacker : ArgsPacker)
    (wfRel : Expr) (funNames : Array Name) (decrTactics : Array (Option DecreasingBy)) :
    TermElabM Expr := do
  let type ← instantiateForall preDef.type prefixArgs
  let (wfFix, varName) ← forallBoundedTelescope type (some 1) fun x type => do
    let x := x[0]!
    let varName ← x.fvarId!.getUserName -- See comment below.
    let α ← inferType x
    let u ← getLevel α
    let v ← getLevel type
    let motive ← mkLambdaFVars #[x] type
    if let some measure ← isNatLtWF wfRel then
      return (mkApp3 (mkConst `WellFounded.Nat.fix [u, v]) α motive measure, varName)
    else
      let rel := mkApp2 (mkConst ``WellFoundedRelation.Rel [u]) α wfRel
      let wf  := mkProj ``WellFoundedRelation 1 wfRel
      let wf ← mkAppM `Lean.opaqueId #[wf]
      return (mkApp4 (mkConst ``WellFounded.fix [u, v]) α motive rel wf, varName)
  forallBoundedTelescope (← whnf (← inferType wfFix)).bindingDomain! (some 2) fun xs _ => do
    let x   := xs[0]!
    -- Remark: we rename `x` here to make sure we preserve the variable name in the
    -- decreasing goals when the function has only one non fixed argument.
    -- This renaming is irrelevant if the function has multiple non fixed arguments. See `process*` functions above.
    let lctx := (← getLCtx).setUserName x.fvarId! varName
    withLCtx' lctx do
      let F   := xs[1]!
      let val := preDef.value.beta (prefixArgs.push x)
      let val ← processSumCasesOn x F val fun x F val => do
        processPSigmaCasesOn x F val (replaceRecApps preDef.declName prefixArgs.size)
      let val ← solveDecreasingGoals funNames argsPacker decrTactics val
      mkLambdaFVars prefixArgs (mkApp wfFix (← mkLambdaFVars #[x, F] val))

end Lean.Elab.WF
