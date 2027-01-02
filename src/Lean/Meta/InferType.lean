/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Data.LBool
public import Lean.Meta.Basic
import Init.Data.Range.Polymorphic.Iterators

public section

namespace Lean

open Lean

/--
Auxiliary function for instantiating the loose bound variables in `e` with `args[start...stop]`.
This function is similar to `instantiateRevRange`, but it applies beta-reduction when
we instantiate a bound variable with a lambda expression.

If `args` contains no lambda expressions, it is equivalent to `instantiateRevRange`, and in fact
it will call `instantiateRevRange` for efficiency.

Example: Given the term `#0 a`, and `start := 0, stop := 1, args := #[fun x => x]` the result is
`a` instead of `(fun x => x) a`.
This reduction is useful when we are inferring the type of eliminator-like applications.
For example, given `(n m : Nat) (f : Nat → Nat) (h : m = n)`,
the type of `Eq.subst (motive := fun x => f m = f x) h rfl`
is `motive n` which is `(fun (x : Nat) => f m = f x) n`.
This function reduces the new application to `f m = f n`.

We use this to implement `inferAppType`.
-/
partial def Expr.instantiateBetaRevRange (e : Expr) (start : Nat) (stop : Nat) (args : Array Expr) : Expr :=
  if e.hasLooseBVars && stop > start then
    assert! stop ≤ args.size
    if args.any (·.consumeMData.isLambda) start stop then
      visit e 0 |>.run
    else
      -- If there are no lambdas, then `instantiateRevRange` suffices.
      instantiateRevRange e start stop args
  else
    e
where
  /--
  Visit a bvar `e := .bvar vidx`, assuming `offset < e.looseBVarRange`.
  -/
  visitBVar (vidx : Nat) (offset : Nat) : Expr :=
    -- Recall that `looseBVarRange` for `Expr.bvar` is `vidx+1`.
    -- So, we must have `offset ≤ vidx`, since `offset < e.looseBVarRange`
    let n := stop - start
    if vidx < offset + n then
      args[stop - (vidx - offset) - 1]!.liftLooseBVars 0 offset
    else
      Expr.bvar (vidx - n)
  visitWithoutBeta (e : Expr) (offset : Nat) : MonadStateCacheT (ExprStructEq × Nat) Expr Id Expr := do
    if offset >= e.looseBVarRange then
      -- `e` doesn't have free variables
      return e
    else
      match e with
      | .app f a =>
        -- Check the cache only here, since in the other alternative `visit` will check the cache.
        checkCache ({ val := e : ExprStructEq }, offset) fun _ => visitApp e f a offset
      | e => visit e offset
  /-- Visit an application without beta reducing the head -/
  visitApp (e f a : Expr) (offset : Nat) : MonadStateCacheT (ExprStructEq × Nat) Expr Id Expr :=
    return e.updateApp! (← visitWithoutBeta f offset) (← visit a offset)
  visit (e : Expr) (offset : Nat) : MonadStateCacheT (ExprStructEq × Nat) Expr Id Expr :=
    if offset >= e.looseBVarRange then
      -- `e` doesn't have free variables
      return e
    else checkCache ({ val := e : ExprStructEq }, offset) fun _ => do
      match e with
      | .forallE _ d b _ => return e.updateForallE! (← visit d offset) (← visit b (offset+1))
      | .lam _ d b _     => return e.updateLambdaE! (← visit d offset) (← visit b (offset+1))
      | .letE _ t v b _  => return e.updateLetE! (← visit t offset) (← visit v offset) (← visit b (offset+1))
      | .mdata _ b       => return e.updateMData! (← visit b offset)
      | .proj _ _ b      => return e.updateProj! (← visit b offset)
      | .bvar vidx       => return visitBVar vidx offset
      | .app f a =>
        let head := e.getAppFn
        -- try to beta reduce if the head is a bound variable
        if head.isBVar then
          -- using `visit` instead of `visitBVar` for the `offset >= vidx` check and for caching `liftLooseBVars`
          let head ← visit head offset
          let revArgs ← e.getAppRevArgs.mapM (visit · offset)
          return head.betaRev revArgs
        else
          visitApp e f a offset
      -- The following cases are unreachable because they never contain loose bound variables
      | .const .. => unreachable!
      | .fvar ..  => unreachable!
      | .mvar ..  => unreachable!
      | .sort ..  => unreachable!
      | .lit ..   => unreachable!

namespace Meta

/--
Internal recursive entry point for `inferTypeImp`, assuming `withInferTypeConfig` is already active.
-/
@[extern "lean_infer_type_aux"]
private opaque inferTypeAux : Expr → MetaM Expr

def throwFunctionExpected {α} (f : Expr) : MetaM α :=
  throwError "function expected{indentExpr f}"

def throwIncorrectNumberOfLevels {α} (constName : Name) (us : List Level) : MetaM α :=
  throwError "incorrect number of universe levels {mkConst constName us}"

private def skipForalls (type : @& Expr) (n : Nat) (i : Nat) : Expr × Nat :=
  match type with
  | .forallE _ _ b _ => if i < n then skipForalls b n (i + 1) else (type, i)
  | _ => (type, i)

/--
Skips at most `n` leading binders of the type of the constant `c`. Returns the remaining body with
the universe level parameters of `c` instantiated with `us`, and the number of binders skipped.
- If the body does not contain universe level parameters, there is nothing to instantiate.
- If `instantiateTypeLevelParams` has the type of `c` cached at `us`, we skip the binders again in
  the cached type.
- Otherwise, we instantiate only the body. We do not use `instantiateTypeLevelParams` here: it
  would instantiate the binder domains too, and its cache holds a single list of universe
  levels for each constant, which often contain universe metavariables.
-/
private def instantiateTypeBodyLevelParams (c : ConstantVal) (us : List Level) (n : Nat) : MetaM (Expr × Nat) := do
  let (type, i) := skipForalls c.type n 0
  if !type.hasLevelParam then
    return (type, i)
  if let some (us', r) := (← getThe Core.State).cache.instLevelType.find? c.name then
    if us == us' then
      return (r.getForallBodyMaxDepth i, i)
  return (type.instantiateLevelParams c.levelParams us, i)

def inferAppType (f : Expr) (args : Array Expr) : MetaM Expr := do
  /-
  `fType` is the type of `f` after skipping its first `start` binders. Its loose bound variables
  refer to `args[*...start]`.
  -/
  let k (fType : Expr) (start : Nat) : MetaM Expr := do
    let mut fType := fType
    let mut j := 0
    for i in start...args.size do
      match fType with
      | .forallE _ _ b _ => fType := b
      | _ =>
        match (← whnf <| fType.instantiateBetaRevRange j i args) with
        | .forallE _ _ b _ => j := i; fType := b
        | _ => throwFunctionExpected <| mkAppRange f 0 (i+1) args
    return fType.instantiateBetaRevRange j args.size args
  if let .const c us@(_ :: _) := f then
    /-
    The binder domains are not used here. Thus, we skip the binders in the uninstantiated type of
    `c`, and instantiate the universe levels only in the body that remains.
    The levels must be instantiated before the arguments: an argument may contain a universe
    parameter with the same name as one of the parameters of `c`.
    -/
    let cinfo ← getConstVal c
    unless cinfo.levelParams.length == us.length do
      throwIncorrectNumberOfLevels c us
    let (fType, i) ← instantiateTypeBodyLevelParams cinfo us args.size
    k fType i
  else
    k (← inferType f) 0

private def inferAppTypeCore (e : Expr) : MetaM Expr := do
  let f := e.getAppFn
  let nargs := e.getAppNumArgs
  let (fType, start) ← match f with
    | .const c [] =>
      let cinfo ← getConstVal c
      unless cinfo.levelParams.isEmpty do
        throwIncorrectNumberOfLevels c []
      pure (skipForalls cinfo.type nargs 0)
    | .const c us =>
      let cinfo ← getConstVal c
      unless cinfo.levelParams.length == us.length do
        throwIncorrectNumberOfLevels c us
      instantiateTypeBodyLevelParams cinfo us nargs
    | _ =>
      pure (skipForalls (← inferTypeAux f) nargs 0)
  if start == nargs then
    if !fType.hasLooseBVars then
      return fType
    if let .bvar idx := fType then
      if idx < nargs then
        return e.getRevArg! idx
    if nargs == 1 then
      let arg := e.appArg!
      if !arg.consumeMData.isLambda then
        return fType.instantiate1 arg
  let args := e.getAppArgs
  let mut fType := fType
  let mut j := 0
  for i in start...nargs do
    match fType with
    | .forallE _ _ b _ => fType := b
    | _ =>
      match (← whnf <| fType.instantiateBetaRevRange j i args) with
      | .forallE _ _ b _ => j := i; fType := b
      | _ => throwFunctionExpected <| mkAppRange f 0 (i + 1) args
  return fType.instantiateBetaRevRange j nargs args

private def inferConstType (c : Name) (us : List Level) : MetaM Expr := do
  let cinfo ← getConstVal c
  if cinfo.levelParams.length == us.length then
    instantiateTypeLevelParams cinfo us
  else
    throwIncorrectNumberOfLevels c us

/--
A universe level substitution `paramNames := lvls` still to be applied to the type of a constant.
The quick predicates below (`isPropQuick`, `isProofQuick`, `isTypeQuick`) walk the uninstantiated
type and substitute only the levels they inspect: level instantiation does not change the structure
of an expression, and `apply` substitutes a level as `Expr.instantiateLevelParams` does, so they
return the same results as on the instantiated type, without allocating it.
-/
private structure LevelSubst where
  paramNames : List Name := []
  lvls       : List Level := []

@[inline] private def LevelSubst.apply (σ : LevelSubst) (u : Level) : Level :=
  if σ.paramNames.isEmpty then u else u.instantiateParams σ.paramNames σ.lvls

@[inline] private def LevelSubst.applyList (σ : LevelSubst) (us : List Level) : List Level :=
  if σ.paramNames.isEmpty then us else us.map σ.apply

/-- `inferConstType c us`, as the uninstantiated type and the substitution to apply to it. -/
private def inferConstTypeLazy (c : Name) (us : List Level) : MetaM (Expr × LevelSubst) := do
  let cinfo ← getConstVal c
  if cinfo.levelParams.length == us.length then
    return (cinfo.type, { paramNames := cinfo.levelParams, lvls := us })
  else
    throwIncorrectNumberOfLevels c us

private def inferProjTypeAux (structName : Name) (idx : Nat) (e : Expr) : MetaM Expr := do
  let structType ← inferTypeAux e
  let structType ← whnf structType
  let failed {α} : Unit → MetaM α := fun _ => do
    throwError "invalid projection{indentExpr (mkProj structName idx e)}\nfrom type{indentExpr structType}"
  matchConstStructure structType.getAppFn failed fun structVal structLvls ctorVal => do
    unless structVal.name == structName do
      failed ()
    unless structVal.hasProjections do
      failed ()
    let structTypeArgs := structType.getAppArgs
    let numParams := structVal.numParams
    unless structTypeArgs.size >= numParams && ctorVal.levelParams.length == structLvls.length do
      failed ()
    -- The kernel requires a syntactic `forallE` for each constructor parameter and field.
    let .forallE _ d _ _ := ctorVal.type.getForallBodyMaxDepth (numParams + idx) | failed ()
    let d := d.instantiateLevelParams ctorVal.levelParams structLvls
    if !d.hasLooseBVars then return d.consumeTypeAnnotations
    let mut args := structTypeArgs.extract 0 numParams
    for i in [:idx] do
      args := args.push (mkProj structName i e)
    return (d.instantiateBetaRevRange 0 args.size args).consumeTypeAnnotations

/--
Ensure `MetaM` configuration is strong enough for inferring/checking types.
For example, `beta := true` is essential when type checking.

Remark: we previously used the default configuration here, but this is problematic
because it overrides unrelated configurations.
-/
@[inline] def withInferTypeConfig (x : MetaM α) : MetaM α := fun ctx =>
  if inferTypeConfigKey ctx.configKey == ctx.configKey then
    x ctx
  else
    x { ctx with keyedConfig := ctx.keyedConfig.toInferType }

def inferProjType (structName : Name) (idx : Nat) (e : Expr) : MetaM Expr :=
  withInferTypeConfig <| inferProjTypeAux structName idx e

def throwTypeExpected {α} (type : Expr) : MetaM α :=
  throwError "type expected{indentExpr type}"

@[inline] private def getLevelUsing (infer : Expr → MetaM Expr) (type : Expr) : MetaM Level := do
  let typeType ← infer type
  let typeType ← whnfD typeType
  match typeType with
  | Expr.sort lvl     => return lvl
  | Expr.mvar mvarId  =>
    if (← mvarId.isReadOnlyOrSyntheticOpaque) then
      throwTypeExpected type
    else
      let lvl ← mkFreshLevelMVar
      mvarId.assign (mkSort lvl)
      return lvl
  | _ => throwTypeExpected type

private def getLevelAux (type : Expr) : MetaM Level :=
  getLevelUsing inferTypeAux type

/--
If `type : sort` and `sort` reduces to `Sort u` for some `u`, then `getLevel type` returns `u`.

If `sort` is an assignable MVar, then `getLevel type` produces a fresh level metavariable `?u`,
assigns the MVar to `Sort ?u` and returns `?u`.
-/
def getLevel (type : Expr) : MetaM Level :=
  getLevelUsing inferType type

private def inferForallType (e : Expr) : MetaM Expr :=
  forallTelescope e fun xs e => do
    let lvl  ← getLevelAux e
    let lvl  ← xs.foldrM (init := lvl) fun x lvl => do
      let xType    ← inferTypeAux x
      let xTypeLvl ← getLevelAux xType
      return mkLevelIMax' xTypeLvl lvl
    return mkSort lvl.normalize

/-- Infer type of lambda and let expressions -/
private def inferLambdaType (e : Expr) : MetaM Expr :=
  lambdaLetTelescope e fun xs e => do
    let type ← inferTypeAux e
    mkForallFVars (generalizeNondepLet := false) xs type

def throwUnknownMVar {α} (mvarId : MVarId) : MetaM α :=
  throwError "unknown metavariable '?{mvarId.name}'"

private def inferMVarType (mvarId : MVarId) : MetaM Expr := do
  match (← getMCtx).findDecl? mvarId with
  | some d => return d.type
  | none   => throwUnknownMVar mvarId

private def inferFVarType (fvarId : FVarId) : MetaM Expr := do
  match (← getLCtx).find? fvarId with
  | some d => return d.type
  | none   => fvarId.throwUnknown

private def inferCore (e : Expr) : MetaM Expr :=
  match e with
  | .app ..     => inferAppTypeCore e
  | .proj n i s => inferProjTypeAux n i s
  | .forallE .. => inferForallType e
  | .lam ..     => inferLambdaType e
  | .letE ..    => inferLambdaType e
  | _           => unreachable!

@[inline] private def runInferCached (key : ExprConfigCacheKey) (compute : MetaM Expr) : MetaM Expr := do
  match ← (← get).cache.inferType.find? key (fun c => modifyInferTypeCache fun _ => c) with
  | some type => return type
  | none =>
    let type ← compute
    unless type.hasMVar do
      modifyInferTypeCache fun c => c.insert key type
    return type

set_option compiler.exportBorrowAnnotation true in
@[export lean_infer_type_aux]
private partial def inferTypeAuxImp (e : Expr) : MetaM Expr :=
  match e with
  | .fvar fvarId => inferFVarType fvarId
  | .mvar mvarId => inferMVarType mvarId
  | .lit v       => return v.type
  | .sort lvl    => return mkSort (mkLevelSucc lvl)
  | .const c us  => inferConstType c us
  | .mdata _ e   => inferTypeAuxImp e
  | .bvar bidx   => throwError "unexpected bound variable {mkBVar bidx}"
  | _            => do
    let ctx ← read
    if !ctx.cacheInferType || e.hasMVar then
      withIncRecDepth do
        Core.checkInterrupted
        inferCore e
    else
      runInferCached (← mkExprConfigCacheKey e) do
        withIncRecDepth do
          Core.checkInterrupted
          inferCore e

set_option compiler.exportBorrowAnnotation true in
@[export lean_infer_type]
partial def inferTypeImp (e : Expr) : MetaM Expr :=
  match e with
  | .fvar fvarId => inferFVarType fvarId
  | .mvar mvarId => inferMVarType mvarId
  | .lit v       => return v.type
  | .sort lvl    => return mkSort (mkLevelSucc lvl)
  | .const c us  => inferConstType c us
  | .mdata _ e   => inferTypeImp e
  | .bvar bidx   => throwError "unexpected bound variable {mkBVar bidx}"
  | _            => do
    let ctx ← read
    if !ctx.cacheInferType || e.hasMVar then
      withInferTypeConfig <| withIncRecDepth do
        Core.checkInterrupted
        inferCore e
    else
      runInferCached (mkInferTypeCacheKey e ctx.configKey) do
        withInferTypeConfig <| withIncRecDepth do
          Core.checkInterrupted
          inferCore e

/--
Return `LBool.true` if given level is always equivalent to universe level zero.

This is used to implement `isProp`.
-/
private def isAlwaysZero : Level → Bool
  | .zero ..    => true
  | .mvar ..    => false
  | .param ..   => false
  | .succ ..    => false
  | .max u v    => isAlwaysZero u && isAlwaysZero v
  | .imax _ u   => isAlwaysZero u

/--
`isArrowProp type n` is an "approximate" predicate which returns `LBool.true`
if `type` is of the form `A_1 → ... → A_n → Prop`.

Remark: `type` can be a dependent arrow.
-/
private partial def isArrowProp (σ : LevelSubst) : Expr → Nat → MetaM LBool
  | .sort u,          0   => return isAlwaysZero (← instantiateLevelMVars (σ.apply u)) |>.toLBool
  | .forallE ..,      0   => return LBool.false
  | .forallE _ _ b _, n+1 => isArrowProp σ b n
  | .letE _ _ _ b _,  n   => isArrowProp σ b n
  | .mdata _ e,       n   => isArrowProp σ e n
  | _,                _   => return LBool.undef

/--
`isPropQuickApp σ f n` is an "approximate" predicate which returns `LBool.true`
if `f` applied to `n` arguments is a proposition, where `f` is a subterm of a constant's type still
to be instantiated with `σ` (see `LevelSubst`).
-/
private partial def isPropQuickApp (σ : LevelSubst) : Expr → Nat → MetaM LBool
  | .const c lvls,   arity   => do
    let (constType, σ') ← inferConstTypeLazy c (σ.applyList lvls); isArrowProp σ' constType arity
  | .fvar fvarId,    arity   => do let fvarType  ← inferFVarType fvarId;  isArrowProp {} fvarType arity
  | .mvar mvarId,    arity   => do let mvarType  ← inferMVarType mvarId;  isArrowProp {} mvarType arity
  | .app f ..,       arity   => isPropQuickApp σ f (arity+1)
  | .mdata _ e,      arity   => isPropQuickApp σ e arity
  | .letE _ _ _ b _, arity   => isPropQuickApp σ b arity
  | .lam ..,         0       => return LBool.false
  | .lam _ _ b _,    arity+1 => isPropQuickApp σ b arity
  | _,               _       => return LBool.undef

/-- `isPropQuick` for a subterm of a constant's type still to be instantiated with `σ`. -/
private partial def isPropQuickCore (σ : LevelSubst) : Expr → MetaM LBool
  | .bvar ..          => return LBool.undef
  | .lit ..           => return LBool.false
  | .sort ..          => return LBool.false
  | .lam ..           => return LBool.false
  | .letE _ _ _ b _   => isPropQuickCore σ b
  | .proj ..          => return LBool.undef
  | .forallE _ _ b _  => isPropQuickCore σ b
  | .mdata _ e        => isPropQuickCore σ e
  | .const c lvls     => do
    let (constType, σ') ← inferConstTypeLazy c (σ.applyList lvls); isArrowProp σ' constType 0
  | .fvar fvarId      => do let fvarType  ← inferFVarType fvarId;  isArrowProp {} fvarType 0
  | .mvar mvarId      => do let mvarType  ← inferMVarType mvarId;  isArrowProp {} mvarType 0
  | .app f ..         => isPropQuickApp σ f 1

/--
`isPropQuick e` is an "approximate" predicate which returns `LBool.true`
if `e` is a proposition.
-/
def isPropQuick (e : Expr) : MetaM LBool :=
  isPropQuickCore {} e

/--
`isProp e` returns `true` if `e` is a proposition.

If `e` contains metavariables, it may not be possible to decide whether it is a proposition or not.
We return `false` in this case. We considered using `LBool` and returning `LBool.undef`, but we
have no applications for it.
-/
def isProp (e : Expr) : MetaM Bool := do
  match (← isPropQuick e) with
  | .true  => return true
  | .false => return false
  | .undef =>
    let type ← inferType e
    let type ← whnfD type
    match type with
    | Expr.sort u => return isAlwaysZero (← instantiateLevelMVars u)
    | _           => return false

/--
Returns `true` if instances of `type`, an application of the class `className` or a function type
with such a codomain, are exempt from the strict defeq check at `.instances` transparency: the
class is marked `@[tolerate_mistyped_instances]` (see `toleratesMistypedInstances`), or `type` is a
proposition, where proof irrelevance makes a stale instance argument harmless. `isProp` reduces
`type` if necessary, so a result sort written through a definition of `Prop` counts as well.
-/
def toleratesMistypedInstanceType (className : Name) (type : Expr) : MetaM Bool := do
  return toleratesMistypedInstances (← getEnv) className || (← isProp type)

/-- Return type for the auxiliary function `isArrowProposition'` -/
private inductive ArrowPropResult where
  | /--
    The expression is definitely *not* of the form `A_1 -> ... -> A_n -> B`
    where `B` is a proposition.
    -/
    false
  | /--
    The expression is definitely of the form `A_1 -> ... -> A_n -> B`
    where `B` is a proposition.
    -/
    true
  | /--
    Status of the expression is unknown,
    and `inferType` must be used.
    -/ undef
  | /--
    The resulting type is of the form `x a_1 ... a_numArgs` where `x` is the de-Bruijn variable with
    index `idx`. The index is used to check the type of the corresponding binder.
    -/
    bvar (idx : Nat) (numArgs : Nat)

/-- Converts a `LBool` into an `ArrowPropResult`. -/
private def toArrowPropResult : LBool → ArrowPropResult
  | .false => .false
  | .true => .true
  | .undef => .undef

/-- Converts an `ArrowPropResult` into a `LBool`. `.bvar _` values are treated as `.undef`. -/
private def ArrowPropResult.toLBool : ArrowPropResult → LBool
  | .false => .false
  | .true => .true
  | _ => .undef

/--
Auxiliary function for `isArrowProposition`.

Remark: we have added the `.bvar _` case to be able to return a definite value for
polymorphic functions. For example, suppose we are trying to check whether the
term `1 + 1` is a proof. The function `isArrowProposition type 6` is invoked where
`type` is of the form:
```
{α : Type u} → {β : Type v} → {γ : outParam (Type w)} → [self : HAdd α β γ] → α → β → γ
```
It is the type of `HAdd.hAdd`.
Note that the resulting type is a de Bruijn variable.
The de Bruijn variable may also be applied to arguments. For example, the type of a `match`
auxiliary function, `casesOn`, or `brecOn` is of the form
```
{motive : Nat → Sort u} → (t : Nat) → ... → motive t
```
In this case, the sort of the resulting type is the codomain of the binder type of `motive`.
-/
private def isArrowProposition' (σ : LevelSubst) : Expr → Nat → MetaM ArrowPropResult
  | .forallE _ t b _, n+1 => return processResult σ (← isArrowProposition' σ b n) t
  | .letE _ t _ b _,  n   => return processResult σ (← isArrowProposition' σ b n) t
  | .mdata _ e,       n   => isArrowProposition' σ e n
  | .bvar idx,        0   => return .bvar idx 0
  | type,             0   =>
    match type.getAppFn with
    | .bvar idx => return .bvar idx type.getAppNumArgs
    | _         => return toArrowPropResult (← isPropQuickCore σ type)
  | _,                _   => return .undef
where
  /-- Auxiliary function for processing the result for the binders `forallE` and `letE`. -/
  processResult (σ : LevelSubst) (r : ArrowPropResult) (binderType : Expr) : ArrowPropResult :=
    match r with
    | .bvar 0       numArgs => checkProp σ binderType numArgs
    | .bvar (idx+1) numArgs => .bvar idx numArgs
    | r                     => r

  /--
  Returns `.true` if `e` is of the form `A_1 → ... → A_numArgs → Prop`, `.false` if it is of the form
  `A_1 → ... → A_numArgs → Type _`, and `.undef` otherwise.
  -/
  checkProp (σ : LevelSubst) : (e : Expr) → (numArgs : Nat) → ArrowPropResult
    | .sort u,          0   =>
      let u := σ.apply u
      if u.isNeverZero then .false else if u.isZero then .true else .undef
    | .forallE _ _ b _, n+1 => checkProp σ b n
    | .mdata _ e,       n   => checkProp σ e n
    /- `outParam` is used in many polymorphic functions in Lean. -/
    | .app (.const ``outParam _) a, n => checkProp σ a n
    | _,                _   => .undef

/--
`isArrowProposition type n` is an "approximate" predicate which returns `LBool.true`
if `type` is of the form `A_1 → ... → A_n → B`, where `B` is a proposition.

Remark: `type` can be a dependent arrow.
-/
private def isArrowProposition (σ : LevelSubst) (e : Expr) (n : Nat) : MetaM LBool :=
  return (← isArrowProposition' σ e n).toLBool

mutual
/--
`isProofQuickApp f n` is an "approximate" predicate which returns `LBool.true` if `f` applied to
`n` arguments is a proof.
-/
private partial def isProofQuickApp : Expr → Nat → MetaM LBool
  | .const c lvls,   arity   => do
    let (constType, σ) ← inferConstTypeLazy c lvls; isArrowProposition σ constType arity
  | .fvar fvarId,    arity   => do let fvarType  ← inferFVarType fvarId;  isArrowProposition {} fvarType arity
  | .mvar mvarId,    arity   => do let mvarType  ← inferMVarType mvarId;  isArrowProposition {} mvarType arity
  | .app f _,        arity   => isProofQuickApp f (arity+1)
  | .mdata _ e,      arity   => isProofQuickApp e arity
  | .letE _ _ _ b _, arity   => isProofQuickApp b arity
  | .lam _ _ b _,    0       => isProofQuick b
  | .lam _ _ b _,    arity+1 => isProofQuickApp b arity
  | _,               _       => return LBool.undef

/--
`isProofQuick e` is an "approximate" predicate which returns `LBool.true` if `e` is a proof.
-/
partial def isProofQuick : Expr → MetaM LBool
  | .bvar ..          => return LBool.undef
  | .lit ..           => return LBool.false
  | .sort ..          => return LBool.false
  | .lam _ _ b _      => isProofQuick b
  | .letE _ _ _ b _   => isProofQuick b
  | .proj ..          => return LBool.undef
  | .forallE ..       => return LBool.false
  | .mdata _ e        => isProofQuick e
  | .const c lvls     => do
    let (constType, σ) ← inferConstTypeLazy c lvls; isArrowProposition σ constType 0
  | .fvar fvarId      => do let fvarType  ← inferFVarType fvarId;  isArrowProposition {} fvarType 0
  | .mvar mvarId      => do let mvarType  ← inferMVarType mvarId;  isArrowProposition {} mvarType 0
  | .app f ..         => isProofQuickApp f 1

end

/-- Check if `e` is a proof, i.e. the type of `e` is a proposition. -/
def isProof (e : Expr) : MetaM Bool := do
  match (← isProofQuick e) with
  | .true  => return true
  | .false => return false
  | .undef => Meta.isProp (← inferType e)

/--
`isArrowType type n` is an "approximate" predicate which returns `LBool.true` if `type` is of the
form `A_1 → ... → A_n → Sort _`.

Remark: `type` can be a dependent arrow. -/
private partial def isArrowType : Expr → Nat → MetaM LBool
  | .sort ..,         0   => return LBool.true
  | .forallE ..,      0   => return LBool.false
  | .forallE _ _ b _, n+1 => isArrowType b n
  | .letE _ _ _ b _,  n   => isArrowType b n
  | .mdata _ e,       n   => isArrowType e n
  | _,                _   => return LBool.undef

/--
`isTypeQuickApp f n` is an "approximate" predicate which returns `LBool.true` if `f` applied to
`n` arguments is a type.
-/
private partial def isTypeQuickApp : Expr → Nat → MetaM LBool
  -- `isArrowType` inspects no levels
  | .const c lvls,   arity   => do let (constType, _) ← inferConstTypeLazy c lvls; isArrowType constType arity
  | .fvar fvarId,    arity   => do let fvarType  ← inferFVarType fvarId;  isArrowType fvarType arity
  | .mvar mvarId,    arity   => do let mvarType  ← inferMVarType mvarId;  isArrowType mvarType arity
  | .app f _,        arity   => isTypeQuickApp f (arity+1)
  | .mdata _ e,      arity   => isTypeQuickApp e arity
  | .letE _ _ _ b _, arity   => isTypeQuickApp b arity
  | .lam ..,         0       => return LBool.false
  | .lam _ _ b _,    arity+1 => isTypeQuickApp b arity
  | _,               _       => return LBool.undef

/--
`isTypeQuick e` is an "approximate" predicate which returns `LBool.true` if `e` is a type.
-/
partial def isTypeQuick : Expr → MetaM LBool
  | .bvar ..          => return LBool.undef
  | .lit ..           => return LBool.false
  | .sort ..          => return LBool.true
  | .lam ..           => return LBool.false
  | .letE _ _ _ b _   => isTypeQuick b
  | .proj ..          => return LBool.undef
  | .forallE ..       => return LBool.true
  | .mdata _ e        => isTypeQuick e
  | .const c lvls     => do let (constType, _) ← inferConstTypeLazy c lvls; isArrowType constType 0
  | .fvar fvarId      => do let fvarType  ← inferFVarType fvarId;  isArrowType fvarType 0
  | .mvar mvarId      => do let mvarType  ← inferMVarType mvarId;  isArrowType mvarType 0
  | .app f ..         => isTypeQuickApp f 1

/--
Returns `true` iff the type of `e` is a `Sort _`.
-/
def isType (e : Expr) : MetaM Bool := do
  match (← isTypeQuick e) with
  | .true  => return true
  | .false => return false
  | .undef =>
    let type ← inferType e
    let type ← whnfD type
    match type with
    | .sort .. => return true
    | _        => return false

def typeFormerTypeLevelQuick : Expr → Option Level
  | .forallE _ _ b _ => typeFormerTypeLevelQuick b
  | .sort l => some l
  | _ => none

/--
Returns `u` iff `type` is `Sort u` or `As → Sort u`.
-/
partial def typeFormerTypeLevel (type : Expr) : MetaM (Option Level) := do
  match typeFormerTypeLevelQuick type with
  | .some l => return .some l
  | .none => savingCache <| go type #[]
where
  go (type : Expr) (xs : Array Expr) : MetaM (Option Level) := do
    match type with
    | .sort l => return some l
    | .forallE n d b c => withLocalDeclNoLocalInstanceUpdate n c (d.instantiateRev xs) fun x => go b (xs.push x)
    | _ =>
      let type ← whnfD (type.instantiateRev xs)
      match type with
      | .sort l => return some l
      | .forallE .. => go type #[]
      | _ => return none

/--
Returns `true` iff `type` is `Sort _` or `As → Sort _`.
-/
partial def isTypeFormerType (type : Expr) : MetaM Bool := do
  return (← typeFormerTypeLevel type).isSome

/--
Returns `true` iff `type` is `Prop` or `As → Prop`.
-/
partial def isPropFormerType (type : Expr) : MetaM Bool := do
  let some l ← typeFormerTypeLevel type | return false
  return l.isAlwaysZero

/--
Returns `true` iff `e : Sort _` or `e : (forall As, Sort _)`.
Remark: it subsumes `isType`
-/
def isTypeFormer (e : Expr) : MetaM Bool := do
  isTypeFormerType (← inferType e)


/--
Given `n` and a non-dependent function type `α₁ → α₂ → ... → αₙ → Sort u`, returns the
types `α₁, α₂, ..., αₙ`. Throws an error if there are not at least `n` argument types or if a
later argument type depends on a prior one (i.e., it's a dependent function type).

This can be used to infer the expected type of the alternatives when constructing a `MatcherApp`.
-/
def arrowDomainsN (n : Nat) (type : Expr) : MetaM (Array Expr) := do
  forallBoundedTelescope type n fun xs _ => do
    unless xs.size = n do
      throwError "type {type} does not have {n} parameters"
    let types ← xs.mapM (inferType ·)
    for t in types do
      if t.hasAnyFVar (fun fvar => xs.contains (.fvar fvar)) then
        throwError "unexpected dependent type {t} in {type}"
    return types

/--
Infers the types of the next `n` parameters that `e` expects. See `arrowDomainsN`.
-/
def inferArgumentTypesN (n : Nat) (e : Expr) : MetaM (Array Expr) := do
  arrowDomainsN n (← inferType e)

/--
Ensure `MetaM` configuration is strong enough for checking definitional equality of
implicit and instance-implict arguments as well as assigned mvar types. Bumps transparency to at
least `.implicit`, so both `[instance_reducible]` and `[implicit_reducible]` unfold.
-/
@[inline] def withImplicitConfig (x : MetaM α) : MetaM α := do
  let old ← getTransparency
  if old.lt .implicit then
    trace[Meta.isDefEq.transparency]
      "raising transparency {toString old} → implicit"
  withAtLeastTransparency .implicit do
    let cfg ← getConfig
    if cfg.beta && cfg.iota && cfg.zeta && cfg.zetaHave && cfg.zetaDelta && cfg.proj == .yesWithDelta then
      x
    else
      withConfig (fun cfg => { cfg with beta := true, iota := true, zeta := true, zetaHave := true, zetaDelta := true, proj := .yesWithDelta }) x

/--
Like `withImplicitConfig`, but sets transparency to exactly `.instances`: instance-typed
metavariable assignments must preserve the type at `.instances` even when the ambient
transparency is higher.
-/
@[inline] def withExactInstancesConfig (x : MetaM α) : MetaM α := do
  withTransparency .instances do
    let cfg ← getConfig
    if cfg.beta && cfg.iota && cfg.zeta && cfg.zetaHave && cfg.zetaDelta && cfg.proj == .yesWithDelta then
      x
    else
      withConfig (fun cfg => { cfg with beta := true, iota := true, zeta := true, zetaHave := true, zetaDelta := true, proj := .yesWithDelta }) x

/--
Returns `true` if both `backward.isDefEq.respectTransparency` and `backward.isDefEq.respectTransparency.types` is true.

The option `backward.isDefEq.respectTransparency.types` is newer than ``backward.isDefEq.respectTransparency`,
and is used to enable the transparency bump when checking metavariable assignments.

If `backward.isDefEq.respectTransparency` is `false`, then we automatically disable
`backward.isDefEq.respectTransparency.types` too.
-/
abbrev respectTransparencyAtTypes : CoreM Bool := do
  let flags ← getOptionFlags
  return flags.respectTransparencyTypes && flags.respectTransparency

/--
Compares the type `vType` of an instance value with its expected type `expectedType`. This is
the one comparison of instance types that all strict instance checks use: the assignment of
instance metavariables (`checkTypesAndAssign`, also during instance search) and the
instance-argument check of `simp` and `dsimp` (`backward.dsimp.preventMistypedInstances`).

Only the class applications must agree at `.instances` transparency. For an instance family, i.e.
when `expectedType` is a function type with a class codomain, the full types must agree at the
ordinary transparency for types (`.implicit`, or `.default` under
`backward.isDefEq.respectTransparency.types false`), and the codomains must agree at `.instances`
under the binders of `expectedType`: the codomain of `vType` is instantiated with those binders. So a binder type such as `Fin n` against `Fin 0` is not held
to `.instances` transparency. This also keeps eta reduction from changing the outcome:
`tryResolve` eta-reduces answers, so `fun i : α => inst i` becomes `inst`, whose inferred type can
have another binder type.

`defEq` is the definitional equality test to use: `Meta.isExprDefEqAux` inside `isDefEq`,
`isDefEq` elsewhere (see `isInstanceTypeDefEq`).
-/
@[specialize] def isInstanceTypeDefEqWith (defEq : Expr → Expr → MetaM Bool)
    (expectedType vType : Expr) : MetaM Bool := do
  if (← withExactInstancesConfig <| defEq expectedType vType) then
    return true
  unless expectedType.isForall do return false
  let okAtHigherTransparency ←
    if (← respectTransparencyAtTypes) then
      withImplicitConfig <| defEq expectedType vType
    else
      withInferTypeConfig <| defEq expectedType vType
  unless okAtHigherTransparency do return false
  forallTelescope expectedType fun xs body => do
    -- At least `.default`, as `inferType` would use, because the ambient transparency can be lower.
    let vBody ← withInferTypeConfig <| instantiateForall vType xs
    withExactInstancesConfig <| defEq body vBody

/-- `isInstanceTypeDefEqWith` for callers outside of `isDefEq`. -/
def isInstanceTypeDefEq (expectedType vType : Expr) : MetaM Bool :=
  isInstanceTypeDefEqWith (fun a b => isDefEq a b) expectedType vType

end Lean.Meta
