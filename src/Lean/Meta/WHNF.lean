/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Structure
public import Lean.Util.Recognizers
public import Lean.Util.SafeExponentiation
public import Lean.Meta.GetUnfoldableConst
public import Lean.Meta.CtorRecognizer
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.Match.MatchPatternAttr
public import Lean.Meta.Transform
import Init.Data.String.Csimp
import Init.Data.Nat.Popcount
import Init.Data.Range.Polymorphic.Iterators

public section

namespace Lean.Expr

/--
Expands a literal to a constructor application. String and byte array literals are expanded by
structure eta, to `String.ofByteArray s.1 s.2` and `ByteArray.mk b.1`.
-/
def toCtorIfLit : Expr → MetaM Expr
  | .lit (.natVal v) =>
    if v == 0 then return mkConst ``Nat.zero
    else return mkApp (mkConst ``Nat.succ) (mkRawNatLit (v-1))
  | e@(.lit (.strVal _)) => do
    unless (← Lean.Meta.getConfig).stringLitToCtor do
      throw <| .internal Lean.Meta.stringLitToCtorExceptionId
    return mkApp2 (mkConst ``String.ofByteArray) (.proj ``String 0 e) (.proj ``String 1 e)
  | e@(.lit (.byteArrayVal _)) => do
    unless (← Lean.Meta.getConfig).stringLitToCtor do
      throw <| .internal Lean.Meta.stringLitToCtorExceptionId
    return mkApp (mkConst ``ByteArray.mk) (.proj ``ByteArray 0 e)
  | e => return e

/--
`Array.mk [UInt8.ofNat b₁, …]`: the field of the byte array literal of `v`, as in the kernel.
-/
def byteArrayLitData (v : ByteArray) : Expr :=
  let u8 := mkConst ``UInt8
  let l := v.toList.foldr (init := mkApp (mkConst ``List.nil [0]) u8) fun b l =>
    mkApp3 (mkConst ``List.cons [0]) u8 (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit b.toNat)) l
  mkApp2 (mkConst ``Array.mk [0]) u8 l

end Lean.Expr

namespace Lean.Meta

-- ===========================
/-! # Smart unfolding support -/
-- ===========================

/--
Position of the recursive argument of each definition compiled by structural recursion, as
registered by `Lean.Elab.Structural.registerEqnsInfo`.
-/
builtin_initialize structuralRecArgPosExt : MapDeclarationExtension Nat ←
  mkMapDeclarationExtension (logWrites := true) (exportEntriesFn := fun env s =>
    let all := s.toArray
    -- Do not export for non-exposed defs at exported/server levels
    let exported := s.filter (fun n _ => env.hasExposedBody n) |>.toArray
    { exported, server := exported, «private» := all })

def getStructuralRecArgPos? (declName : Name) : CoreM (Option Nat) :=
  return structuralRecArgPosExt.find? (← getEnv) declName

def smartUnfoldingSuffix := "_sunfold"

@[inline] def mkSmartUnfoldingNameFor (declName : Name) : Name :=
  Name.mkStr declName smartUnfoldingSuffix

def hasSmartUnfoldingDecl (env : Environment) (declName : Name) : Bool :=
  env.contains (mkSmartUnfoldingNameFor declName)

register_builtin_option smartUnfolding : Bool := {
  defValue := true
  descr := "when computing weak head normal form, use auxiliary definition created for functions defined by structural recursion"
}

/--
Mark a matcher that smart unfolding must reduce. The `inputs` mask is an optimization.
In principle, the reducer could visit every discriminant and extra argument before reducing the matcher.
Bit `i` is set when argument `i` of the matcher application is a discriminant or extra argument
containing a marked match, so the reducer can skip visiting the other inputs.
-/
def markSmartUnfoldingMatch (e : Expr) (inputs : Nat := 0) : Expr :=
  if inputs == 0 then mkAnnotation `sunfoldMatch e
  else mkMData (({} : MData).setNat `sunfoldMatchInputs inputs) e

private def smartUnfoldingMatchInputs? (d : MData) : Option Nat :=
  match d.entries with
  | [(`sunfoldMatch, .ofBool true)] => some 0
  | [(`sunfoldMatchInputs, .ofNat inputs)] => some inputs
  | _ => none

def smartUnfoldingMatch? (e : Expr) : Option Expr := do
  let .mdata d b := e | none
  let _ ← smartUnfoldingMatchInputs? d
  return b

/-- Add auxiliary annotation to indicate expression `e` (a `match` alternative rhs) was successfully reduced by smart unfolding. -/
def markSmartUnfoldingMatchAlt (e : Expr) : Expr :=
  mkAnnotation `sunfoldMatchAlt e

def smartUnfoldingMatchAlt? (e : Expr) : Option Expr :=
  annotation? `sunfoldMatchAlt e

-- ===========================
/-! # Helper methods -/
-- ===========================

def isAuxDef (constName : Name) : MetaM Bool := do
  let env ← getEnv
  return isAuxRecursor env constName

/--
Retrieves `ConstInfo` for `declName`.
Remark: if `ignoreTransparency = false`, then `getUnfoldableConst?` is used.
For example, if `ignoreTransparency = false` and `transparencyMode = .reducible` and `declName` is not reducible,
then the result is `none`.
-/
private def getConstInfo? (declName : Name) (ignoreTransparency : Bool) : MetaM (Option ConstantInfo) := do
  if ignoreTransparency then
    return (← getEnv).find? declName
  else
    getUnfoldableConst? declName

/--
Similar to `getConstInfo?` but using `getUnfoldableConstNoEx?`.
-/
private def getConstInfoNoEx? (declName : Name) (ignoreTransparency : Bool) : MetaM (Option ConstantInfo) := do
  if ignoreTransparency then
    return (← getEnv).find? declName
  else
    getUnfoldableConstNoEx? declName

/--
If `e` is of the form `Expr.const declName us`, executes `k info us` if
- `declName` is in the `Environment` and (is unfoldable or `ignoreTransparency = true`)
- `info` is the `ConstantInfo` associated with `declName`.

Otherwise executes `failK`.
-/
@[inline] private def matchConstAux {α} (e : Expr) (failK : Unit → MetaM α) (k : ConstantInfo → List Level → MetaM α) (ignoreTransparency := false) : MetaM α := do
  let .const declName lvls := e
    | failK ()
  let some cinfo ← getConstInfo? declName ignoreTransparency
    | failK ()
  k cinfo lvls

-- ===========================
/-! # Helper functions for reducing recursors -/
-- ===========================

private def getFirstCtor (d : Name) : MetaM (Option Name) := do
  let some (ConstantInfo.inductInfo { ctors := ctor::_, ..}) := (← getEnv).find? d |
    return none
  return some ctor

def mkNullaryCtor (type : Expr) (nparams : Nat) : MetaM (Option Expr) := do
  let .const d lvls := type.getAppFn
    | return none
  let (some ctor) ← getFirstCtor d | pure none
  return mkAppN (mkConst ctor lvls) (type.getAppArgs.shrink nparams)

private def getRecRuleFor (recVal : RecursorVal) (major : Expr) : Option RecursorRule :=
  match major.getAppFn with
  | .const fn _ => recVal.rules.find? fun r => r.ctor == fn
  | _           => none

@[inline]
private def toCtorWhenK (indVal : InductiveVal) (numParams : Nat) (major : Expr) : MetaM Expr := do
  let majorType ← inferType major
  let majorType ← instantiateMVars (← whnf majorType)
  let majorTypeI := majorType.getAppFn
  unless majorTypeI.isConstOf indVal.name do
    return major
  if majorType.hasExprMVar && majorType.getAppArgs[numParams...*].any Expr.hasExprMVar then
    return major
  let (some newCtorApp) ← mkNullaryCtor majorType numParams | pure major
  let newType ← inferType newCtorApp
  /- TODO: check whether changing reducibility to default hurts performance here.
     We do that to make sure auxiliary `Eq.rec` introduced by the `match`-compiler
     are reduced even when `TransparencyMode.reducible` (like in `simp`).

     We use `withNewMCtxDepth` to make sure metavariables at `majorType` are not assigned.
     For example, given `major : Eq ?x y`, we don't want to apply K by assigning `?x := y`.
  -/
  if (← withAtLeastTransparency TransparencyMode.default <| withNewMCtxDepth <| isDefEq majorType newType) then
    return newCtorApp
  else
    return major

/--
  Create the `i`th projection `major`. It tries to use the auto-generated projection functions if available. Otherwise falls back
  to `Expr.proj`.
-/
def mkProjFn (ctorVal : ConstructorVal) (us : List Level) (params : Array Expr) (i : Nat) (major : Expr) : CoreM Expr := do
  match getStructureInfo? (← getEnv) ctorVal.induct with
  | none => return mkProj ctorVal.induct i major
  | some info => match info.getProjFn? i with
    | none => return mkProj ctorVal.induct i major
    | some projFn => return mkApp (mkAppN (mkConst projFn us) params) major

/--
  If `major` is not a constructor application, and its type is a non-recursive structure `C ...`, then return `C.mk major.1 ... major.n`

  \pre `inductName` is `C`.

  If `Meta.Config.etaStruct` is `false` or the condition above does not hold, this method just returns `major`. -/
@[inline]
private def toCtorWhenStructure (indVal : InductiveVal) (major : Expr) : MetaM Expr := do
  if !indVal.hasEta then
    return major
  unless (← useEtaStruct indVal.name) do
    return major
  if let some _ ← isConstructorApp? major then
    return major
  else
    let majorType ← inferType major
    let majorType ← instantiateMVars (← whnf majorType)
    let majorTypeI := majorType.getAppFn
    if !majorTypeI.isConstOf indVal.name then
      return major
    match majorType.getAppFn with
    | Expr.const d us =>
      let some ctorName ← getFirstCtor d | pure major
      let ctorInfo ← getConstInfoCtor ctorName
      let params := majorType.getAppArgs.shrink ctorInfo.numParams
      let mut result := mkAppN (mkConst ctorName us) params
      for i in *...ctorInfo.numFields do
        result := mkApp result (← mkProjFn ctorInfo us params i major)
      return result
    | _ => return major


/--
Helper method for `reduceRec`.
We use it to ensure we don't expose `Nat.add` when reducing `Nat.rec`.
We we use the following trick, if `e` can be expressed as an offset `(a, k)` with `k > 0`,
we create a new expression `Nat.succ e'` where `e'` is `a` for `k = 1`, or `a + (k-1)` for `k > 1`.
See issue #3022
-/
private def cleanupNatOffsetMajor (e : Expr) : MetaM Expr := do
  let some (e, k) ← isOffset? e | return e
  if k = 0 then
    return e
  else if k = 1 then
    return mkNatSucc e
  else
    return mkNatSucc (mkNatAdd e (toExpr (k - 1)))

/-- Checks whether a recursor major is a proof. If `isProofQuick` fails, rather than run `isProp (← inferType major)`, we infer the sort of the major using the recursor's info. -/
private def isMajorProof (recVal : RecursorVal) (indVal : InductiveVal) (recLvls : List Level) (major : Expr) : MetaM Bool := do
  match ← isProofQuick major with
    | .true => pure true
    | .false => pure false
    | .undef =>
      if indVal.isImpredicative then return true
      let nonNestedInduct ← getConstVal recVal.all.head!
      if nonNestedInduct.levelParams.length = recLvls.length then
        return true
      let lvls := recLvls.tail!
      isPropFormerType (← instantiateTypeLevelParams nonNestedInduct lvls)

/-- Auxiliary function for reducing recursor applications. -/
def reduceRec (recVal : RecursorVal) (recLvls : List Level) (recArgs : Array Expr) (failK : Unit → MetaM α) (successK : Expr → MetaM α) : MetaM α := do
  if recVal.rules.isEmpty then failK () else
  let indVal ← getConstInfoInduct recVal.getMajorInduct
  if !indVal.hasLargeElim then failK () else
  let majorIdx := recVal.getMajorIdx
  if h : majorIdx < recArgs.size then do
    let major := recArgs[majorIdx]
    let mut major ←
      if !(← isMajorProof recVal indVal recLvls major) then
        whnf major
      else
        pure major
    if recVal.k then
      major ← toCtorWhenK indVal recVal.numParams major
    major ← major.toCtorIfLit
    major ← cleanupNatOffsetMajor major
    major ← toCtorWhenStructure indVal major
    match getRecRuleFor recVal major with
    | some rule =>
      let majorArgs := major.getAppArgs
      if recLvls.length != recVal.levelParams.length || rule.nfields > majorArgs.size then
        failK ()
      else
        -- Instantiate the rule's leading lambdas (parameters, motives, minor premises, fields)
        -- directly instead of building and then beta-reducing an application.
        let rhsArgs := recArgs.extract 0 (recVal.numParams+recVal.numMotives+recVal.numMinors)
        /- The number of parameters in the constructor is not necessarily
           equal to the number of parameters in the recursor when we have
           nested inductive types. -/
        let rhsArgs := rhsArgs ++ majorArgs.extract (majorArgs.size - rule.nfields) majorArgs.size
        let mut rhs := rule.rhs
        for _ in [:rhsArgs.size] do
          rhs := rhs.bindingBody!
        rhs := rhs.instantiateLevelParams recVal.levelParams recLvls
        rhs := rhs.instantiateRev rhsArgs
        -- Apply the remaining arguments after the major premise.
        rhs := mkAppRange rhs (majorIdx + 1) recArgs.size recArgs
        successK rhs
    | none => failK ()
  else
    failK ()

-- ===========================
/-! # Helper functions for reducing Quot.lift and Quot.ind -/
-- ===========================

/-- Auxiliary function for reducing `Quot.lift` and `Quot.ind` applications. -/
private def reduceQuotRec (recVal  : QuotVal) (recArgs : Array Expr) (failK : Unit → MetaM α) (successK : Expr → MetaM α) : MetaM α :=
  let process (majorPos argPos : Nat) : MetaM α :=
    if h : majorPos < recArgs.size then do
      let major := recArgs[majorPos]
      let major ← whnf major
      match major with
      | Expr.app (Expr.app (Expr.app (Expr.const majorFn _) _) _) majorArg => do
        let some (ConstantInfo.quotInfo { kind := QuotKind.ctor, .. }) := (← getEnv).find? majorFn | failK ()
        let f := recArgs[argPos]!
        let r := mkApp f majorArg
        let recArity := majorPos + 1
        successK <| mkAppRange r recArity recArgs.size recArgs
      | _ => failK ()
    else
      failK ()
  match recVal.kind with
  | QuotKind.lift => process 5 3
  | QuotKind.ind  => process 4 3
  | _             => failK ()

-- ===========================
/-! # Helper function for extracting "stuck term" -/
-- ===========================

mutual
  private partial def isRecStuck? (recVal : RecursorVal) (recArgs : Array Expr) : MetaM (Option MVarId) :=
    if recVal.k then
      -- TODO: improve this case
      return none
    else do
      let majorIdx := recVal.getMajorIdx
      if h : majorIdx < recArgs.size then do
        let major := recArgs[majorIdx]
        let major ← whnf major
        getStuckMVar? major
      else
        return none

  private partial def isQuotRecStuck? (recVal : QuotVal) (recArgs : Array Expr) : MetaM (Option MVarId) :=
    let process? (majorPos : Nat) : MetaM (Option MVarId) :=
      if h : majorPos < recArgs.size then do
        let major := recArgs[majorPos]
        let major ← whnf major
        getStuckMVar? major
      else
        return none
    match recVal.kind with
    | QuotKind.lift => process? 5
    | QuotKind.ind  => process? 4
    | _             => return none

  /-- Return `some (Expr.mvar mvarId)` if metavariable `mvarId` is blocking reduction. -/
  partial def getStuckMVar? (e : Expr) : MetaM (Option MVarId) := do
    match e with
    | .mdata _ e  => getStuckMVar? e
    | .proj _ _ e => getStuckMVar? (← whnf e)
    | .mvar .. =>
      let e ← instantiateMVars e
      match e with
      | .mvar mvarId => return some mvarId
      | _ => getStuckMVar? e
    | .app f .. =>
      let f := f.getAppFn
      match f with
      | .mvar .. =>
        let e ← instantiateMVars e
        match e.getAppFn with
        | .mvar mvarId => return some mvarId
        | _ => getStuckMVar? e
      | .const fName _ =>
        match (← getEnv).find? fName with
        | some <| .recInfo recVal  => isRecStuck? recVal e.getAppArgs
        | some <| .quotInfo recVal => isQuotRecStuck? recVal e.getAppArgs
        | _  =>
          unless e.hasExprMVar do return none
          let args := e.getAppArgs
          -- Projection function support
          if let some projInfo ← getProjectionFnInfo? fName then
            -- This branch is relevant if `e` is a type class projection that is stuck because the instance has not been synthesized yet.
            unless projInfo.fromClass do return none
            -- First check whether `e`s instance is stuck.
            if let some major := args[projInfo.numParams]? then
              if let some mvarId ← getStuckMVar? (← whnf major) then
                return mvarId
            /-
            Then, recurse on the explicit arguments
            We want to detect the stuck instance in terms such as
            `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) n (OfNat.ofNat Nat 2 ?m)`
            See issue https://github.com/leanprover/lean4/issues/1408 for an example where this is needed.
            -/
            let info ← getFunInfo f
            for pinfo in info.paramInfo, arg in args do
              if pinfo.isExplicit then
                if let some mvarId ← getStuckMVar? arg then
                  return some mvarId
            return none
          -- Auxiliary parent projections created for diamond inheritance (not registered as projections).
          else if let some auxInfo ← getAuxParentProjectionInfo? fName then
            unless auxInfo.fromClass do return none
            if let some major := args[auxInfo.numParams]? then
              if let some mvarId ← getStuckMVar? (← whnf major) then
                return mvarId
            return none
          else
            return none
      | .proj _ _ e => getStuckMVar? (← whnf e)
      | _ => return none
    | _ => return none
end

-- ===========================
/-! # Weak Head Normal Form auxiliary combinators -/
-- ===========================

/-- Auxiliary combinator for handling easy WHNF cases. It takes a function for handling the "hard" cases as an argument -/
@[specialize] partial def whnfEasyCases (e : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  match e with
  | .forallE ..    => return e
  | .lam ..        => return e
  | .sort ..       => return e
  | .lit ..        => return e
  | .bvar ..       => panic! "loose bvar in expression"
  | .letE ..       => k e
  | .const ..      => k e
  | .app ..        => k e
  | .proj ..       => k e
  | .mdata _ e     => whnfEasyCases e k
  | .fvar fvarId   =>
    let decl ← fvarId.getDecl
    match decl with
    | .ldecl (value := v) (nondep := false) .. =>
      -- Let-declarations marked as implementation detail should always be unfolded
      -- We initially added this feature for `simp`, and added it here for consistency.
      let cfg ← getConfig
      if !decl.isImplementationDetail && !cfg.zetaDelta then
        if !(← read).zetaDeltaSet.contains fvarId then
          return e
      if (← read).trackZetaDelta then
        addZetaDeltaFVarId fvarId
      whnfEasyCases v k
    | _ => return e
  | .mvar mvarId   =>
    match (← getExprMVarAssignment? mvarId) with
    | some v => whnfEasyCases v k
    | none   => return e

/--
Skips the leading lambdas of `e` that `e.betaRev revArgs (preserveMData := preserveMData)`
consumes, where `sz` is `revArgs.size`.
Returns the remaining body and the number of lambdas skipped.
-/
private def skipBetaRevLambdas (e : Expr) (sz : Nat) (preserveMData : Bool) (i : Nat := 0) : Expr × Nat :=
  match e with
  | .lam _ _ b _ => if i + 1 < sz then skipBetaRevLambdas b sz preserveMData (i+1) else (b, i+1)
  | .mdata _ b => if preserveMData then (e, i) else skipBetaRevLambdas b sz preserveMData i
  | _ => (e, i)

/--
Returns the value of `fInfo` at universe levels `us`, beta-reduced with `revArgs`.

`betaRev` discards the binder domains of the lambdas it consumes. Thus, we skip these lambdas in
the uninstantiated value, and only the remaining body needs the universe levels.
- If the body does not contain universe level parameters, there is nothing to instantiate.
  This is the case for projection functions.
- If `instantiateValueLevelParams` has the value cached at `us`, we use it.
- If it has the value cached at other universe levels, the levels of `fInfo` vary, which is common
  when they contain universe metavariables. We instantiate only the body and keep the cached value.
- Otherwise, we use `instantiateValueLevelParams`, which caches the instantiated value.
-/
private def unfoldCore (fInfo : ConstantInfo) (us : List Level) (revArgs : Array Expr) (preserveMData := false) : MetaM Expr := do
  let sz := revArgs.size
  if us.isEmpty || sz == 0 then
    return (← instantiateValueLevelParams fInfo us).betaRev revArgs (preserveMData := preserveMData)
  let (body, i) := skipBetaRevLambdas fInfo.value! sz preserveMData
  let mut body := body
  if body.hasLevelParam then
    match (← getThe Core.State).cache.instLevelValue.find? fInfo.name with
    | some (us', val) =>
      if us == us' then
        return val.betaRev revArgs (preserveMData := preserveMData)
      body := body.instantiateLevelParams fInfo.levelParams us
    | none =>
      return (← instantiateValueLevelParams fInfo us).betaRev revArgs (preserveMData := preserveMData)
  -- The remaining steps are the ones `betaRev` performs after skipping the lambdas.
  if i == sz then
    return body.instantiate revArgs
  else
    let n := sz - i
    return Expr.mkAppRevRange (body.instantiateRange n sz revArgs) 0 n revArgs

@[specialize] private def deltaDefinition (c : ConstantInfo) (lvls : List Level)
    (failK : Unit → MetaM α) (successK : Expr → MetaM α) : MetaM α := do
  if c.levelParams.length != lvls.length then
    failK ()
  else
    successK (← instantiateValueLevelParams c lvls)

@[specialize] private def deltaBetaDefinition (c : ConstantInfo) (lvls : List Level) (revArgs : Array Expr)
    (failK : Unit → MetaM α) (successK : Expr → MetaM α) (preserveMData := false) : MetaM α := do
  if c.levelParams.length != lvls.length then
    failK ()
  else
    successK (← unfoldCore c lvls revArgs preserveMData)

inductive ReduceMatcherResult where
  | reduced (val : Expr)
  | stuck   (val : Expr)
  | notMatcher
  | partialApp

/-!
The "match" compiler uses dependent if-then-else `dite` and other auxiliary declarations to compile match-expressions such as
```
match v with
| 'a' => 1
| 'b' => 2
| _   => 3
```
because it is more efficient than using `casesOn` recursors.
The method `reduceMatcher?` fails if these auxiliary definitions cannot be unfolded in the current
transparency setting. This is problematic because tactics such as `simp` use `TransparencyMode.reducible`, and
most users assume that expressions such as
```
match 0 with
| 0 => 1
| 100 => 2
| _ => 3
```
should reduce in any transparency mode.

Thus, if the transparency mode is `.reducible` or `.instances`, we first
eagerly unfold `dite` constants used in the auxiliary match-declaration, and then
use a custom `canUnfoldAtMatcher` predicate for `whnfMatcher`.

Remark: we used to include `dite` (and `ite`) as auxiliary declarations to unfold at
`canUnfoldAtMatcher`, but this is problematic because the `dite`/`ite` may occur in the
discriminant. See issue #5388.

This solution is not very modular because modifications at the `match` compiler require changes here.
We claim this is defensible because it is reducing the auxiliary declaration defined by the `match` compiler.

Remark: if the eager unfolding is problematic, we may cache the result.
We may also consider not using `dite` in the `match`-compiler and use `Decidable.casesOn`, but it will require changes
in how we generate equation lemmas.

Alternative solution: tactics that use `TransparencyMode.reducible` should rely on the equations we generated for match-expressions.
This solution is also not perfect because the match-expression above will not reduce during type checking when we are not using
`TransparencyMode.default` or `TransparencyMode.all`.
-/

/--
Eagerly unfold `dite` constants in `e`. This is an auxiliary function used to reduce match expressions.
See comment above.
-/
private def unfoldNestedDIte (e : Expr) : CoreM Expr := do
  if e.find? (fun e => e.isAppOf ``dite) matches some _ then
    Core.transform e fun e => do
      if let .const ``dite us := e then
        let constInfo ← getConstInfo ``dite
        let e ← instantiateValueLevelParams constInfo us
        return .done e
      else
        return .continue
  else
    return e

private def whnfMatcher (e : Expr) : MetaM Expr := do
  /- When reducing `match` expressions at `.reducible`, `.instances` or `.implicit` transparency,
     we use a custom `canUnfoldAtMatcher` predicate that additionally allows unfolding
     class projections (e.g., `OfNat.ofNat`, `NatCast.natCast`) and a few other specific
     definitions. This ensures match discriminants like `OfNat.ofNat α n inst` can be
     reduced to expose constructors, without bumping the overall transparency level.  -/
  if (← getTransparency) matches .reducible | .instances | .implicit then
    -- Also unfold some default-reducible constants; see `canUnfoldAtMatcher`
    withCanUnfoldAtMatcherPred do
      whnf e
  else
    -- Do NOT use `canUnfoldAtMatcher` here as it does not affect all/default reducibility and inhibits caching (#2564).
    -- In the future, we want to work on better reduction strategies that do not require caching.
    whnf e

/--
Try to reduce `e` given that `e.getAppFn` is `.const declName declLevels` and `info` is
the matcher information for `declName`. This lets `whnfCore` reuse the head it already found.

Reduce the matcher body with fresh variables for the alternatives. If one of these
variables heads the result, apply the corresponding alternative to the arguments of
the result and any extra arguments of `e`.
-/
private def reduceMatcherCore (e : Expr) (declName : Name) (declLevels : List Level)
    (info : MatcherInfo) : MetaM ReduceMatcherResult := do
  let args := e.getAppArgs
  let prefixSz := info.numParams + 1 + info.numDiscrs
  if args.size < prefixSz + info.numAlts then
    return ReduceMatcherResult.partialApp
  let constInfo ← getConstInfo declName
  let mut f ← instantiateValueLevelParams constInfo declLevels
  if (← getTransparency) matches .reducible | .instances | .implicit then
    f ← unfoldNestedDIte f
  let auxApp := mkAppN f args[*...prefixSz]
  let auxAppType ← inferType auxApp
  forallBoundedTelescope auxAppType info.numAlts fun hs _ => do
    let auxApp ← whnfMatcher (mkAppN auxApp hs)
    let auxAppFn := auxApp.getAppFn
    let mut i := prefixSz
    for h in hs do
      if auxAppFn == h then
        let result := mkAppN args[i]! auxApp.getAppArgs
        if args.size == info.arity then return .reduced result.headBeta
        let result := mkAppRange result info.arity args.size args
        -- In `(fun x => ([sunfoldMatch] m)) a b`, substitute `a` for `x` and leave `b` applied to
        -- the marked body. Passing both arguments to `beta` would erase the marker on `m`.
        let f := result.getAppFn
        let args := result.getAppArgs
        let numConsumed := min f.getNumHeadLambdas args.size
        let body := f.beta args[*...numConsumed]
        return .reduced (mkAppRange body numConsumed args.size args)
      i := i + 1
    return ReduceMatcherResult.stuck auxApp

/--
Try to reduce a matcher application at the head of `e`, ignoring outer metadata.

* `.notMatcher` means the head is not a matcher.
* `.partialApp` means the matcher has too few arguments.
* `.reduced e'` gives the result of applying the selected alternative.
* `.stuck e'` means reduction could not select an alternative. The intermediate
  expression `e'` can be inspected for blocking metavariables and may contain
  temporary free variables representing the alternatives.
-/
def reduceMatcher? (e : Expr) : MetaM ReduceMatcherResult := do
  let e := e.consumeMData
  let .const declName declLevels := e.getAppFn
    | return .notMatcher
  let some info ← getMatcherInfo? declName
    | return .notMatcher
  reduceMatcherCore e declName declLevels info

def projectCore? (e : Expr) (i : Nat) : MetaM (Option Expr) := do
  -- As in the kernel, only the first field of a string or byte array literal reduces.
  match e with
  | .lit (.strVal s) =>
    unless (← getConfig).stringLitToCtor do
      throw <| .internal stringLitToCtorExceptionId
    return if i == 0 then some (.lit (.byteArrayVal s.toUTF8)) else none
  | .lit (.byteArrayVal b) =>
    unless (← getConfig).stringLitToCtor do
      throw <| .internal stringLitToCtorExceptionId
    return if i == 0 then some (Expr.byteArrayLitData b) else none
  | _ =>
  matchConstCtor e.getAppFn (fun _ => pure none) fun ctorVal _ =>
    let numArgs := e.getAppNumArgs
    let idx := ctorVal.numParams + i
    if idx < numArgs then
      return some (e.getArg! idx)
    else
      return none

def project? (e : Expr) (i : Nat) : MetaM (Option Expr) := do
  projectCore? (← whnf e) i

/-- Reduce kernel projection `Expr.proj ..` expression. -/
def reduceProj? (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .proj _ i c => project? c i
  | _           => return none

/--
  Auxiliary method for reducing terms of the form `?m t_1 ... t_n` where `?m` is delayed assigned.
  Recall that we can only expand a delayed assignment when all holes/metavariables in the assigned value have been "filled".
-/
private def whnfDelayedAssigned? (f' : Expr) (e : Expr) : MetaM (Option Expr) := do
  if f'.isMVar then
    match (← getDelayedMVarAssignment? f'.mvarId!) with
    | none => return none
    | some { fvars, mvarIdPending } =>
      let args := e.getAppArgs
      if fvars.size > args.size then
        -- Insufficient number of argument to expand delayed assignment
        return none
      else
        let newVal ← instantiateMVars (mkMVar mvarIdPending)
        if newVal.hasExprMVar then
           -- Delayed assignment still contains metavariables
           return none
        else
           let newVal := newVal.abstract fvars
           let result := newVal.instantiateRevRange 0 fvars.size args
           return mkAppRange result fvars.size args.size args
  else
    return none

/--
Zeta reduces `let`s/`have`s.
If `zetaHave` is false, then `have`s are not zeta reduced.

Auxiliary function for `whnfCore` and `Simp.reduceStep`, to implement the `zeta` option.
This function does not implement `zetaUnused` logic,
which is instead the responsibility of `consumeUnusedLet`.
The `expandLet` function works with expressions with loose bound variables,
and thus determining whether a let variable is used isn't an O(1) operation.

Note: since `expandLet` and `consumeUnusedLet` are separated like this, a consequence is that
in the `+zeta -zetaHave +zetaUnused` configuration, then `whnfCore` has quadratic complexity
when reducing a sequence of alternating `let`s and `have`s where the `let`s are used but the `have`s are unused.
-/
partial def expandLet (e : Expr) (vs : Array Expr) (zetaHave : Bool := true) : Expr :=
  if let .letE _ _ v b nondep  := e then
    if !nondep || zetaHave then
      expandLet b (vs.push <| v.instantiateRev vs) zetaHave
    else
      e.instantiateRev vs
  else
    e.instantiateRev vs

/--
Consumes unused `let`s/`have`s.
If `consumeNondep` is false, then `have`s are not consumed.

Auxiliary function for `whnfCore`, `isDefEqQuick`, and `Simp.reduceStep`,
to implement the `zetaUnused` option.
In the case of `isDefEqQuick`, it is also used when `zeta` is set.
-/
partial def consumeUnusedLet (e : Expr) (consumeNondep : Bool := false) : Expr :=
  match e with
  | .letE _ _ _ b nondep => if b.hasLooseBVars || (nondep && !consumeNondep) then e else consumeUnusedLet b consumeNondep
  | _ => e

private def cacheNoIota (env : Environment) (declName : Name) (e : Expr) : MetaM Expr := do
  /-
  Within one `MetaM` run, `SavedState.restore` can discard a local definition `D.rec`
  while keeping this cache. A subsequent `addDecl` for an inductive `D` would reuse
  the name for its recursor, and a stale cache hit would block ι-reduction.
  -/
  if env.isImportedConst declName then
    modifyCache fun c => { c with noIota := c.noIota.insert env declName }
  return e

/--
Apply beta-reduction, zeta-reduction (i.e., unfold let local-decls), iota-reduction,
expand let-expressions, expand assigned meta-variables, unfold aux declarations.
-/
partial def whnfCore (e : Expr) : MetaM Expr :=
  go e
where
  go (e : Expr) : MetaM Expr := do
    whnfEasyCases e fun e => do
      trace[Meta.whnf] e
      match e with
      | .const ..  => pure e
      | .letE _ _ v b nondep =>
        let cfg ← getConfig
        if cfg.zeta && (!nondep || cfg.zetaHave) then
          go <| expandLet b #[v] (zetaHave := cfg.zetaHave)
        else if cfg.zetaUnused && !b.hasLooseBVars then
          go <| consumeUnusedLet b
        else
          return e
      | .app f ..       =>
        let cfg ← getConfig
        let f := f.getAppFn
        if let .const cname lvls := f then
          trace[Meta.whnf] f
          unless cfg.iota do return e
          return ← iota e cname lvls
        let f' ← go f
        /-
        If `f'` is a lambda, then we perform beta-reduction here IF
        1- `cfg.beta` is enabled, OR
        2- `f` was not a lambda expression. That is, `f` was reduced, and the beta-reduction step is part
           of this step. This is similar to allowing beta-reduction while unfolding expressions even if `cfg.beta := false`.

        We added case 2 because a failure at `norm_cast`. See test `6123_mod_cast.lean`.
        Another possible fix to this test is to set `beta := true` at the `Simp.Config` value at
        `NormCast.lean`.
        -/
        if f'.isLambda && (cfg.beta || !f.isLambda) then
          let revArgs := e.getAppRevArgs
          go <| f'.betaRev revArgs
        else if let some eNew ← whnfDelayedAssigned? f' e then
          go eNew
        else
          let e := if f == f' then e else e.updateFn f'
          unless cfg.iota do return e
          /-
          All remaining reductions, including matcher reduction, require a constant head.
          Here `e` is `f' a₁ ... aₙ`, so `e.getAppFn` is `f'.getAppFn`. We still need
          `getAppFn` since reducing `f` can expose a partial application, e.g. when `f` is
          an assigned metavariable. Checking the head here avoids traversing the original
          arguments again in `reduceMatcher?` on every application.
          -/
          let .const cname lvls := f'.getAppFn | return e
          iota e cname lvls
      | .proj _ i c =>
        let k (c : Expr) := do
          match (← projectCore? c i) with
          | some e => go e
          | none => return e
        match (← getConfig).proj with
        | .no => return e
        | .yes => k (← go c)
        | .yesWithDelta => k (← whnf c)
        -- Remark: If the current transparency setting is `reducible`, we should not increase it to `instances`
        | .yesWithDeltaI => k (← whnfAtMostI c)
      | _ => unreachable!

  iota (e : Expr) (cname : Name) (lvls : List Level) : MetaM Expr := do
    let env ← getEnv
    if (← get).cache.noIota.contains env cname then return e
    if let some info := getMatcherInfoCore? env cname then
      match (← reduceMatcherCore e cname lvls info) with
      | .reduced eNew => go eNew
      | _ => pure e
    else
      let some cinfo := env.find? cname | return e
      match cinfo with
      | .recInfo rec    => reduceRec rec lvls e.getAppArgs (fun _ => return e) (fun e => do recordUnfold cinfo.name; go e)
      | .quotInfo rec   => reduceQuotRec rec e.getAppArgs (fun _ => return e) (fun e => do recordUnfold cinfo.name; go e)
      | c@(.defnInfo _) => do
        if (← isAuxDef c.name) then
          recordUnfold c.name
          deltaBetaDefinition c lvls e.getAppRevArgs (fun _ => return e) go
        else
          cacheNoIota env cname e
      | .inductInfo _ | .ctorInfo _ | .opaqueInfo _ | .thmInfo _ => cacheNoIota env cname e
      | .axiomInfo val => recordUnfoldAxiom val.name; return e

private abbrev SmartUnfoldingM := StateRefT (ExprStructMap Expr) (OptionT MetaM)

/--
`ite`, `dite`, `cond`, `Bool.and`, and `Bool.or` are `match`-expressions in disguise. If `e` is an
application of one of them and its condition reduces to `true` or `false`, return the selected
argument. Otherwise, return `none`.
-/
private def reduceSmartUnfoldingCond? (e : Expr) : MetaM (Option Expr) := do
  match_expr e with
  | Bool.and x y => select x y (mkConst ``Bool.false)
  | Bool.or x y => select x (mkConst ``Bool.true) y
  | cond _ c x y => select c x y
  | ite _ c h t e => select (mkDecide c h) t e
  | dite _ c h t e =>
    let d := mkDecide c h
    let mkProof (declName : Name) (b : Expr) : Expr :=
      mkApp3 (mkConst declName) c h (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b)
    select d (t.beta #[mkProof ``of_decide_eq_true (mkConst ``Bool.true)])
      (e.beta #[mkProof ``of_decide_eq_false (mkConst ``Bool.false)])
  | _ => return none
where
  mkDecide (c h : Expr) : Expr :=
    mkApp2 (mkConst ``Decidable.decide) c h

  select (c t e : Expr) : MetaM (Option Expr) := do
    let c ← whnf c
    if c.isConstOf ``Bool.true then return some t
    else if c.isConstOf ``Bool.false then return some e
    else return none

/--
  Recall that `_sunfold` auxiliary definitions contain the markers `markSmartUnfoldingMatch` (*) and `markSmartUnfoldingMatchAlt` (**).
  For example, consider the following definition
  ```
  def r (i j : Nat) : Nat :=
    i +
      match j with
      | Nat.zero => 1
      | Nat.succ j =>
        i + match j with
            | Nat.zero => 2
            | Nat.succ j => r i j
  ```
  produces the following `_sunfold` auxiliary definition with the markers
  ```
  def r._sunfold (i j : Nat) : Nat :=
    i +
      (*) match j with
      | Nat.zero => (**) 1
      | Nat.succ j =>
        i + (*) match j with
            | Nat.zero => (**) 2
            | Nat.succ j => (**) r i j
  ```

  `match` expressions marked with `markSmartUnfoldingMatch` (*) must be reduced, otherwise the resulting term is not definitionally
   equal to the given expression. The recursion may be interrupted as soon as the annotation `markSmartUnfoldingMatchAlt` (**) is reached.

  For example, the term `r i j.succ.succ` reduces to the definitionally equal term `i + (i + r i j)`.

  The cache initially maps each caller argument in `args` to itself, since the markers to reduce
  come from the `_sunfold` body.
-/
partial def smartUnfoldingReduce? (e : Expr) (args : Array Expr := #[]) : MetaM (Option Expr) :=
  let cache := args.foldl (init := {}) fun cache arg => cache.insert ⟨arg⟩ arg
  ((go e).run' cache).run
where
  go (e : Expr) : SmartUnfoldingM Expr := do
    if e.isAtomic then return e
    if let some r := (← get).get? ⟨e⟩ then return r
    let r ← visit e
    modify fun cache => cache.insert ⟨e⟩ r
    return r

  visit (e : Expr) : SmartUnfoldingM Expr := do
    match e with
    | .letE .. => goLet #[] e
    | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← go b)
    | .forallE .. => goForall #[] e
    | .app f a =>
      -- Do not visit the discarded argument: a marked `match` there may be stuck.
      if let some e ← reduceSmartUnfoldingCond? e then go e
      else return e.updateApp! (← go f) (← go a)
    | .proj _ _ s => return e.updateProj! (← go s)
    | .mdata d b =>
      let some inputs := smartUnfoldingMatchInputs? d |
        return e.updateMData! (← go b)
      if inputs == 0 then return ← goMatch b
      let args ← b.getAppArgs.mapIdxM fun i arg =>
        if inputs.testBit i then go arg else pure arg
      goMatch (mkAppN b.getAppFn args)
    | _ => return e

  /-- Accumulate the binders so each domain and the final body are instantiated only once. -/
  goForall (xs : Array Expr) (e : Expr) : SmartUnfoldingM Expr := do
    match e with
    | .forallE n d b bi =>
      withLocalDecl n bi (← go (d.instantiateRev xs)) fun x =>
        goForall (xs.push x) b
    | _ => mkForallFVars xs (← go (e.instantiateRev xs))

  /-- Visit consecutive `let` values in order and instantiate the body once for the whole block. -/
  goLet (xs : Array Expr) (e : Expr) : SmartUnfoldingM Expr := do
    match e with
    | .letE n t v b nondep =>
      let v ← go (v.instantiateRev xs)
      withLetDecl n (t.instantiateRev xs) v (nondep := nondep) fun x =>
        goLet (xs.push x) b
    | _ => mkLetFVars xs (← go (e.instantiateRev xs)) (generalizeNondepLet := false)

  goMatch (e : Expr) : SmartUnfoldingM Expr := do
    match (← reduceMatcher? e) with
    | ReduceMatcherResult.reduced e =>
      if let some alt := smartUnfoldingMatchAlt? e then
        return alt
      else
        go e
    | ReduceMatcherResult.stuck e' =>
      let some mvarId ← getStuckMVar? e' | failure
      /- Try to "unstuck" by resolving pending TC problems -/
      if (← Meta.synthPending mvarId) then
        goMatch e
      else
        failure
    | _ => failure

/--
Returns `true` if `declName` is the name of class field.
-/
private def isProjInst (declName : Name) : MetaM Bool := do
  let some { fromClass := true, .. } ← getProjectionFnInfo? declName | return false
  return true

/--
Auxiliary method for unfolding a class projection. Recall that class fields are not marked with
`[reducible]`, but we want to reduce them when the transparency setting is `.instances`.
For example, given `a b : Nat`, the term `a ≤ b` is `LE.le Nat instLENat a b`.
Unfolding the class field `LE.le` gives `instLENat.1 a b`. This method goes further and
reduces the instance projection to return `Nat.LE a b`.
-/
partial def unfoldProjInst? (e : Expr) : MetaM (Option Expr) := do
  let f := e.getAppFn
  let .const declName us := f | return none
  unless (← isProjInst declName) do return none
  let some fInfo ← withDefault <| getUnfoldableConst? declName | return none
  deltaBetaDefinition fInfo us e.getAppRevArgs (fun _ => pure none) fun e' => do
  /-
  Continuing the example: after delta-beta reducing `LE.le`, we get `e'` which is
  `instLENat.1 a b`. We consider the unfolding successful if this instance projection
  reduces to `Nat.LE a b` using `.instances` reducibility.
  -/
  let some r ← withReducibleAndInstances <| reduceProj? e'.getAppFn | return none
  recordUnfold declName
  return some <| mkAppN r e'.getAppArgs |>.headBeta

/--
Auxiliary method for unfolding a class projection when transparency is set to `TransparencyMode.instances`.
Recall that class instance projections are not marked with `[reducible]` because we want them to be
in "reducible canonical form".
See `unfoldProjInst?`
-/
partial def unfoldProjInstWhenInstances? (e : Expr) : MetaM (Option Expr) := do
  if (← getTransparency) matches .instances | .implicit then
    unfoldProjInst? e
  else
    return none

/--
When `true`, unfolding a `[reducible]` class field at `TransparencyMode.reducible` also unfolds
the associated instance projection at `TransparencyMode.instances`.

**Motivation:** Consider `a ≤ b` where `a b : Nat` and `LE.le` is `[reducible]`. Unfolding `LE.le`
gives `instLENat.1 a b`, which is stuck because `instLENat` is `[instance_reducible]` (not
`[reducible]`). Similarly, `stM m (ExceptT ε m) α` unfolds to an instance projection that is stuck
at `.reducible`. Without this option, marking a class field as `[reducible]` is pointless when the
instance providing it is only `[instance_reducible]`. This option makes the `[reducible]` annotation
on class fields work as the user expects by temporarily bumping to `.instances` for the projection.

See `unfoldDefault` for the implementation.
-/
register_builtin_option backward.whnf.reducibleClassField : Bool := {
  defValue := true
  descr    := "enables better support for unfolding type class fields marked as `[reducible]`"
}

/--
`deltaBetaDefinition` for the application `e` of `fInfo` at universe levels `us`, cached in
`Cache.unfold`: most applications get unfolded repeatedly, e.g. while `isDefEq` backtracks.
-/
private def deltaBetaCached (fInfo : ConstantInfo) (us : List Level) (e : Expr) : MetaM Expr := do
  let key : ExprStructEq := e
  let c := (← get).cache.unfold
  if let some r := c.new.find? key then
    return r
  let r ← match c.old.find? key with
    | some r => pure r
    | none => unfoldCore fInfo us e.getAppRevArgs
  modifyUnfoldCache (·.insert key r)
  return r

/--
Default unfolding function. `e` is of the form `f.{us} a₁ ... aₙ`, and `fInfo` is the `ConstantInfo` for `f`.
This function has special support for unfolding class fields.
The support is particularly important when the user marks a class field as `[reducible]` and
the transparency mode is `.reducible`. For example, suppose `e` is `a ≤ b` where `a b : Nat`,
and `LE.le` is marked as `[reducible]`. Simply unfolding `LE.le` would give `instLENat.1 a b`,
which would be stuck because `instLENat` has transparency `[instance_reducible]`. To avoid this, when we unfold
a `[reducible]` class field, we also unfold the associated projection `instLENat.1` using
`withReducibleAndInstances` (i.e. `.instances` transparency), ultimately returning `Nat.LE a b`.
-/
private def unfoldDefault (fInfo : ConstantInfo) (us : List Level) (e : Expr) : MetaM (Option Expr) := do
  if fInfo.hasValue then
    recordUnfold fInfo.name
    let e ← deltaBetaCached fInfo us e
    if !(← getOptionFlags).reducibleClassField then
      return some e
    else if !(← getTransparency) matches .reducible then
      return some e
    else if (← isProjInst fInfo.name) then
      let some r ← withReducibleAndInstances <| reduceProj? e.getAppFn | return some e
      return mkAppN r e.getAppArgs |>.headBeta
    else
      return some e
  else
    if fInfo.isAxiom then
      recordUnfoldAxiom fInfo.name
    return none

@[inline] private def findSmartUnfolding? (declName : Name) : MetaM (Option ConstantInfo) := do
  if (← get).cache.noSmartUnfolding.contains declName then return none
  let env ← getEnv
  let auxName := mkSmartUnfoldingNameFor declName
  let some info := env.find? auxName (skipRealize := true) |
    -- A miss in the public view must also hold in the private view.
    if env.isImportedConst declName && (!env.isExporting || !(env.setExporting false).contains auxName) then
      modifyCache fun c => { c with noSmartUnfolding := c.noSmartUnfolding.insert declName }
    return none
  return some info

/--
Unfold an application whose head has already been resolved to `fInfo` at levels `fLvls`.
The caller has checked transparency or explicitly requested that it be ignored.
-/
private def unfoldApp? (e : Expr) (fInfo : ConstantInfo) (fLvls : List Level) : MetaM (Option Expr) := do
  if fInfo.levelParams.length != fLvls.length then
    return none
  else
    let unfoldDefault (_ : Unit) : MetaM (Option Expr) :=
      unfoldDefault fInfo fLvls e
    if (← getOptionFlags).smartUnfolding then
      match (← findSmartUnfolding? fInfo.name) with
      | some fAuxInfo@(.defnInfo _) =>
        let revArgs := e.getAppRevArgs
        -- Preserve the smart unfolding annotations when the definition is overapplied.
        deltaBetaDefinition fAuxInfo fLvls revArgs (preserveMData := true) (fun _ => pure none) fun e₁ => do
          let some r ← smartUnfoldingReduce? e₁ revArgs | return none
          /-
            If `smartUnfoldingReduce?` succeeds, we should still check whether the argument the
            structural recursion is recursing on reduces to a constructor.
            This extra check is necessary in definitions (see issue #1081) such as
            ```
            inductive Vector (α : Type u) : Nat → Type u where
              | nil  : Vector α 0
              | cons : α → Vector α n → Vector α (n+1)

            def Vector.insert (a: α) (i : Fin (n+1)) (xs : Vector α n) : Vector α (n+1) :=
              match i, xs with
              | ⟨0,   _⟩,        xs => cons a xs
              | ⟨i+1, h⟩, cons x xs => cons x (xs.insert a ⟨i, Nat.lt_of_succ_lt_succ h⟩)
            ```
            The structural recursion is being performed using the vector `xs`. That is, we used `Vector.brecOn` to define
            `Vector.insert`. Thus, an application `xs.insert a ⟨0, h⟩` is **not** definitionally equal to
            `Vector.cons a xs` because `xs` is not a constructor application (the `Vector.brecOn` application is blocked).

            Remark 1: performing structural recursion on `Fin (n+1)` is not an option here because it is a `Subtype` and
            and the repacking in recursive applications confuses the structural recursion module.

            Remark 2: the match expression reduces reduces to `cons a xs` when the discriminants are `⟨0, h⟩` and `xs`.

            Remark 3: this check is unnecessary in most cases, but we don't need dependent elimination to trigger the issue
            fixed by this extra check. Here is another example that triggers the issue fixed by this check.
            ```
            def f : Nat → Nat → Nat
              | 0,   y   => y
              | x+1, y+1 => f (x-2) y
              | x+1, 0   => 0

            theorem ex : f 0 y = y := rfl
            ```

            Remark 4: the `return some r` in the following `let` is not a typo. Binport generated .olean files do not
            store the position of recursive arguments for definitions using structural recursion.
            Thus, we should keep `return some r` until Mathlib has been ported to Lean 3.
            Note that the `Vector` example above does not even work in Lean 3.
          -/
          let some recArgPos ← getStructuralRecArgPos? fInfo.name
            | recordUnfold fInfo.name; return some r
          let numArgs := e.getAppNumArgs
          if recArgPos >= numArgs then return none
          let recArg := e.getArg! recArgPos numArgs
          if !(← isConstructorApp (← whnfMatcher recArg)) then return none
          recordUnfold fInfo.name
          return some r
      | _ =>
        if (← getMatcherInfo? fInfo.name).isSome then
          -- Recall that `whnfCore` tries to reduce "matcher" applications.
          return none
        else
          unfoldDefault ()
    else
      unfoldDefault ()

mutual
  /--
  Unfold definition using "smart unfolding" if possible.
  If `ignoreTransparency = true`, then the definition is unfolded even if the transparency setting does not allow it.
  -/
  partial def unfoldDefinition? (e : Expr) (ignoreTransparency := false) : MetaM (Option Expr) :=
    match e with
    | .app f _ =>
      matchConstAux (ignoreTransparency := ignoreTransparency) f.getAppFn (fun _ => unfoldProjInstWhenInstances? e) fun fInfo fLvls => do
        unfoldApp? e fInfo fLvls
    | .const declName lvls => do
      let some cinfo ← getConstInfoNoEx? declName ignoreTransparency | pure none
      -- check smart unfolding only after `getUnfoldableConstNoEx?` because smart unfoldings have a
      -- significant chance of not existing and `Environment.contains` misses are more costly
      if (← getOptionFlags).smartUnfolding && (← getEnv).contains (mkSmartUnfoldingNameFor declName) then
        return none
      else
        unless cinfo.hasValue do
          if cinfo.isAxiom then
            recordUnfoldAxiom cinfo.name
          return none
        deltaDefinition cinfo lvls
          (fun _ => pure none)
          (fun e => do recordUnfold declName; pure (some e))
    | _ => return none
end

def unfoldDefinition (e : Expr) : MetaM Expr := do
  let some e ← unfoldDefinition? e | throwError "failed to unfold definition{indentExpr e}"
  return e

@[specialize] partial def whnfHeadPred (e : Expr) (pred : Expr → MetaM Bool) : MetaM Expr :=
  whnfEasyCases e fun e => do
    let e ← whnfCore e
    if (← pred e) then
        match (← unfoldDefinition? e) with
        | some e => whnfHeadPred e pred
        | none   => return e
    else
      return e

def whnfUntil (e : Expr) (declName : Name) : MetaM (Option Expr) := do
  let e ← whnfHeadPred e (fun e => return !e.isAppOf declName)
  if e.isAppOf declName then
    return e
  else
    return none

/-- Applies `whnfCore` while unfolding type annotations (`outParam`/`optParam`/etc.). -/
partial def whnfCoreUnfoldingAnnotations (e : Expr) : MetaM Expr :=
  whnfHeadPred e (fun e => return e.isTypeAnnotation)

/-- Try to reduce matcher/recursor/quot applications. We say they are all "morally" recursor applications. -/
def reduceRecMatcher? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if !e.isApp then
    return none
  else match (← reduceMatcher? e) with
    | .reduced e => return e
    | _ =>
      let .const cname lvls := e.getAppFn | return none
      let some cinfo := (← getEnv).find? cname | return none
      match cinfo with
      | .recInfo «rec»  => reduceRec «rec» lvls e.getAppArgs (fun _ => pure none) (fun e => do recordUnfold cinfo.name; pure (some e))
      | .quotInfo «rec» => reduceQuotRec «rec» e.getAppArgs (fun _ => pure none) (fun e => do recordUnfold cinfo.name; pure (some e))
      | c@(.defnInfo _) =>
        if (← isAuxDef c.name) then
          deltaBetaDefinition c lvls e.getAppRevArgs (fun _ => pure none) (fun e => do recordUnfold c.name; pure (some e))
        else
          return none
      | _ => return none

@[inline] def withNatValue (a : Expr) (k : Nat → MetaM (Option α)) : MetaM (Option α) := do
  if !a.hasExprMVar && a.hasFVar then
    return none
  let a ← instantiateMVars a
  if a.hasExprMVar || a.hasFVar then
    return none
  let a ← whnf a
  match a with
  | .const ``Nat.zero _ => k 0
  | .lit (.natVal v)    => k v
  | _                   => return none

def reduceUnaryNatOp (f : Nat → Nat) (a : Expr) : MetaM (Option Expr) :=
  withNatValue a fun a =>
  return mkRawNatLit <| f a

def reduceBinNatOp (f : Nat → Nat → Nat) (a b : Expr) : MetaM (Option Expr) :=
  withNatValue a fun a =>
  withNatValue b fun b => do
  trace[Meta.isDefEq.whnf.reduceBinOp] "{a} op {b}"
  return mkRawNatLit <| f a b

def reducePow (a b : Expr) : MetaM (Option Expr) :=
  withNatValue a fun a =>
  withNatValue b fun b => OptionT.run do
  guard (← checkExponent b)
  trace[Meta.isDefEq.whnf.reduceBinOp] "{a} ^ {b}"
  return mkRawNatLit <| a ^ b

def reduceShiftLeft (a b : Expr) : MetaM (Option Expr) :=
  withNatValue a fun a =>
  withNatValue b fun b => OptionT.run do
  guard (← checkShiftLeft a b)
  trace[Meta.isDefEq.whnf.reduceBinOp] "{a} <<< {b}"
  return mkRawNatLit <| a <<< b

def reduceBinNatPred (f : Nat → Nat → Bool) (a b : Expr) : MetaM (Option Expr) := do
  withNatValue a fun a =>
  withNatValue b fun b =>
  return toExpr <| f a b

@[inline] def withByteArrayValue (a : Expr) (k : ByteArray → MetaM (Option α)) : MetaM (Option α) := do
  if !a.hasExprMVar && a.hasFVar then
    return none
  let a ← instantiateMVars a
  if a.hasExprMVar || a.hasFVar then
    return none
  match (← whnf a) with
  | .lit (.byteArrayVal v) => k v
  | _                      => return none

/--
Reduces `Nat` operations, as well as `ByteArray.size` and `ByteArray.getAsNat!` on byte array
literals, mirroring the kernel.
-/
def reduceNat? (e : Expr) : MetaM (Option Expr) :=
  match e with
  | .app (.const fn _) a =>
    if fn == ``Nat.succ then
      reduceUnaryNatOp Nat.succ a
    else if fn == ``Nat.popcount then
      reduceUnaryNatOp Nat.popcount a
    else if fn == ``ByteArray.size then
      withByteArrayValue a fun a => return mkRawNatLit a.size
    else
      return none
  | .app (.app (.const fn _) a1) a2 =>
    match fn with
    | ``Nat.add => reduceBinNatOp Nat.add a1 a2
    | ``Nat.sub => reduceBinNatOp Nat.sub a1 a2
    | ``Nat.mul => reduceBinNatOp Nat.mul a1 a2
    | ``Nat.div => reduceBinNatOp Nat.div a1 a2
    | ``Nat.mod => reduceBinNatOp Nat.mod a1 a2
    | ``Nat.pow => reducePow a1 a2
    | ``Nat.gcd => reduceBinNatOp Nat.gcd a1 a2
    | ``Nat.beq => reduceBinNatPred Nat.beq a1 a2
    | ``Nat.ble => reduceBinNatPred Nat.ble a1 a2
    | ``Nat.land => reduceBinNatOp Nat.land a1 a2
    | ``Nat.lor  => reduceBinNatOp Nat.lor a1 a2
    | ``Nat.xor  => reduceBinNatOp Nat.xor a1 a2
    | ``Nat.shiftLeft  => reduceShiftLeft a1 a2
    | ``Nat.shiftRight => reduceBinNatOp Nat.shiftRight a1 a2
    | ``ByteArray.getAsNat! =>
      withByteArrayValue a1 fun a =>
      withNatValue a2 fun i =>
      return mkRawNatLit (if h : i < a.size then a[i].toNat else 0)
    | _ => return none
  | _ =>
    return none


/--
Only check locals on insertion. Contexts sharing the cache must give each `FVarId`
the same meaning. Wherever a variable is in scope, so are its dependencies.
Use `withFreshCache` when giving an existing variable a different meaning.

We conservatively exclude local definitions to avoid tracking which ones unfold,
and types containing metavariables since reduction may inspect a local's type.
-/
private def canCacheOpenWHNF (e r : Expr) (lctx : LocalContext) : Bool :=
  !e.hasMVar && !r.hasMVar && e != r && go e
where
  go (e : Expr) : Bool :=
    if !e.hasFVar then true
    else match e with
    | .fvar id =>
      -- Reduction can discard an argument whose free variables are not in the current context.
      match lctx.find? id with
      | some (.cdecl (type := type) ..) => !type.hasMVar
      | _ => false
    | .app f a => go f && go a
    | .proj _ _ c => go c
    | _ => false

@[inline] private def useWHNFCache (e : Expr) : MetaM Bool := do
  if e.hasExprMVar || (← read).customCanUnfoldPredicate?.isSome then return false
  if !e.hasFVar then return true
  -- Limit the cost of walking open subterms when deciding whether to insert a result.
  return e.approxDepth ≤ 8 && !e.hasLevelMVar && !(← read).trackZetaDelta

@[inline] private def isNonReducibleImportedConst (env : Environment) (n : Name) : Bool :=
  env.withAsyncConst n
    (fun
      | .inductInfo _ | .thmInfo _ | .opaqueInfo _ => true
      | .ctorInfo _ => n != ``Nat.succ
      | _ => false)
    (fun _ => false)

set_option compiler.exportBorrowAnnotation true in
@[export lean_whnf]
partial def whnfImp (e : Expr) : MetaM Expr := do
  match e with
  | .forallE .. | .lam .. | .sort .. | .lit .. => return e
  | .const n _ =>
    if isNonReducibleImportedConst (← getEnv) n then return e
  | .fvar fvarId =>
    unless ← fvarId.isLetVar do return e
  | .app f _ =>
    match f.getAppFn with
    | .const n _ =>
      if isNonReducibleImportedConst (← getEnv) n then return e
    | .fvar fvarId =>
      unless ← fvarId.isLetVar do return e
    | _ => pure ()
  | _ => pure ()
  withIncRecDepth <| whnfEasyCases e fun e => do
    if (← useWHNFCache e) then
      -- one key for the lookup and the insertion: the configuration does not change in between
      let key ← mkExprConfigCacheKey e
      match (← get).cache.whnf.find? key with
      | some e' => return e'
      | none    =>
        let r ← whnfUncached e
        if !e.hasFVar || canCacheOpenWHNF e r (← getLCtx) then
          modifyCache fun c => { c with whnf := c.whnf.insert key r }
        return r
    else
      whnfUncached e
where
  whnfUncached (e : Expr) : MetaM Expr :=
    withTraceNode `Meta.whnf (fun _ => return m!"Non-easy whnf: {e}") do
      checkSystem "whnf"
      /-
      For a constant-headed application, a `noIota` hit means `whnfCore` would return `e`
      unchanged. Use the head declaration to specialize the remaining reduction steps below.
      -/
      if let .app f _ := e then
        if let .const n us := f.getAppFn then
          let env ← getEnv
          if (← get).cache.noIota.contains env n then
            match env.find? n with
            -- Among inductives, theorems, opaques, and constructors, only `Nat.succ` can reduce via `reduceNat?`.
            | some (.inductInfo _) | some (.thmInfo _) | some (.opaqueInfo _) => return e
            | some (.ctorInfo _) =>
              if n != ``Nat.succ then return e
              return (← reduceNat? e).getD e
            | some info@(.defnInfo _) =>
              if let some r ← reduceNat? e then return r
              let r? ← if (← canUnfold info) then unfoldApp? e info us else unfoldProjInstWhenInstances? e
              if let some r := r? then return ← whnfImp r
              return e
            | _ => pure ()
      let e' ← whnfCore e
      match (← reduceNat? e') with
      | some v => return v
      | none   =>
        /-
        Do not unfold a matcher application that `whnfCore` has just failed to reduce.
        `whnfCore` reduces the matcher body applied to the discriminants, and it is stuck because
        some discriminant does not reduce to a constructor. Unfolding the matcher produces the same
        `casesOn` application, so `whnfCore` would reduce the same discriminants a second time and
        get stuck again. With `k` nested stuck matchers, e.g. `a - k` for a variable `a`, each
        level would reduce the level below twice, and `whnf` would take `2^k` steps.

        With `smartUnfolding`, `unfoldDefinition?` already returns `none` for matchers.

        This check is not in `unfoldDefinition?` because `isDefEq` also uses that function, and
        there unfolding a stuck matcher is useful: it exposes the `casesOn` application, which can
        then be compared with the other side.
        -/
        if !(← getOptionFlags).smartUnfolding then
          if let .const declName _ := e'.getAppFn then
            if (← getMatcherInfo? declName).isSome then return e'
        match (← unfoldDefinition? e') with
        | some e'' => whnfImp e''
        | none => return e'

/-- If `e` is a projection function that satisfies `p`, then reduce it -/
def reduceProjOf? (e : Expr) (p : Name → Bool) : MetaM (Option Expr) := do
  if !e.isApp then
    pure none
  else match e.getAppFn with
    | .const name .. => do
      let env ← getEnv
      match env.getProjectionStructureName? name with
      | some structName =>
        if p structName then
          Meta.unfoldDefinition? e
        else
          pure none
      | none => pure none
    | _ => pure none

builtin_initialize
  registerTraceClass `Meta.whnf
  registerTraceClass `Meta.isDefEq.whnf.reduceBinOp

end Lean.Meta
