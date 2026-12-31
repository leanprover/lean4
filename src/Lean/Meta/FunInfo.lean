/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.InferType
import Init.Data.Range.Polymorphic.Iterators
import Lean.Util.CollectFVars
import Lean.ProjFns

public section

namespace Lean.Meta

private structure FunInfoEnvCacheKey where
  c : Name
  ls : List Level
  maxArgs? : Option Nat
deriving BEq, Hashable, TypeName

private structure GenericFunInfoKey where
  c : Name
  maxArgs? : Option Nat
deriving BEq, Hashable, TypeName

/--
`FunInfo` of a constant at its own universe level parameters, see `mkGenericFunInfo?`.

The universe levels of an instance of the constant only affect the field `isProp`: a parameter
whose type is in `Sort u` is a proposition only at the instances where `u` is zero.
-/
private structure GenericFunInfo where
  info : FunInfo
  levelParams : List Name
  /--
  Pairs `(i, u)` such that the type of parameter `i` is in `Sort u`, and whether `u` is zero depends
  on the universe levels.
  -/
  propLevels : Array (Nat × Level)
  /--
  Inductive types at the result of a parameter type that were not classes when the information was
  computed. The information is not valid in an environment where one of them is a class.
  -/
  nonClasses : Array Name

private structure GenericFunInfoResult where
  val? : Option GenericFunInfo
deriving TypeName

private def GenericFunInfo.instantiate (g : GenericFunInfo) (us : List Level) : MetaM FunInfo := do
  if g.propLevels.isEmpty then
    return g.info
  let mut paramInfo := g.info.paramInfo
  for (i, u) in g.propLevels do
    let u ← instantiateLevelMVars (u.instantiateParams g.levelParams us)
    if u.isAlwaysZero then
      paramInfo := paramInfo.modify i fun info => { info with isProp := true }
  return { g.info with paramInfo }

/--
Returns `true` if `e` is a projection function applied to a structure that is a bound variable or
another such application. Its weak head normal form is a projection of a variable.
-/
private partial def isStuckProjApp (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const declName _ =>
    match env.getProjectionFnInfo? declName with
    | some info =>
      let nargs := e.getAppNumArgs
      if info.numParams < nargs then
        let s := e.getArg! info.numParams
        s.isBVar || isStuckProjApp env s
      else
        false
    | none => false
  | _ => false

/-- Bound the work spent following reducible definitions before falling back to ordinary inference. -/
private def maxTypeUnfolds : Nat := 8

private def unfoldReducibleType? (env : Environment) (type : Expr) (fuel : Nat) : Option Expr := do
  guard (fuel > 0)
  let .const c _ := type.getAppFn | none
  guard (getReducibilityStatusCore env c == .reducible)
  let some (.defnInfo info) := env.find? c | none
  -- Only the shape of the result matters, so we can skip universe substitution.
  return info.value.betaRev type.getAppRevArgs

/--
Returns `some head?` if reduction cannot expose further binders. If the head is an inductive
type, return its name so we can track changes to its class status.
-/
private def stuckHead? (env : Environment) (type : Expr) : Option (Option Name) :=
  match type.getAppFn with
  | .sort _ | .bvar _ => some none
  | .const declName _ =>
    if isInductiveCore env declName then
      some (some declName)
    else if isStuckProjApp env type then
      some none
    else
      none
  | _ => none

private partial def stuckResult? (env : Environment) (type : Expr) (fuel := maxTypeUnfolds) : Option (Option Name) :=
  match type.consumeTypeAnnotations with
  | .forallE _ _ b _ => stuckResult? env b fuel
  | type => do
    if let some head? := stuckHead? env type then return head?
    stuckResult? env (← unfoldReducibleType? env type fuel) (fuel - 1)

/--
Collects `GenericFunInfo.nonClasses` for the first `maxArgs?` binders. Unfolding a reducible
definition in the result can expose more binders whose domains must also be checked.
-/
private partial def collectNonClasses? (env : Environment) (type : Expr) (maxArgs? : Option Nat)
    (i : Nat := 0) (acc : Array Name := #[]) (fuel := maxTypeUnfolds) : Option (Array Name) :=
  if maxArgs? == some i then
    some acc
  else match type.consumeTypeAnnotations with
    | .forallE _ d b _ =>
      match stuckResult? env d with
      | none => none
      | some none => collectNonClasses? env b maxArgs? (i+1) acc fuel
      | some (some declName) =>
        let acc := if isClass env declName || acc.contains declName then acc else acc.push declName
        collectNonClasses? env b maxArgs? (i+1) acc fuel
    | result => do
      if (stuckHead? env result).isSome then return acc
      collectNonClasses? env (← unfoldReducibleType? env result fuel) maxArgs? i acc (fuel - 1)

/-- Returns the sorted indices of the variables in `fvars` that occur in `e`. -/
private def collectDeps (fvars : Array Expr) (e : Expr) : Array Nat :=
  let fvarSet := (collectFVars {} e).fvarSet
  (Array.range fvars.size).filter fun i => fvarSet.contains fvars[i]!.fvarId!

/-- Update `hasFwdDeps` fields using new `backDeps` -/
private def updateHasFwdDeps (pinfo : Array ParamInfo) (backDeps : Array Nat) : Array ParamInfo :=
  if backDeps.size == 0 then
    pinfo
  else
    -- update hasFwdDeps fields
    pinfo.mapIdx fun i info =>
      if info.hasFwdDeps then
        info
      else if backDeps.contains i then
        { info with hasFwdDeps := true }
      else
        info

/--
Quick test for `isDecInst`: returns `.undef` if deciding whether `type` is a (possibly dependent)
function type whose result is an application of `Decidable` requires reduction.
-/
private def isDecInstQuick (type : Expr) : MetaM LBool := do
  match type with
  | .forallE _ _ b _ => isDecInstQuick b
  | _ =>
    match type.getAppFn with
    | .const declName _ =>
      if declName == ``Decidable then
        return .true
      else if isInductiveCore (← getEnv) declName then
        return .false
      else
        return .undef
    | .fvar fvarId => if (← fvarId.isLetVar) then return .undef else return .false
    | .bvar _ | .sort _ => return .false
    | _ => return .undef

private def isDecInst (type : Expr) : MetaM Bool := do
  match (← isDecInstQuick type) with
  | .true => return true
  | .false => return false
  | .undef => forallTelescopeReducing type fun _ type => return type.isAppOf ``Decidable

/--
Computes the `FunInfo` of a function of type `fnType`.
If `generic` is `true`, also returns the `propLevels` of `GenericFunInfo`.
-/
private def getFunInfoCore (fnType : Expr) (maxArgs? : Option Nat) (generic : Bool) : MetaM (FunInfo × Array (Nat × Level)) :=
  withAtLeastTransparency TransparencyMode.default do
    forallBoundedTelescope fnType maxArgs? fun fvars type => do
      let mut paramInfo := #[]
      let mut higherOrderOutParams : FVarIdSet := {}
      let mut propLevels := #[]
      for h : i in *...fvars.size do
        let fvar := fvars[i]
        let decl ← getFVarLocalDecl fvar
        let backDeps := collectDeps fvars decl.type
        let dependsOnHigherOrderOutParam :=
          !higherOrderOutParams.isEmpty
          && Option.isSome (decl.type.find? fun e => e.isFVar && higherOrderOutParams.contains e.fvarId!)
        let className? ← isClass? decl.type
        /-
        **Note**: We use `isClass? decl.type` instead of relying solely on binder annotations
        (`[...]`) because users sometimes use implicit binders for class types when the instance
        is already available from context. For example:
        ```
        structure OrdSet (α : Type) [Hashable α] [BEq α] where ...
        def OrdSet.insert {_ : Hashable α} {_ : BEq α} (s : OrdSet α) (a : α) : OrdSet α := ...
        ```
        Here, `Hashable` and `BEq` are classes, but implicit binders are used because the
        instances come from `OrdSet`'s parameters.

        However, we also require the binder to be non-explicit because structures extending
        classes use explicit binders for their constructor parameters:
        ```
        structure MyGroupTopology (α : Type) extends MyTopology α, IsContinuousMul α
        -- Constructor type:
        -- MyGroupTopology.mk (toMyTopology : MyTopology α) (toIsContinuousMul : IsContinuousMul α) : ...
        ```
        These explicit parameters should not be treated as instances for automation purposes.

        -/
        let isInstance := className?.isSome && !decl.binderInfo.isExplicit
        paramInfo := updateHasFwdDeps paramInfo backDeps
        let isProp ← isProp decl.type
        if generic && !isProp then
          -- Even a stuck projection may have a type that reduces to a sort only at some
          -- universe levels. If `getLevel` fails, `mkGenericFunInfo?` declines to cache it.
          let u ← getLevel decl.type
          unless u.isNeverZero do
            propLevels := propLevels.push (i, u)
        paramInfo := paramInfo.push {
          backDeps, dependsOnHigherOrderOutParam, isInstance
          binderInfo := decl.binderInfo
          isProp
          isDecInst  := (← isDecInst decl.type)
        }
        if isInstance then
          /- Collect higher order output parameters of this class IF `isInstance` is `true` -/
          let some className := className? | unreachable!
          /- Collect higher order output parameters of this class IF `isInstance` is `true` -/
          if let some outParamPositions := getOutParamPositions? (← getEnv) className then
            unless outParamPositions.isEmpty do
              let args := decl.type.getAppArgs
              for h2 : i in *...args.size do
                if outParamPositions.contains i then
                  let arg := args[i]
                  if let some idx := fvars.idxOf? arg then
                    if (← whnf (← inferType arg)).isForall then
                      paramInfo := paramInfo.modify idx fun info => { info with higherOrderOutParam := true }
                      higherOrderOutParams := higherOrderOutParams.insert arg.fvarId!
      let resultDeps := collectDeps fvars type
      paramInfo := updateHasFwdDeps paramInfo resultDeps
      return ({ resultDeps, paramInfo }, propLevels)

/--
Returns the `FunInfo` of `c` at its own universe parameters when the telescope is stable under
universe substitution and we can determine which parameter types become propositions.
-/
private def mkGenericFunInfo? (c : Name) (maxArgs? : Option Nat) : MetaM GenericFunInfoResult := do
  let cinfo ← getConstVal c
  let some nonClasses := collectNonClasses? (← getEnv) cinfo.type maxArgs? | return ⟨none⟩
  try
    let (info, propLevels) ← getFunInfoCore cinfo.type maxArgs? (generic := !cinfo.levelParams.isEmpty)
    return ⟨some { info, propLevels, nonClasses, levelParams := cinfo.levelParams }⟩
  catch _ =>
    return ⟨none⟩

private def getFunInfoAux (fn : Expr) (maxArgs? : Option Nat) : MetaM FunInfo := do
  let key ← mkInfoCacheKey fn maxArgs?
  if let some finfo := (← get).cache.funInfo.find? key then
    return finfo
  let k : MetaM FunInfo := return (← getFunInfoCore (← inferType fn) maxArgs? (generic := false)).1
  let finfo ← match fn with
    | .const c ls =>
      -- We share the result with any thread that can see `c`.
      let g ← realizeValue c { c, maxArgs? : GenericFunInfoKey } (mkGenericFunInfo? c maxArgs?)
      match g.val? with
      | some g =>
        -- The information is shared by all instances of `c`.
        let env ← getEnv
        if g.levelParams.length == ls.length && !g.nonClasses.any (isClass env) then g.instantiate ls else k
      | none =>
        if ls.any (·.hasMVar) then
          -- If any level mvars are present, other threads should not be able to encounter
          -- the same `fn` and sharing would just waste time.
          k
        else
          realizeValue c { c, ls, maxArgs? : FunInfoEnvCacheKey } k
    | _ => k
  modify fun s => { s with cache := { s.cache with funInfo := s.cache.funInfo.insert key finfo } }
  return finfo

def getFunInfo (fn : Expr) (maxArgs? : Option Nat := none) : MetaM FunInfo :=
  getFunInfoAux fn maxArgs?

def getFunInfoNArgs (fn : Expr) (nargs : Nat) : MetaM FunInfo :=
  getFunInfoAux fn (some nargs)

def FunInfo.getArity (info : FunInfo) : Nat :=
  info.paramInfo.size

end Lean.Meta
