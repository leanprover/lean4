/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Verif.VerifiedLcnfImpure.Base.LCtx
public import Lean.Compiler.LCNF.ConfigOptions
import all Lean.Compiler.LCNF.Basic

/-!
A `StateT`-based replacement for `Lean.Compiler.LCNF.CompilerM` with the same names, so that pass
code can be translated verbatim. The effects of `CoreM` that the passes rely on (fresh names, the
environment, and the impure declaration store written by `saveImpure`) are part of the state.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

abbrev Phase := PhaseModel
abbrev AuxDeclCacheKey := AuxDeclCacheKeyModel
abbrev CompilerM.State := CompilerM.StateModel
abbrev CompilerM.Context := CompilerM.ContextModel

abbrev CompilerM := ReaderT CompilerM.Context <| StateT CompilerM.State <| Except Exception

/--
`try ... finally` in `CompilerM`, for `CoreM` code that uses it. The finalizer runs after the body
returns; an exception aborts the computation and discards the state anyway.
-/
instance : MonadFinally (Except ε) where
  tryFinally' x h := match x with
    | .ok a => do return (a, ← h (some a))
    | .error e => do let _ ← h none; throw e

instance : MonadNameGenerator CompilerM where
  getNGen := return (← get).ngen
  setNGen ngen := modify fun s => { s with ngen }

instance : MonadEnv CompilerM where
  getEnv := return (← get).env
  modifyEnv f := modify fun s => { s with env := f s.env }

instance : MonadOptions CompilerM where
  getOptions := return {}

instance : MonadWithOptions CompilerM where
  withOptions _ x := x

instance : MonadRef CompilerM where
  getRef := return .missing
  withRef _ x := x

instance : AddMessageContext CompilerM where
  addMessageContext msgData := return msgData

instance : MonadTrace CompilerM where
  getTraceState := return {}
  modifyTraceState _ := return ()
  getInheritedTraceOptions := return {}

@[inline] def withPhase (phase : Phase) (x : CompilerM α) : CompilerM α :=
  withReader (fun ctx => { ctx with phase }) x

def getPhase : CompilerM Phase :=
  return (← read).phase

def getPurity : CompilerM Purity :=
  return (← getPhase).toPurity

def inBasePhase : CompilerM Bool :=
  return (← getPhase) matches .base

def getType (fvarId : FVarId) : CompilerM Expr := do
  let lctx := (← get).lctx
  let pu ← getPurity
  if let some decl := (lctx.letDecls pu)[fvarId]? then
    return decl.type
  else if let some decl := (lctx.params pu)[fvarId]? then
    return decl.type
  else if let some decl := (lctx.funDecls pu)[fvarId]? then
    return decl.type
  else
    throwError "unknown free variable {fvarId.name}"

def getBinderName (fvarId : FVarId) : CompilerM Name := do
  let lctx := (← get).lctx
  let pu ← getPurity
  if let some decl := (lctx.letDecls pu)[fvarId]? then
    return decl.binderName
  else if let some decl := (lctx.params pu)[fvarId]? then
    return decl.binderName
  else if let some decl := (lctx.funDecls pu)[fvarId]? then
    return decl.binderName
  else
    throwError "unknown free variable {fvarId.name}"

def findParam? (fvarId : FVarId) : CompilerM (Option (Param pu)) := do
  return ((← get).lctx.params pu)[fvarId]?

def findLetDecl? (fvarId : FVarId) : CompilerM (Option (LetDecl pu)) := do
  return ((← get).lctx.letDecls pu)[fvarId]?

def findFunDecl? (fvarId : FVarId) : CompilerM (Option (FunDecl pu)) := do
  return ((← get).lctx.funDecls pu)[fvarId]?

def findLetValue? (fvarId : FVarId) : CompilerM (Option (LetValue pu)) := do
  let some { value, .. } ← findLetDecl? fvarId | return none
  return some value

def isConstructorApp (fvarId : FVarId) : CompilerM Bool := do
  let some (.const declName _ _) ← findLetValue? fvarId | return false
  return (← getEnv).find? declName matches some (.ctorInfo ..)

def Arg.isConstructorApp (arg : Arg pu) : CompilerM Bool := do
  let .fvar fvarId := arg | return false
  LCNF.isConstructorApp fvarId

def getParam (fvarId : FVarId) : CompilerM (Param pu) := do
  let some param ← findParam? fvarId | throwError "unknown parameter {fvarId.name}"
  return param

def getLetDecl (fvarId : FVarId) : CompilerM (LetDecl pu) := do
  let some decl ← findLetDecl? fvarId | throwError "unknown let-declaration {fvarId.name}"
  return decl

def getFunDecl (fvarId : FVarId) : CompilerM (FunDecl pu) := do
  let some decl ← findFunDecl? fvarId | throwError "unknown local function {fvarId.name}"
  return decl

@[inline] def modifyLCtx (f : LCtx → LCtx) : CompilerM Unit := do
   modify fun s => { s with lctx := f s.lctx }

def eraseLetDecl (decl : LetDecl pu) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseLetDecl decl

def eraseFunDecl (decl : FunDecl pu) (recursive := true) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseFunDecl decl recursive

def eraseCode (code : Code pu) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseCode code

def eraseParam (param : Param pu) : CompilerM Unit :=
  modifyLCtx fun lctx => lctx.eraseParam param

def eraseParams (params : Array (Param pu)) : CompilerM Unit :=
  modifyLCtx fun lctx => lctx.eraseParams params

def eraseCodeDecl (decl : CodeDecl pu) : CompilerM Unit := do
  match decl with
  | .letValues ps .. => eraseParams ps
  | .let decl => eraseLetDecl decl
  | .jp decl | .fun decl _ => eraseFunDecl decl
  | .sset .. | .uset .. | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => return ()

/--
Erase all free variables occurring in `decls` from the local context.
-/
def eraseCodeDecls (decls : Array (CodeDecl pu)) : CompilerM Unit := do
  decls.forM fun decl => eraseCodeDecl decl

def eraseDecl (decl : Decl pu) : CompilerM Unit := do
  eraseParams decl.params
  decl.value.forCodeM eraseCode

abbrev Decl.erase (decl : Decl pu) : CompilerM Unit :=
  eraseDecl decl

/--
A free variable substitution.
We use these substitutions when inlining definitions and "internalizing" LCNF code into `CompilerM`.
During the internalization process, we ensure all free variables in the LCNF code do not collide with existing ones
at the `CompilerM` local context.
Remark: in LCNF, (computationally relevant) data is in A-normal form, but this is not the case for types and type formers.
So, when inlining we often want to replace a free variable with a type or type former.

The substitution contains entries `fvarId ↦ e` s.t., `e` is a valid LCNF argument. That is,
it is a free variable, a type (or type former), or `lcErased`.

`Check.lean` contains a substitution validator.
-/
abbrev FVarSubst (pu : Purity) := Std.HashMap FVarId (Arg pu)

/--
Replace the free variables in `e` using the given substitution.

If `translator = true`, then we assume the free variables occurring in the range of the substitution are in another
local context. For example, `translator = true` during internalization where we are making sure all free variables
in a given expression are replaced with new ones that do not collide with the ones in the current local context.

If `translator = false`, we assume the substitution contains free variable replacements in the same local context,
and given entries such as `x₁ ↦ x₂`, `x₂ ↦ x₃`, ..., `xₙ₋₁ ↦ xₙ`, and the expression `f x₁ x₂`, we want the resulting
expression to be `f xₙ xₙ`. We use this setting, for example, in the simplifier.
-/
def normExprImp (s : FVarSubst pu) (e : Expr) (translator : Bool) (fuel : Nat := s.size) : Expr :=
  go e fuel
where
  goApp (e : Expr) (fuel : Nat) : Expr :=
    match _h : e with
    | .app f a => e.updateApp! (goApp f fuel) (go a fuel)
    | _ => go e fuel
  termination_by (fuel, sizeOf e, 1)
  decreasing_by all_goals (subst_vars; decreasing_tactic)

  go (e : Expr) (fuel : Nat) : Expr :=
    if e.hasFVar then
      match e with
      | .fvar fvarId => match s[fvarId]? with
        | some (.fvar fvarId') => if translator then .fvar fvarId' else match fuel with
          | 0 => .fvar fvarId'
          | fuel + 1 => go (.fvar fvarId') fuel
        | some (.type e _) => if translator then e else match fuel with
          | 0 => e
          | fuel + 1 => go e fuel
        | some .erased => erasedExpr
        | none => e
      | .lit .. | .const .. | .sort .. | .mvar .. | .bvar .. => e
      | .app f a => e.updateApp! (goApp f fuel) (go a fuel) |>.headBeta
      | .mdata _ b => e.updateMData! (go b fuel)
      | .proj _ _ b => e.updateProj! (go b fuel)
      | .forallE _ d b _ => e.updateForallE! (go d fuel) (go b fuel)
      | .lam _ d b _ => e.updateLambdaE! (go d fuel) (go b fuel)
      | .letE .. => unreachable! -- Valid LCNF does not contain `let`-declarations
    else
      e
  termination_by (fuel, sizeOf e, 0)

/--
Result type for `normFVar` and `normFVarImp`.
-/
inductive NormFVarResult where
  | /-- New free variable. -/
    fvar (fvarId : FVarId)
  | /--
    Free variable has been erased. This can happen when instantiating polymorphic code
    with computationally irrelevant stuff. -/
    erased
  deriving Inhabited

/--
Normalize the given free variable.
See `normExprImp` for documentation on the `translator` parameter.
This function is meant to be used in contexts where the input free-variable is computationally relevant.
This function panics if the substitution is mapping `fvarId` to an expression that is not another free variable.
That is, it is not a type (or type former), nor `lcErased`. Recall that a valid `FVarSubst` contains only
expressions that are free variables, `lcErased`, or type formers.
-/
def normFVarImp (s : FVarSubst pu) (fvarId : FVarId) (translator : Bool) (fuel : Nat := s.size) : NormFVarResult :=
  match s[fvarId]? with
  | some (.fvar fvarId') =>
    if translator then
      .fvar fvarId'
    else
      match fuel with
      | 0 => .fvar fvarId'
      | fuel + 1 => normFVarImp s fvarId' translator fuel
  -- Types and type formers are only preserved as hints and
  -- are erased in computationally relevant contexts.
  | some .erased | some (.type _ _) => .erased
  | none => .fvar fvarId

/--
Replace the free variables in `arg` using the given substitution.

See `normExprImp`
-/
def normArgImp (s : FVarSubst pu) (arg : Arg pu) (translator : Bool) (fuel : Nat := s.size) : Arg pu :=
  match arg with
  | .erased => arg
  | .fvar fvarId =>
    match s[fvarId]? with
    | some (arg'@(.fvar _)) =>
      if translator then arg' else match fuel with
        | 0 => arg'
        | fuel + 1 => normArgImp s arg' translator fuel
    | some (arg'@.erased) | some (arg'@(.type _ _)) => arg'
    | none => arg
  | .type e _ => arg.updateType! (normExprImp s e translator)

def normArgsImp (s : FVarSubst pu) (args : Array (Arg pu)) (translator : Bool) : Array (Arg pu) :=
  args.mapMono (normArgImp s · translator)

/--
Replace the free variables in `e` using the given substitution.

See `normExprImp`
-/
def normLetValueImp (s : FVarSubst pu) (e : LetValue pu) (translator : Bool) : LetValue pu :=
  match e with
  | .erased | .lit .. => e
  | .proj _ _ fvarId _ | .sproj _ _ fvarId _ | .uproj _ fvarId _ | .oproj _ fvarId _  =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateProj! fvarId'
    | .erased => .erased
  | .const _ _ args _ | .ctor _ args _ | .fap _ args _ | .pap _ args _ =>
    e.updateArgs! (normArgsImp s args translator)
  | .fvar fvarId args => match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateFVar! fvarId' (normArgsImp s args translator)
    | .erased => .erased
  | .reset n fvarId _ =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateReset! n fvarId'
    | .erased => .erased
  | .reuse fvarId info updateHeader args _ =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateReuse! fvarId' info updateHeader (normArgsImp s args translator)
    | .erased => .erased
  | .box ty fvarId _ =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateBox! ty fvarId'
    | .erased => .erased
  | .unbox fvarId _ =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateUnbox! fvarId'
    | .erased => .erased
  | .isShared fvarId _ =>
    match normFVarImp s fvarId translator with
    | .fvar fvarId' => e.updateIsShared! fvarId'
    | .erased => .erased

/--
Interface for monads that have a free substitutions.
-/
class MonadFVarSubst (m : Type → Type) (pu : outParam Purity) (translator : outParam Bool) where
  getSubst : m (FVarSubst pu)

export MonadFVarSubst (getSubst)

instance (m n) [MonadLift m n] [MonadFVarSubst m pu t] : MonadFVarSubst n pu t where
  getSubst := liftM (getSubst : m _)

class MonadFVarSubstState (m : Type → Type) (pu : outParam Purity) where
  modifySubst : (FVarSubst pu → FVarSubst pu) → m Unit

export MonadFVarSubstState (modifySubst)

instance (m n) [MonadLift m n] [MonadFVarSubstState m pu] : MonadFVarSubstState n pu where
  modifySubst f := liftM (modifySubst f : m _)

/--
Add the substitution `fvarId ↦ e`, `e` must be a valid LCNF `Arg`.

See `Check.lean` for the free variable substitution checker.
-/
@[inline] def addSubst [MonadFVarSubstState m pu] (fvarId : FVarId) (arg : Arg pu) : m Unit :=
  modifySubst fun s => s.insert fvarId arg

/--
Add the entry `fvarId ↦ fvarId'` to the free variable substitution.
-/
@[inline] def addFVarSubst [MonadFVarSubstState m ph] (fvarId : FVarId) (fvarId' : FVarId) : m Unit :=
  modifySubst fun s => s.insert fvarId (.fvar fvarId')

@[inline, inherit_doc normFVarImp] def normFVar [MonadFVarSubst m pu t] [Monad m] (fvarId : FVarId) : m NormFVarResult :=
  return normFVarImp (← getSubst) fvarId t

@[inline, inherit_doc normExprImp] def normExpr [MonadFVarSubst m pu t] [Monad m] (e : Expr) : m Expr :=
  return normExprImp (← getSubst) e t

@[inline, inherit_doc normArgImp] def normArg [MonadFVarSubst m pu t] [Monad m] (arg : Arg pu) : m (Arg pu) :=
  return normArgImp (← getSubst) arg t

@[inline, inherit_doc normLetValueImp] def normLetValue [MonadFVarSubst m pu t] [Monad m] (e : LetValue pu) : m (LetValue pu) :=
  return normLetValueImp (← getSubst) e t

@[inherit_doc normExprImp, inline]
def normExprCore (s : FVarSubst pu) (e : Expr) (translator : Bool) : Expr :=
  normExprImp s e translator

/--
Normalize the given arguments using the current substitution.
-/
def normArgs [MonadFVarSubst m pu t] [Monad m] (args : Array (Arg pu)) : m (Array (Arg pu)) :=
  return normArgsImp (← getSubst) args t

def mkFreshBinderName (binderName := `_x): CompilerM Name := do
  let declName := .num binderName (← get).nextIdx
  modify fun s => { s with nextIdx := s.nextIdx + 1 }
  return declName

def ensureNotAnonymous (binderName : Name) (baseName : Name) : CompilerM Name :=
  if binderName.isAnonymous then
    mkFreshBinderName baseName
  else
    return binderName

/-!
Helper functions for creating LCNF local declarations.
-/

def mkParam (binderName : Name) (type : Expr) (borrow : Bool) : CompilerM (Param pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_y
  let param := { fvarId, binderName, type, borrow }
  modifyLCtx fun lctx => lctx.addParam param
  return param

def mkLetDecl (binderName : Name) (type : Expr) (value : LetValue pu) : CompilerM (LetDecl pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_x
  let decl := { fvarId, binderName, type, value }
  modifyLCtx fun lctx => lctx.addLetDecl decl
  return decl

def mkFunDecl (binderName : Name) (type : Expr) (params : Array (Param pu)) (value : Code pu) : CompilerM (FunDecl pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_f
  let funDecl := ⟨fvarId, binderName, params, type, value⟩
  modifyLCtx fun lctx => lctx.addFunDecl funDecl
  return funDecl

def mkLetDeclErased : CompilerM (LetDecl pu) := do
  mkLetDecl (← mkFreshBinderName `_x) erasedExpr .erased

def mkReturnErased : CompilerM (Code pu) := do
  let auxDecl ← mkLetDeclErased
  return .let auxDecl (.return auxDecl.fvarId)

def Param.update (p : Param pu) (type : Expr) : CompilerM (Param pu) := do
  let p := { p with type }
  modifyLCtx fun lctx => lctx.addParam p
  return p

def Param.updateBorrow (p : Param pu) (borrow : Bool) : CompilerM (Param pu) := do
  if borrow = p.borrow then
    return p
  else
    let p := { p with borrow }
    modifyLCtx fun lctx => lctx.addParam p
    return p

def LetDecl.update (decl : LetDecl pu) (type : Expr) (value : LetValue pu) : CompilerM (LetDecl pu) := do
  let decl := { decl with type, value }
  modifyLCtx fun lctx => lctx.addLetDecl decl
  return decl

def LetDecl.updateValue (decl : LetDecl pu) (value : LetValue pu) : CompilerM (LetDecl pu) :=
  decl.update decl.type value

def FunDecl.update (decl : FunDecl pu) (type : Expr) (params : Array (Param pu)) (value : Code pu) : CompilerM (FunDecl pu) := do
  let decl := ⟨decl.fvarId, decl.binderName, params, type, value⟩
  modifyLCtx fun lctx => lctx.addFunDecl decl
  return decl

abbrev FunDecl.update' (decl : FunDecl pu) (type : Expr) (value : Code pu) : CompilerM (FunDecl pu) :=
  decl.update type decl.params value

abbrev FunDecl.updateValue (decl : FunDecl pu) (value : Code pu) : CompilerM (FunDecl pu) :=
  decl.update decl.type decl.params value

@[inline] def normParam [MonadLiftT CompilerM m] [Monad m] [MonadFVarSubst m pu t] (p : Param pu) : m (Param pu) := do
  p.update (← normExpr p.type)

def normParams [MonadLiftT CompilerM m] [Monad m] [MonadFVarSubst m pu t] (ps : Array (Param pu)) : m (Array (Param pu)) :=
  ps.mapMonoM normParam

def normLetDecl [MonadLiftT CompilerM m] [Monad m] [MonadFVarSubst m pu t] (decl : LetDecl pu) : m (LetDecl pu) := do
  decl.update (← normExpr decl.type) (← normLetValue decl.value)

abbrev NormalizerM (pu : Purity) (_translator : Bool) := ReaderT (FVarSubst pu) CompilerM

instance : MonadFVarSubst (NormalizerM pu t) pu t where
  getSubst := read

/--
If `result` is `.fvar fvarId`, then return `x fvarId`. Otherwise, it is `.erased`,
and method returns `let _x.i := .erased; return _x.i`.
-/
@[inline] def withNormFVarResult [MonadLiftT CompilerM m] [Monad m] (result : NormFVarResult) (x : FVarId → m (Code pu)) : m (Code pu) := do
  match result with
  | .fvar fvarId => x fvarId
  | .erased => mkReturnErased

mutual
  def normFunDeclImp (decl : FunDecl pu) : NormalizerM pu t (FunDecl pu) := do
    let type ← normExpr decl.type
    let params ← normParams decl.params
    let value ← normCodeImp decl.value
    decl.update type params value
  termination_by sizeOf decl

  def normCodeImp (code : Code pu) : NormalizerM pu t (Code pu) := do
    match code with
    | .letValues ps f args k _ => return .letValues (← normParams ps) f (← normArgs args) (← normCodeImp k)
    | .returnValues args _ => return .returnValues (← normArgs args)
    | .let decl k => return code.updateLet! (← normLetDecl decl) (← normCodeImp k)
    | .fun decl k _ | .jp decl k => return code.updateFun! (← normFunDeclImp decl) (← normCodeImp k)
    | .return fvarId => withNormFVarResult (← normFVar fvarId) fun fvarId => return code.updateReturn! fvarId
    | .jmp fvarId args => withNormFVarResult (← normFVar fvarId) fun fvarId => return code.updateJmp! fvarId (← normArgs args)
    | .unreach type => return code.updateUnreach! (← normExpr type)
    | .cases c =>
      let resultType ← normExpr c.resultType
      withNormFVarResult (← normFVar c.discr) fun discr => do
        let alts ← c.alts.mapMonoM fun alt =>
          match _h : alt with
          | .alt _ params k _ => return alt.updateAlt! (← normParams params) (← normCodeImp k)
          | .default k => return alt.updateCode (← normCodeImp k)
          | .ctorAlt _ k _ => return alt.updateCode (← normCodeImp k)
        return code.updateCases! resultType discr alts
    | .sset fvarId i offset y ty k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
      withNormFVarResult (← normFVar y) fun y => do
        return code.updateSset! fvarId i offset y (← normExpr ty) (← normCodeImp k)
    | .oset fvarId offset y k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
        let y ← normArg y
        return code.updateOset! fvarId offset y (← normCodeImp k)
    | .uset fvarId offset y k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
      withNormFVarResult (← normFVar y) fun y => do
        return code.updateUset! fvarId offset y (← normCodeImp k)
    | .setTag fvarId cidx k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
        return code.updateSetTag! fvarId cidx (← normCodeImp k)
    | .inc fvarId n check persistent k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
        return code.updateInc! fvarId n check persistent (← normCodeImp k)
    | .dec fvarId n check persistent objs? k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
        return code.updateDec! fvarId n check persistent objs? (← normCodeImp k)
    | .del fvarId k _ =>
      withNormFVarResult (← normFVar fvarId) fun fvarId => do
        return code.updateDel! fvarId (← normCodeImp k)
  termination_by sizeOf code
end

@[inline] def normFunDecl [MonadLiftT CompilerM m] [Monad m] [MonadFVarSubst m pu t] (decl : FunDecl pu) : m (FunDecl pu) := do
  normFunDeclImp (t := t) decl (← getSubst)

/-- Similar to `internalize`, but does not refresh `FVarId`s. -/
@[inline] def normCode [MonadLiftT CompilerM m] [Monad m] [MonadFVarSubst m pu t] (code : Code pu) : m (Code pu) := do
  normCodeImp (t := t) code (← getSubst)

def replaceExprFVars (e : Expr) (s : FVarSubst pu) (translator : Bool) : CompilerM Expr :=
  (normExpr e : NormalizerM pu translator Expr).run s

def replaceFVars (code : Code pu) (s : FVarSubst pu) (translator : Bool) : CompilerM (Code pu) :=
  (normCode code : NormalizerM pu translator (Code pu)).run s

def mkFreshJpName : CompilerM Name := do
  mkFreshBinderName `_jp

def mkAuxParam (type : Expr) (borrow := false) : CompilerM (Param pu) := do
  mkParam (← mkFreshBinderName `_y) type borrow

def getConfig : CompilerM ConfigOptions :=
  return (← read).config

def CompilerM.run (x : CompilerM α) (s : State) (phase : Phase := .base) (config : ConfigOptions := {}) :
    Except Exception α :=
  x { phase, config } |>.run' s

/--
Runs `x` as `Lean.Compiler.LCNF.CompilerM.run` does when called from `CoreM` inside of `CompilerM`:
with an empty local context and `nextIdx`, which are discarded afterwards, while the fields that
model the state of `CoreM` are shared.
-/
def CompilerM.runInCore (x : CompilerM α) (phase : Phase := .base) : CompilerM α := do
  let s ← get
  set { s with lctx := ({} : LCtx), nextIdx := 1 }
  let a ← withPhase phase x
  modify fun s' => { s' with lctx := s.lctx, nextIdx := s.nextIdx }
  return a

/--
An environment extension for local caching of key-value pairs, modelled as a list in the state of
`CompilerM`. As the original `PHashMap`-based extension, `find?` returns the value of the most
recent insertion of a key.
-/
structure CacheExtension (α β : Type) where
  getState : CompilerM.State → List (α × β)
  setState : CompilerM.State → List (α × β) → CompilerM.State

namespace CacheExtension

def insert [BEq α] (ext : CacheExtension α β) (a : α) (b : β) : CompilerM Unit := do
  modify fun s => ext.setState s ((a, b) :: ext.getState s)

def find? [BEq α] (ext : CacheExtension α β) (a : α) : CompilerM (Option β) := do
  return (ext.getState (← get)).lookup a

end CacheExtension

end Lean.Compiler.LCNF
