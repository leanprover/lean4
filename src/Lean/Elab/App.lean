/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Tactic.ElimInfo
public import Lean.Elab.Binders
public import Lean.Elab.RecAppSyntax
public import Lean.IdentifierSuggestion
import Lean.Elab.ErrorUtils
import Lean.Elab.DeprecatedArg
import Init.Omega
import Init.Data.List.MapIdx

public section

namespace Lean.Elab.Term
open Meta Internal.ErrorUtils

/--
Instructs the elaborator to elaborate applications of the given declaration without an expected
type. This may prevent the elaborator from incorrectly inferring implicit arguments.
-/
@[builtin_doc]
builtin_initialize elabWithoutExpectedTypeAttr : TagAttribute ←
  registerTagAttribute `elab_without_expected_type "mark that applications of the given declaration should be elaborated without the expected type"

def hasElabWithoutExpectedType (env : Environment) (declName : Name) : Bool :=
  elabWithoutExpectedTypeAttr.hasTag env declName

def throwInvalidNamedArg (namedArg : NamedArg) (fn? : Option Name) (validNames : Array Name) : TermElabM α := do
  let hint ← do
    if validNames.size > 0 then
      -- `namedArg.ref` is of the form: atomic ("(" >> ident >> " := ") >> withoutPosition termParser >> ")"
      let span? := namedArg.ref[1]
      if span?.getHeadInfo matches .original .. then
        MessageData.hint (forceList := true) "Perhaps you meant one of the following parameter names:" <|
          validNames.map fun name =>
            { suggestion := .string name.toString
              preInfo? := some s!"`{name.toString}`: "
              span?
              toCodeActionTitle? := some fun s => s!"Change argument name `{namedArg.name}` to `{s}`" }
      else
        let validNamesMsg := MessageData.orList <| validNames.map (m!"`{·}`") |>.toList
        pure <| MessageData.hint' m!"Perhaps you meant one of the following parameter names: {validNamesMsg}"
    else
      pure .nil
  let fnName := fn?.map (m!" `{.ofConstName ·}`") |>.getD .nil
  throwErrorAt namedArg.ref m!"Invalid argument name `{namedArg.name}` for function{fnName}" ++ hint

private def ensureArgType (f : Expr) (arg : Expr) (expectedType : Expr) : TermElabM Expr := do
  try
    ensureHasType expectedType arg none f
  catch
    | ex@(.error ..) =>
      if (← read).errToSorry then
        exceptionToSorry ex expectedType
      else
        throw ex
    | ex => throw ex

def mkProjUsingRec (eType : Expr) (idx : Nat) (e : Expr) : MetaM (Option Expr) := do
  let eType ← whnf (← instantiateMVars eType)
  let fn := eType.getAppFn'
  matchConstStructure fn (fun _ => pure none) fun structVal structLvls ctorVal => do
    if structVal.hasProjections then
      return none
    let recName := mkRecName structVal.name
    let numParams := structVal.numParams
    let ctorName := ctorVal.name
    go eType #[] structLvls numParams ctorName recName 0
where
  go (eType : Expr) (prevs : Array Expr) (structLvls : List Level) (numParams : Nat) (ctorName recName : Name) (i : Nat) : MetaM (Option Expr) := do
    let some ty ← mkType eType prevs structLvls numParams ctorName i | return none
    if i < idx then
      let some prev ← mkProj eType structLvls numParams ctorName recName i ty | return none
      let ty ← inferType prev
      withLetDecl `p ty prev fun p => do
        go eType (prevs.push p) structLvls numParams ctorName recName (i+1)
    else
      let some proj ← mkProj eType structLvls numParams ctorName recName i ty | return none
      mkLetFVars prevs proj

  mkProj (eType : Expr) (structLvls : List Level) (numParams : Nat) (ctorName recName : Name) (idx : Nat) (ty : Expr): MetaM (Option Expr) := do
    let rType := ty.instantiate1 e
    unless ← isProp rType do
      throwNamedError lean.projNonPropFromProp "Invalid projection: Cannot project a value of non-propositional \
        type{indentExpr rType}\nfrom the expression{indentExpr e}\nwhich has propositional type{indentExpr eType}"
    let motive := mkLambda `e .default eType ty
    let params := eType.getAppArgs
    let minor ← forallTelescope (← instantiateTypeLevelParams (← getConstVal ctorName) structLvls) fun xs _ => do
      return (← mkLambdaFVars xs[numParams:] xs[numParams + idx]!).replaceFVars xs[:numParams] params
    return mkAppN (.const recName structLvls) (params ++ #[motive, minor, e])

  mkType (eType : Expr) (prevs : Array Expr) (structLvls : List Level) (numParams : Nat) (ctorName : Name) (idx : Nat): MetaM (Option Expr) := do
    let structTypeArgs := eType.getAppArgs
    let mut ctorType ← inferAppType (.const ctorName structLvls) structTypeArgs[*...<numParams]
    for i in *...idx do
      ctorType ← whnf ctorType
      match ctorType with
      | .forallE _ _ body _ =>
        if body.hasLooseBVars then
          ctorType := body.instantiate1 <| prevs[i]!
        else
          ctorType := body
      | _ => return none
    ctorType ← whnf ctorType
    match ctorType with
    | .forallE _ d _ _ => kabstract d.consumeTypeAnnotations e
    | _                => return none

private def mkProjAndCheck (structName : Name) (idx : Nat) (e : Expr) : MetaM Expr := do
  let eType ← inferType e
  if (← isProp eType) then
    if let some fakeProj ← mkProjUsingRec eType idx e then
      trace[Elab.app.args] "projFromRec: {fakeProj}"
      return fakeProj
  let r := mkProj structName idx e
  return r

def synthesizeAppInstMVars (instMVars : Array MVarId) (app : Expr) : TermElabM Unit :=
  for mvarId in instMVars do
    unless (← synthesizeInstMVarCore mvarId) do
      registerSyntheticMVarWithCurrRef mvarId (.typeClass none)
      registerMVarErrorImplicitArgInfo mvarId (← getRef) app

/-- Return `some namedArg` if `namedArgs` contains an entry for `binderName`. -/
private def findNamedArg? (namedArgs : List NamedArg) (binderName : Name) : Option NamedArg :=
  namedArgs.find? fun namedArg => namedArg.name == binderName

/--
If the function being applied is a constant, search `namedArgs` for an argument whose name is
a deprecated alias of `binderName`. When `linter.deprecated.arg` is enabled (the default),
returns `some namedArg` after emitting a deprecation warning with a code action hint. When the
option is disabled, returns `none` (the old name falls through to the normal "invalid argument"
error). The returned `namedArg` retains its original (old) name.
-/
private def findDeprecatedBinderName? (namedArgs : List NamedArg) (f : Expr) (binderName : Name) :
    TermElabM (Option NamedArg) := do
  unless linter.deprecated.arg.get <| ← getOptions do return .none
  unless f.getAppFn.isConst do return none
  let declName := f.getAppFn.constName!
  let env ← getEnv
  for namedArg in namedArgs do
    if let some entry := findDeprecatedArg? env declName namedArg.name then
      if entry.newArg? == some binderName then
        let msg := formatDeprecatedArgMsg entry
        let span? := namedArg.ref[1]
        let hint ←
          if span?.getHeadInfo matches .original .. then
            MessageData.hint "Rename this argument:" #[{
              suggestion := .string entry.newArg?.get!.toString
              span?
              toCodeActionTitle? := some fun s =>
                s!"Rename argument `{entry.oldArg}` to `{s}`"
            }]
          else
            pure .nil
        logWarningAt namedArg.ref <| .tagged ``deprecatedArgExt msg ++ hint
        return some namedArg
  return none

/-- Erase entry for `binderName` from `namedArgs`. -/
def eraseNamedArg (namedArgs : List NamedArg) (binderName : Name) : List NamedArg :=
  namedArgs.filter (·.name != binderName)

/-- Return true if the given type contains `OptParam` or `AutoParams` -/
private def hasOptAutoParams (type : Expr) : MetaM Bool := do
  forallTelescopeReducing type fun xs _ =>
    xs.anyM fun x => do
      -- Fallbacks on implicit binders must not force eta-expansion: the parameter is inserted
      -- automatically anyway, and pinning it to its fallback would defeat unification.
      unless (← x.fvarId!.getBinderInfo).isExplicit do
        return false
      let xType ← inferType x
      return xType.isOptParam || xType.isAutoParam


/-! # Default application elaborator -/
namespace ElabAppArgs

structure Context where
  /--
   `true` if `..` was used
  -/
  ellipsis      : Bool  --
  /--
   `true` if `@` modifier was used
  -/
  explicit      : Bool
  /--
    If the result type of an application is the `outParam` of some local instance, then special support may be needed
    because type class resolution interacts poorly with coercions in this kind of situation.
    This flag enables the special support.

    The idea is quite simple, if the result type is the `outParam` of some local instance, we simply
    execute `synthesizeSyntheticMVarsUsingDefault`. We added this feature to make sure examples as follows
    are correctly elaborated.
    ```lean
    class GetElem (Cont : Type u) (Idx : Type v) (Elem : outParam (Type w)) where
      getElem (xs : Cont) (i : Idx) : Elem

    export GetElem (getElem)

    instance : GetElem (Array α) Nat α where
      getElem xs i := xs.get ⟨i, sorry⟩

    opaque f : Option Bool → Bool
    opaque g : Bool → Bool

    def bad (xs : Array Bool) : Bool :=
      let x := getElem xs 0
      f x && g x
    ```
    Without the special support, Lean fails at `g x` saying `x` has type `Option Bool` but is expected to have type `Bool`.
    From the user's point of view this is a bug, since `let x := getElem xs 0` clearly constrains `x` to be `Bool`, but
    we only obtain this information after we apply the `OfNat` default instance for `0`.

    Before converging to this solution, we have tried to create a "coercion placeholder" when `resultIsOutParamSupport = true`,
    but it did not work well in practice. For example, it failed in the example above.
  -/
  resultIsOutParamSupport : Bool
  /-- Cached from `NamedArg.numImplicitParams`. This is the prefix of parameters whose explicitness
  should be overridden to become implicit. -/
  numImplicitParams : Nat

/-- Auxiliary structure for elaborating the application `f args namedArgs`. -/
structure State where
  /-- The elaborated application so far, with applied arguments. -/
  f                    : Expr
  /-- The type of `f` once loose bvars are instantiated with `fArgs`, reduced to WHNF if it is a forall
  after `fTypeIsForall` is called. -/
  fType                : Expr
  /-- Elaborated arguments. -/
  fArgs                : Array Expr := #[]
  /-- Remaining positional arguments to be elaborated. -/
  args                 : List Arg
  /-- Remaining named arguments to be elaborated. -/
  namedArgs            : List NamedArg
  expectedType?        : Option Expr
  /--
    When named arguments are provided and explicit arguments occurring before them are missing,
    the elaborator eta-expands the declaration. For example,
    ```
    def f (x y : Nat) := x + y
    #check f (y := 5)
    -- fun x => f x 5
    ```
    `etaArgs` stores the fresh free variables for implementing the eta-expansion.
    Each pair records the name to use for the binding and the fvar for the argument.

    When `..` is used, eta-expansion is disabled, and missing arguments are treated as `_`.
    When there are named arguments that depend on a missing argument, the missing arguments
    are treated as `_` as well.
  -/
  etaArgs              : Array (Name × Expr)   := #[]
  /-- Metavariables that we need to set the error context using the application being built. -/
  toSetErrorCtx        : Array MVarId := #[]
  /-- Metavariables for the instance implicit arguments that have already been processed but not yet synthesized.. -/
  instMVars            : Array MVarId := #[]
  /--
    The following field is used to implement the `propagateExpectedType` heuristic.
    It is set to `true` true when `expectedType` still has to be propagated.
  -/
  propagateExpected    : Bool
  /--
    If the result type may be the `outParam` of some local instance.
    See comment at `Context.resultIsOutParamSupport`
   -/
  resultTypeOutParam?  : Option MVarId := none
  /-- Valid named arguments found while traversing the function's type. -/
  foundNamedArgs : Array Name := #[]

/-- The index of the parameter currently being worked on -/
@[inline] private def State.paramIdx (s : State) : Nat := s.fArgs.size

/-- Gets `s.fType` with all loose bvars instantiated. -/
@[inline] private def State.getFType (s : State) : Expr :=
  s.fType.instantiateBetaRevRange 0 s.fArgs.size s.fArgs

abbrev M := ReaderT Context (StateRefT State TermElabM)

/--
Returns `true` if `fType` is a function type, possibly after applying `whnf` and updating `fType` if necessary.
It does not modify `fType` if it doesn't reduce to a function type, except to instantiate bvars.
Guarantees that the domain of the function type has no loose bvars.
-/
private def fTypeIsForall : M Bool := do
  let s ← get
  if let Expr.forallE n d b bi := s.fType then
    -- Ensure the domain is instantiated, to ensure validity of `getParamType`
    if d.hasLooseBVars then
      let d := d.instantiateBetaRevRange 0 s.fArgs.size s.fArgs
      set { s with fType := Expr.forallE n d b bi }
    return true
  else
    let fType ← whnfForall s.getFType
    set { s with fType }
    return fType.isForall

/--
Returns the current parameter's name.
Only valid if `fTypeIsForall` has returned `true`.
-/
@[inline] private def getParamName : M Name := return (← get).fType.bindingName!

/--
Returns the current parameter's type.
Only valid if `fTypeIsForall` has returned `true`.
-/
@[inline] private def getParamType : M Expr := return (← get).fType.bindingDomain!

/--
Returns the current parameter's binder info.
Only valid if `fTypeIsForall` has returned `true`.
-/
@[inline] private def getParamInfo : M BinderInfo := return (← get).fType.bindingInfo!

/--
Returns the expected type to use for the argument for the current parameter.
Only valid if `fTypeIsForall` has returned `true`.
-/
@[inline] private def getArgExpectedType : M Expr := return (← getParamType).consumeTypeAnnotations

/--
Returns `fType` with loose bvars instantiated.
Like `State.getFType` but caches the result.
-/
private def getFType : M Expr := do
  modify fun s => { s with fType := s.getFType }
  return (← get).fType

/--
Returns `fType` with loose bvars instantiated and metavariables instantiated.
Caches the result.
-/
private def getFType' : M Expr := do
  let fType ← getFType >>= instantiateMVars
  modify fun s => { s with fType }
  return (← get).fType

/-- Returns `true` if there are positional or named arguments to be processed. -/
private def hasArgsToProcess : M Bool := do
  let s ← get
  return !s.args.isEmpty || !s.namedArgs.isEmpty

/--
Returns the argument syntax if the next positional argument is of the form `_`.
-/
private def nextArgHole? : M (Option Syntax) := do
  match (← get).args with
  | Arg.stx stx@(Syntax.node _ ``Lean.Parser.Term.hole _) :: _ => pure stx
  | _ => pure none

/-- Remove named argument with name `binderName` from `namedArgs`. -/
def eraseNamedArg (binderName : Name) : M Unit :=
  modify fun s => { s with namedArgs := Term.eraseNamedArg s.namedArgs binderName }

/-- Record a valid named argument for the function. -/
private def pushFoundNamedArg (name : Name) : M Unit := do
  modify fun s => { s with foundNamedArgs := s.foundNamedArgs.push name }

/-- Get the function's named arguments (which were found during elaboration). -/
private def getFoundNamedArgs : M (Array Name) :=
  return (← get).foundNamedArgs

/--
Returns a named argument that depends on the next argument, otherwise `none`.
-/
private def findNamedArgDependsOn? (fType : Expr) (namedArgs : List NamedArg) : MetaM (Option NamedArg) := do
  if fType.isArrow then
    return none
  else
    forallTelescopeReducing fType fun xs _ => do
      let curr := xs[0]!
      let mut namedArgs := namedArgs
      for h : i in 1...xs.size do
        let xDecl ← xs[i].fvarId!.getDecl
        if let some arg := namedArgs.find? fun arg => arg.name == xDecl.userName then
          /- Remark: a default value at `optParam` does not count as a dependency -/
          if (← exprDependsOn xDecl.type.cleanupAnnotations curr.fvarId!) then
            return arg
          -- Erase, since `xDecl.userName` can be repeated, and we can otherwise get false dependencies
          namedArgs := Term.eraseNamedArg namedArgs xDecl.userName
      return none

/--
Returns a named argument that depends on the next argument, otherwise `none`.
-/
private def findNamedArgDependsOnCurrent? : M (Option NamedArg) := do
  if (← get).namedArgs.isEmpty then
    return none
  else if (← get).fType.isArrow then
    return none
  else
    findNamedArgDependsOn? (← getFType) (← get).namedArgs

/--
  Try to synthesize metavariables are `instMVars` using type class resolution.
  The ones that cannot be synthesized yet stay in the `instMVars` list.
  Remark: we use this method
    - before trying to apply coercions to function,
    - before unifying the expected type.
-/
def trySynthesizeAppInstMVars : M Unit := do
  let instMVars ← (← get).instMVars.filterM fun instMVar => do
    unless (← instantiateMVars (← inferType (.mvar instMVar))).isMVar do try
      if (← synthesizeInstMVarCore instMVar) then
        return false
      catch _ => pure ()
    return true
  modify ({ · with instMVars })

/--
  Try to synthesize metavariables are `instMVars` using type class resolution.
  The ones that cannot be synthesized yet are registered.
-/
def synthesizeAppInstMVars : M Unit := do
  Term.synthesizeAppInstMVars (← get).instMVars (← get).f
  modify ({ · with instMVars := #[] })

/-- fType may become a forallE after we synthesize pending metavariables. -/
private def synthesizePendingAndNormalizeFunType : M Unit := do
  trySynthesizeAppInstMVars
  synthesizeSyntheticMVars
  unless ← fTypeIsForall do
    let s ← get
    if let some f ← coerceToFunction? s.f then
      let fType ← inferType f
      modify fun s => { s with f, fType }
    else
      for namedArg in s.namedArgs do
        let f := s.f.getAppFn
        if f.isConst then
          let env ← getEnv
          if linter.deprecated.arg.get (← getOptions) then
            if let some entry := findDeprecatedArg? env f.constName! namedArg.name then
              if entry.newArg?.isNone then
                let msg := formatDeprecatedArgMsg entry
                let hint ←
                  if namedArg.ref.getHeadInfo matches .original .. then
                    MessageData.hint "Delete this argument:" #[{
                      suggestion := .string ""
                      span? := namedArg.ref
                      toCodeActionTitle? := some fun _ =>
                        s!"Delete deprecated argument `{entry.oldArg}`"
                    }]
                  else
                    pure .nil
                throwErrorAt namedArg.ref (msg ++ hint)
        let validNames ← getFoundNamedArgs
        let fnName? := if f.isConst then some f.constName! else none
        throwInvalidNamedArg namedArg fnName? validNames
      -- Help users see if this is actually due to an indentation mismatch/other parsing mishaps:
      let extra := if let some (arg : Arg) := s.args[0]? then
        .note m!"Expected a function because this term is being applied to the argument\
          {indentD <| toMessageData arg}"
      else .nil
      throwError "Function expected at{indentExpr s.f}\nbut this term has type{indentExpr (← inferType s.f)}\
        {extra}\
        {← hintAutoImplicitFailure s.f}"

/-- Add the given metavariable to the collection of metavariables associated with instance-implicit arguments. -/
private def addInstMVar (mvarId : MVarId) : M Unit :=
  modify fun s => { s with instMVars := s.instMVars.push mvarId }

/--
  Add a new argument to the result. That is, `f := f arg`, update `fType`.
  This method assumes `fType` is a function type. -/
private def addNewArg (argName : Name) (arg : Expr) : M Unit := do
  let s ← get
  trace[Elab.app.args] "arg {s.paramIdx+1}{if argName.hasMacroScopes then m!"" else m!" ({argName})"}: {arg}"
  modify fun s => { s with
    f := mkApp s.f arg,
    fArgs := s.fArgs.push arg,
    fType := s.fType.bindingBody! }
  if arg.isMVar then
    registerMVarArgName arg.mvarId! argName

/--
  Elaborate the given `Arg` and add it to the result. See `addNewArg`.
  Recall that, `Arg` may be wrapping an already elaborated `Expr`. -/
private def elabAndAddNewArg (argName : Name) (arg : Arg) : M Unit := do
  let s ← get
  let expectedType ← getArgExpectedType
  match arg with
  | Arg.expr val =>
    let arg ← ensureArgType s.f val expectedType
    addNewArg argName arg
  | Arg.stx stx  =>
    let val ← elabTerm stx expectedType
    let arg ← withRef stx <| ensureArgType s.f val expectedType
    addNewArg argName arg

/--
Auxiliary function for computing the resulting type of a function application.
Simulates `ElabAppArgs.main` without elaborating anything.
-/
private partial def getResultingTypeCore? (explicit ellipsis : Bool) (numImplicitParams : Nat)
    (paramIdx : Nat) (numArgs : Nat) (namedArgs : List NamedArg) (fType : Expr) : TermElabM (Option Expr) := do
  trace[Elab.app.propagateExpectedType] "numArgs: {numArgs}, namedArgs.length: {namedArgs.length}"
  trace[Elab.app.propagateExpectedType] "fType: {fType}"
  main' paramIdx numArgs namedArgs fType
where
  main' (paramIdx : Nat) (numArgs : Nat) (namedArgs : List NamedArg) (fType : Expr) : TermElabM (Option Expr) := do
    -- Note that we want to return an `fType` that's *not* in WHNF, so we keep the original `fType`
    -- and compute a separate `fType'`.
    let fType' ← if fType.isForall || fType.hasLooseBVars then pure fType else whnfForall fType
    if let .forallE binderName paramType fTypeBody bi := fType' then
      match Term.findNamedArg? namedArgs binderName with
      | some _ => main' (paramIdx + 1) numArgs (Term.eraseNamedArg namedArgs binderName) fTypeBody
      | none =>
        let processImplicit' (_ : Unit) := main' (paramIdx + 1) numArgs namedArgs fTypeBody
        if !explicit && bi.isStrictImplicit && numArgs == 0 && namedArgs.isEmpty then
          finalize' fType
        else if !explicit && !bi.isExplicit then
          processImplicit' ()
        else if paramIdx < numImplicitParams then -- Simulates `processExplicitArg` from this point onward
          processImplicit' ()
        else if numArgs > 0 then
          main' (paramIdx + 1) (numArgs - 1) namedArgs fTypeBody
        else if ellipsis || !explicit && (paramType.isAutoParam || paramType.isOptParam) then
          processImplicit' ()
        else if fType'.hasLooseBVars then
          trace[Elab.app.propagateExpectedType] "propogation postponed, resulting type depends on arguments that have not yet been elaborated: {fType'}"
          return none
        else if !namedArgs.isEmpty then
          if (← findNamedArgDependsOn? fType' namedArgs).isSome then
            processImplicit' ()
          else
            trace[Elab.app.propagateExpectedType] "propogation postponed, there are still named arguments, and need to use eta arguments"
            return none
        else if !explicit then
          if (← hasOptAutoParams fType') then
            trace[Elab.app.propagateExpectedType] "propagation postponed, resulting type has opt-params or auto-params: {fType'}"
            return none
          else
            finalize' fType
        else
          finalize' fType
    else if numArgs > 0 || !namedArgs.isEmpty then
      trace[Elab.app.propagateExpectedType] "propogation postponed, currently more arguments than parameters"
      return none
    else
      finalize' fType
  finalize' (fType : Expr) : MetaM (Option Expr) := do
    if fType.hasLooseBVars then
      trace[Elab.app.propagateExpectedType] "propagation postponed, resulting type depends on arguments that have not yet been elaborated: {fType}"
      return none
    else
      return fType

/--
Auxiliary function for `propagateExpectedType`. Returns the inferred type of the function
application, if enough information is currently known.
-/
private partial def getResultingType? : M (Option Expr) := do
  withTraceNode `Elab.app.propagateExpectedType
      (fun
        | .ok resultingType => return m!"resulting type: {resultingType}"
        | .error ex => return m!"resulting type failed: {ex.toMessageData}") do
    let fType ← getFType'
    getResultingTypeCore? (← read).explicit (← read).ellipsis (← read).numImplicitParams
      (← get).paramIdx (← get).args.length (← get).namedArgs fType

private def shouldPropagateExpectedTypeFor (nextArg : Arg) : Bool :=
  match nextArg with
  | .expr _  => false -- it has already been elaborated
  | .stx stx =>
    -- TODO: make this configurable?
    stx.getKind != ``Lean.Parser.Term.hole &&
    stx.getKind != ``Lean.Parser.Term.syntheticHole &&
    stx.getKind != ``Lean.Parser.Term.byTactic

/--
  Auxiliary method for propagating the expected type. We call it as soon as we find the first explicit
  argument. The goal is to propagate the expected type in applications of functions such as
  ```lean
  Add.add {α : Type u} : α → α → α
  List.cons {α : Type u} : α → List α → List α
  ```
  This is particularly useful when there applicable coercions. For example,
  assume we have a coercion from `Nat` to `Int`, and we have
  `(x : Nat)` and the expected type is `List Int`. Then, if we don't use this function,
  the elaborator will fail to elaborate
  ```
  List.cons x []
  ```
  First, the elaborator creates a new metavariable `?α` for the implicit argument `{α : Type u}`.
  Then, when it processes `x`, it assigns `?α := Nat`, and then obtains the
  resultant type `List Nat` which is **not** definitionally equal to `List Int`.
  We solve the problem by executing this method before we elaborate the first explicit argument (`x` in this example).
  This method infers that the resultant type is `List ?α` and unifies it with `List Int`.
  Then, when we elaborate `x`, the elaborate realizes the coercion from `Nat` to `Int` must be used, and the
  term
  ```
  @List.cons Int (coe x) (@List.nil Int)
  ```
  is produced.

  The method will do nothing if
  1- The resultant type depends on the remaining arguments (i.e., `!eTypeBody.hasLooseBVars`).
  2- The resultant type contains optional/auto params.

  We have considered adding the following extra conditions
    a) The resultant type does not contain any type metavariable.
    b) The resultant type contains a non-type metavariable.

  These two conditions would restrict the method to simple functions that are "morally" in
  the Hindley&Milner fragment.
  If users need to disable expected type propagation, we can add an attribute `[elab_without_expected_type]`.
-/
private def propagateExpectedType (arg : Arg) : M Unit := do
  if shouldPropagateExpectedTypeFor arg then
    let s ← get
    -- TODO: handle s.etaArgs.size > 0
    unless !s.etaArgs.isEmpty || !s.propagateExpected do
      match s.expectedType? with
      | none              => pure ()
      | some expectedType =>
        /- We don't propagate `Prop` because we often use `Prop` as a more general "Bool" (e.g., `if-then-else`).
           If we propagate `expectedType == Prop` in the following examples, the elaborator would fail
           ```
           def f1 (s : Nat × Bool) : Bool := if s.2 then false else true

           def f2 (s : List Bool) : Bool := if s.head! then false else true

           def f3 (s : List Bool) : Bool := if List.head! (s.map not) then false else true
           ```
           They would all fail for the same reason. So, let's focus on the first one.
           We would elaborate `s.2` with `expectedType == Prop`.
           Before we elaborate `s`, this method would be invoked, and `fType` is `?α × ?β → ?β` and after
           propagation we would have `?α × Prop → Prop`. Then, when we would try to elaborate `s`, and
           get a type error because `?α × Prop` cannot be unified with `Nat × Bool`.
           Most users would have a hard time trying to understand why these examples failed.

           Here is a possible alternative workaround. We give up the idea of using `Prop` at `if-then-else`.
           Drawback: users use `if-then-else` with conditions that are not Decidable.
           So, users would have to embrace `propDecidable` and `choice`.
           This may not be that bad since the developers and users don't seem to care about constructivism.

           We currently use a different workaround, we just don't propagate the expected type when it is `Prop`. -/
        let expectedType ← instantiateMVars expectedType
        if expectedType.isProp then
          modify fun s => { s with propagateExpected := false }
          trace[Elab.app.propagateExpectedType] "expected type is Prop, propagation disabled"
        else if let some fTypeBody ← getResultingType? then
          trySynthesizeAppInstMVars
          discard <| withTraceNodeBefore `Elab.app.propagateExpectedType (fun _ => return m!"{expectedType} =?= {fTypeBody}") do
            if (← isDefEq expectedType fTypeBody) then
              /- Note that we only set `propagateExpected := false` when propagation has succeeded. -/
              modify fun s => { s with propagateExpected := false }
              trace[Elab.app.propagateExpectedType] "propagated: {expectedType} =?= {fTypeBody}"
              return true
            else
              trace[Elab.app.propagateExpectedType] "propagation pending, unification of expected type and resulting type failed"
              return false

/-- This method executes after all application arguments have been processed. -/
private def finalize : M Expr := do
  withTraceNode `Elab.app.finalize (fun
      | .ok e => return m!"{e} : {← inferType e}"
      | .error ex => return m!"error finalizing{indentD (← get).f}\n{ex.toMessageData}") do
    let s ← get
    let mut e := s.f
    trace[Elab.app.finalize] "initial: {e}"
    let ref ← getRef
    -- Register the error context of implicits
    for mvarId in s.toSetErrorCtx do
      registerMVarErrorImplicitArgInfo mvarId ref e
    unless s.etaArgs.isEmpty do
      e ← mkLambdaFVars (s.etaArgs.map (·.2)) e
      e := e.updateBinderNames (s.etaArgs.map (some <| ·.1)).toList
      trace[Elab.app.finalize] "after etaArgs, {e}"
    /-
      Remark: we should not use `s.fType` as `eType` even when
      `s.etaArgs.isEmpty`. Reason: it may have been unfolded.
    -/
    let eType ← inferType e
    /- Recall that `resultTypeOutParam? = some mvarId` if the function result type is the output parameter
      of a local instance. The value of this parameter may be inferable using other arguments. For example,
      suppose we have
      ```lean
      def add_one {X} [Trait X] [One (Trait.R X)] [HAdd X (Trait.R X) X] (x : X) : X := x + (One.one : (Trait.R X))
      ```
      from test `948.lean`. There are multiple ways to infer `X`, and we don't want to mark it as `syntheticOpaque`.
    -/
    if let some outParamMVarId := s.resultTypeOutParam? then
      synthesizeAppInstMVars
      /- If `eType != mkMVar outParamMVarId`, then the
        function is partially applied, and we do not apply default instances. -/
      if !(← outParamMVarId.isAssigned) && eType.isMVar && eType.mvarId! == outParamMVarId then
        synthesizeSyntheticMVarsUsingDefault
        return e
      else
        return e
    if let some expectedType := s.expectedType? then
      trySynthesizeAppInstMVars
      -- Try to propagate expected type. Ignore if types are not definitionally equal, caller must handle it.
      discard <| withTraceNodeBefore `Elab.app.finalize (fun _ => return m!"propagating expected type: {expectedType} =?= {eType}") do
        if (← isDefEq expectedType eType) then
          trace[Elab.app.finalize] "propagated: {expectedType} =?= {eType}"
          return true
        else
          return false
    synthesizeAppInstMVars
    return e

/--
  Return `true` if the next argument to be processed is the outparam of a local instance, and it the result type
  of the function.

  For example, suppose we have the class
  ```lean
  class Get (Cont : Type u) (Idx : Type v) (Elem : outParam (Type w)) where
    get (xs : Cont) (i : Idx) : Elem
  ```
  And the current value of `fType` is
  ```
  {Cont : Type u_1} → {Idx : Type u_2} → {Elem : Type u_3} → [self : Get Cont Idx Elem] → Cont → Idx → Elem
  ```
  then the result returned by this method is `false` since `Cont` is not the output param of any local instance.
  Now assume `fType` is
  ```
  {Elem : Type u_3} → [self : Get Cont Idx Elem] → Cont → Idx → Elem
  ```
  then, the method returns `true` because `Elem` is an output parameter for the local instance `[self : Get Cont Idx Elem]`.

  Remark: if `resultIsOutParamSupport` is `false`, this method returns `false`.
-/
private partial def isNextOutParamOfLocalInstanceAndResult : M Bool := do
  unless (← read).resultIsOutParamSupport && (← get).resultTypeOutParam?.isNone do
    return false
  let type := (← get).fType.bindingBody!
  unless isResultType type 0 do
    return false
  if hasLocalInstanceWithOutParams (← getEnv) type then
    let x := mkFVar (← mkFreshFVarId)
    isOutParamOfLocalInstance x (type.instantiate1 x)
  else
    return false
where
  isResultType (type : Expr) (i : Nat) : Bool :=
    match type with
    | .forallE _ _ b _ => isResultType b (i + 1)
    | .bvar idx        => idx == i
    | _                => false

  /-- (quick filter) Return true if `type` contains a binder `[C ...]` where `C` is a class containing outparams. -/
  hasLocalInstanceWithOutParams (env : Environment) (type : Expr) : Bool := Id.run do
    let .forallE _ d b bi := type | return false
    if bi.isInstImplicit then
      if let .const declName .. := d.getAppFn then
        if hasOutParams env declName then
          return true
    hasLocalInstanceWithOutParams env b

  isOutParamOfLocalInstance (x : Expr) (type : Expr) : MetaM Bool := do
    let .forallE _ d b bi := type | return false
    if bi.isInstImplicit then
      if let c@(.const declName ..) := d.getAppFn then
        if hasOutParams (← getEnv) declName then
          let cType ← inferType c
          if (← isOutParamOf x 0 d.getAppArgs cType) then
            return true
    isOutParamOfLocalInstance x b

  isOutParamOf (x : Expr) (i : Nat) (args : Array Expr) (cType : Expr) : MetaM Bool := do
    if h : i < args.size then
      match (← whnf cType) with
      | .forallE _ d b _ =>
        if args[i] == x && d.isOutParam then
          return true
        isOutParamOf x (i+1) args b
      | _ => return false
    else
      return false

/--
Builds the `by ..` block for the `autoParam` tactic `tactic` of parameter `argName`.
-/
private def mkAutoParamTacticBlock (argName : Name) (tactic : Expr) : M Syntax := do
  let .const tacticDecl _ := tactic
    | throwError "Internal error when elaborating function application: autoParam `{argName}` is not a constant"
  match evalSyntaxConstant (← getEnv) (← getOptions) tacticDecl with
  | .error err => throwError err
  | .ok tacticSyntax =>
    let tacticBlock ← `(by $(⟨tacticSyntax⟩))
    /-
    We insert position information from the current ref into `stx` everywhere, simulating this being
    a tactic script inserted by the user, which ensures error messages and logging will always be attributed
    to this application rather than sometimes being placed at position (1,0) in the file.
    Placing position information on `by` syntax alone is not sufficient since incrementality
    (in particular, `Lean.Elab.Term.withReuseContext`) controls the ref to avoid leakage of outside data.
    Note that `tacticSyntax` contains no position information itself, since it is erased by `Lean.Elab.Term.quoteAutoTactic`.
    -/
    let info := (← getRef).getHeadInfo.nonCanonicalSynthetic
    return tacticBlock.raw.rewriteBottomUp (·.setInfo info)

mutual
  /--
  Create a fresh local variable with the current binder name and argument type, add it to `etaArgs` and `f`,
  and then execute the main loop.
  -/
  private partial def addEtaArg (argName : Name) : M Expr := do
    let type ← getArgExpectedType
    -- Use a fresh name to ensure that the remaining arguments can't capture this parameter's name.
    withLocalDeclD (← Core.mkFreshUserName argName) type fun x => do
      modify fun s => { s with etaArgs := s.etaArgs.push (argName, x) }
      addNewArg argName x
      main

  /--
  Create a fresh metavariable for the implicit argument, add it to `f`, and then execute the main loop.
  -/
  private partial def addImplicitArg (argName : Name) : M Expr := do
    let argType ← getArgExpectedType
    let arg ← if (← isNextOutParamOfLocalInstanceAndResult) then
      let arg ← mkFreshExprMVar argType
      /- When the result type is an output parameter, we don't want to propagate the expected type.
         So, we just mark `propagateExpected := false` to disable it.
         At `finalize`, we check whether `arg` is still unassigned, if it is, we apply default instances,
         and try to synthesize pending mvars. -/
      modify fun s => { s with resultTypeOutParam? := some arg.mvarId!, propagateExpected := false }
      trace[Elab.app.propagateExpectedType] "result type is an output parameter, propagation disabled"
      pure arg
    else
      mkFreshExprMVar argType
    modify fun s => { s with toSetErrorCtx := s.toSetErrorCtx.push arg.mvarId! }
    /-
    An `optParam`/`autoParam` on an implicit binder is only a fallback: `arg` is a regular
    metavariable that unification may assign, and the default value or tactic is used only if it is
    still unassigned once everything else has been synthesized.
    Ellipsis suppresses fallbacks, just as it does for explicit binders.
    -/
    unless (← read).ellipsis do
      let paramType ← getParamType
      if let some defVal := paramType.getOptParamDefault? then
        registerSyntheticMVarWithCurrRef arg.mvarId! (.defaultValue defVal argName)
      else if let some tactic := paramType.getAutoParamTactic? then
        let tacticBlock ← mkAutoParamTacticBlock argName tactic
        registerTacticMVar arg.mvarId! tacticBlock (.autoParam argName)
        -- See the note in `processExplicitArg` about `addTermInfo'`.
        addTermInfo' tacticBlock arg
    addNewArg argName arg
    main

  /--
  Process a `fType` of the form `(x : A) → B x`.
  This method assume `fType` is a function type.
  -/
  private partial def processExplicitArg (argName : Name) : M Expr := do
    if (← get).paramIdx < (← read).numImplicitParams then
      /-
      We treat the explicit argument `argName` as implicit if
      it's among the first `numImplicitParams` parameters.
      The motivation for this is class projections (issue #1851).
      In some cases, class projections can have explicit parameters. For example, in
      ```
      class Approx {α : Type} (a : α) (X : Type) : Type where
        val : X
      ```
      the type of `Approx.val` is `{α : Type} → (a : α) → {X : Type} → [self : Approx a X] → X`.
      Note that the parameter `a` is explicit since there is no way to infer it from the expected
      type or from the types of other explicit parameters.
      Being a parameter of the class, `a` is determined by the type of `self`.

      Consider
      ```
      variable {α β X Y : Type} {f' : α → β} {x' : α} [f : Approx f' (X → Y)]
      ```
      Recall that `f.val` is, to first approximation, sugar for `Approx.val (self := f)`.
      Without further refinement, this would expand to `fun f'' : α → β => Approx.val f'' f`,
      which is a type error, since `f''` must be defeq to `f'`.
      Furthermore, with projection notation, users expect all structure parameters
      to be uniformly implicit; after all, they are determined by `self`.
      To handle this, the `(self := f)` named argument is annotated with the `suppressDeps` flag.
      This causes the `a` parameter to become implicit, and `f.val` instead expands to `Approx.val f' f`.

      This feature previously was enabled for *all* explicit arguments, which confused users
      and was frequently reported as a bug (issue #1867).
      Now it is only enabled for the `self` argument in structure projections.

      We used to do this only when `(← get).args` was empty,
      but it created an asymmetry because `f.val` worked as expected,
      yet one would have to write `f.val _ x` when there are further arguments.
      -/
      return (← addImplicitArg argName)
    match (← get).args with
    | arg::args =>
      propagateExpectedType arg
      modify fun s => { s with args }
      elabAndAddNewArg argName arg
      main
    | _ =>
      if (← read).ellipsis && (← readThe Term.Context).inPattern then
        /-
        In patterns, ellipsis should always be an implicit argument, even if it is an optparam or autoparam.
        This prevents examples such as the one in #4555 from failing:
        ```lean
        match e with
        | .internal .. => sorry
        | .error .. => sorry
        ```
        The `internal` has an optparam (`| internal (id : InternalExceptionId) (extra : KVMap := {})`).

        We may consider having ellipsis suppress optparams and autoparams in general.
        We avoid doing so for now since it's possible to opt-out of them (for example with `.internal (extra := _) ..`)
        but it's not possible to opt-in.
        -/
        return ← addImplicitArg argName
      let paramType ← getParamType
      match (← read).explicit, paramType.getOptParamDefault?, paramType.getAutoParamTactic? with
      | false, some defVal, _  => addNewArg argName defVal; main
      | false, _, some tactic =>
        let tacticBlock ← mkAutoParamTacticBlock argName tactic
        let mvar ← mkTacticMVar (← getArgExpectedType) tacticBlock (.autoParam argName)
        -- Note(kmill): We are adding terminfo to simulate a previous implementation that elaborated `tacticBlock`.
        -- We should look into removing this since terminfo for synthetic syntax is suspect,
        -- but we noted it was necessary to preserve the behavior of the unused variable linter.
        addTermInfo' tacticBlock mvar
        addNewArg argName mvar
        main
      | _, _, _ =>
        if (← read).ellipsis then
          addImplicitArg argName
        else if !(← get).namedArgs.isEmpty then
          if let some depNamedArg ← findNamedArgDependsOnCurrent? then
            /-
            Dependencies of named arguments cannot be turned into eta arguments
            since they are determined by the named arguments.
            Instead we can turn them into implicit arguments.
            -/
            trace[Elab.app.args] "named arg `{depNamedArg.name}` depends on this one, adding implicit"
            addImplicitArg argName
          else
            trace[Elab.app.args] "using eta arg since there are still named arguments"
            addEtaArg argName
        else if !(← read).explicit then
          if (← hasOptAutoParams (← getFType)) then
            trace[Elab.app.args] "using eta arg since there are still optParams or autoParams"
            addEtaArg argName
          else
            finalize
        else
          finalize

  /--
    Process a `fType` of the form `{x : A} → B x`.
    This method assume `fType` is a function type -/
  private partial def processImplicitArg (argName : Name) : M Expr := do
    if (← read).explicit then
      processExplicitArg argName
    else
      addImplicitArg argName

  /--
    Process a `fType` of the form `{{x : A}} → B x`.
    This method assume `fType` is a function type -/
  private partial def processStrictImplicitArg (argName : Name) : M Expr := do
    if (← read).explicit then
      processExplicitArg argName
    else if (← hasArgsToProcess) then
      addImplicitArg argName
    else
      finalize

  /--
  Process a `fType` of the form `[x : A] → B x`.
  This method assume `fType` is a function type.
  -/
  private partial def processInstImplicitArg (argName : Name) : M Expr := do
    if (← read).explicit then
      if let some stx ← nextArgHole? then
        -- We still use typeclass resolution for `_` arguments.
        -- This behavior can be suppressed with `(_)`.
        let ty ← getArgExpectedType
        let arg ← mkInstMVar ty
        addTermInfo' stx arg ty
        modify fun s => { s with args := s.args.tail! }
        main
      else
        processExplicitArg argName
    else
      discard <| mkInstMVar (← getArgExpectedType)
      main
  where
    mkInstMVar (ty : Expr) : M Expr := do
      let arg ← mkFreshExprMVar ty MetavarKind.synthetic
      addInstMVar arg.mvarId!
      addNewArg argName arg
      return arg

  /-- Elaborate function application arguments. -/
  partial def main : M Expr := do
    if (← fTypeIsForall) then
      let binderName ← getParamName
      let s ← get
      let namedArg? ← match findNamedArg? s.namedArgs binderName with
        | some namedArg => pure (some namedArg)
        | none => findDeprecatedBinderName? s.namedArgs s.f binderName
      match namedArg? with
      | some namedArg =>
        propagateExpectedType namedArg.val
        eraseNamedArg namedArg.name
        elabAndAddNewArg binderName namedArg.val
        main
      | none =>
        unless binderName.hasMacroScopes do
          pushFoundNamedArg binderName
        match (← getParamInfo) with
        | .implicit       => processImplicitArg binderName
        | .instImplicit   => processInstImplicitArg binderName
        | .strictImplicit => processStrictImplicitArg binderName
        | .default        => processExplicitArg binderName
    else if (← hasArgsToProcess) then
      synthesizePendingAndNormalizeFunType
      main
    else
      finalize

end

end ElabAppArgs


/-! # Eliminator-like function application elaborator -/

/--
Information about an eliminator used by the elab-as-elim elaborator.
This is not to be confused with `Lean.Meta.ElimInfo`, which is for `induction` and `cases`.
The elab-as-elim routine is less restrictive in what counts as an eliminator, and it doesn't need
to have a strict notion of what is a "target" — all it cares about are
1. that the return type of a function is of the form `m ...` where `m` is a parameter
   (unlike `induction` and `cases` eliminators, the arguments to `m`, known as "discriminants",
   can be any expressions, not just parameters), and
2. which arguments should be eagerly elaborated, to make discriminants be as elaborated as
   possible for the expected type generalization procedure,
   and which should be postponed (since they are the "minor premises").

Note that the routine isn't doing induction/cases *on* particular expressions.
The purpose of elab-as-elim is to successfully solve the higher-order unification problem
between the return type of the function and the expected type.
-/
structure ElabElimInfo where
  /-- The eliminator. -/
  elimExpr   : Expr
  /-- The type of the eliminator. -/
  elimType   : Expr
  /-- The position of the motive parameter. -/
  motivePos  : Nat
  /--
  Positions of "major" parameters (those that should be eagerly elaborated
  because they can contribute to the motive inference procedure).
  All parameters that are neither the motive nor a major parameter are "minor" parameters.
  The major parameters include all of the parameters that transitively appear in the motive's arguments,
  as well as "first-order" arguments that include such parameters,
  since they too can help with elaborating discriminants.

  For example, in the following theorem the argument `h : a = b`
  should be elaborated eagerly because it contains `b`, which occurs in `motive b`.
  ```
  theorem Eq.subst' {α} {motive : α → Prop} {a b : α} (h : a = b) : motive a → motive b
  ```
  For another example, the term `isEmptyElim (α := α)` is an underapplied eliminator, and it needs
  argument `α` to be elaborated eagerly to create a type-correct motive.
  ```
  def isEmptyElim [IsEmpty α] {p : α → Sort _} (a : α) : p a := ...
  example {α : Type _} [IsEmpty α] : id (α → False) := isEmptyElim (α := α)
  ```
  -/
  majorsPos : Array Nat := #[]
  deriving Repr, Inhabited

def getElabElimExprInfo (elimExpr : Expr) : MetaM ElabElimInfo := do
  let elimType ← inferType elimExpr
  trace[Elab.app.elab_as_elim] "eliminator {indentExpr elimExpr}\nhas type{indentExpr elimType}"
  forallTelescopeReducing elimType fun xs type => do
    let motive  := type.getAppFn
    let motiveArgs := type.getAppArgs
    unless motive.isFVar && motiveArgs.size > 0 do
      throwError "unexpected eliminator resulting type{indentExpr type}"
    let motiveType ← inferType motive
    forallTelescopeReducing motiveType fun motiveParams motiveResultType => do
      unless motiveParams.size == motiveArgs.size do
        throwError "unexpected number of arguments at motive type{indentExpr motiveType}"
      unless motiveResultType.isSort do
        throwError "motive result type must be a sort{indentExpr motiveType}"
    let some motivePos := xs.idxOf? motive |
      throwError "unexpected eliminator type{indentExpr elimType}"
    /-
    Compute transitive closure of fvars appearing in arguments to the motive.
    These are the primary set of major parameters.
    -/
    let initMotiveFVars : CollectFVars.State := motiveArgs.foldl (init := {}) collectFVars
    let motiveFVars ← xs.size.foldRevM (init := initMotiveFVars) fun i _ s => do
      let x := xs[i]
      if s.fvarSet.contains x.fvarId! then
        return collectFVars s (← inferType x)
      else
        return s
    /- Collect the major parameter positions -/
    let mut majorsPos := #[]
    for h : i in *...xs.size do
      let x := xs[i]
      unless motivePos == i do
        let xType ← x.fvarId!.getType
        /-
        We also consider "first-order" types because we can reliably "extract" information from them.
        We say a term is "first-order" if all applications are of the form `f ...` where `f` is a constant.
        -/
        let isFirstOrder (e : Expr) : Bool := Option.isNone <| e.find? fun e => e.isApp && !e.getAppFn.isConst
        if motiveFVars.fvarSet.contains x.fvarId!
            || (isFirstOrder xType
                && Option.isSome (xType.find? fun e => e.isFVar && motiveFVars.fvarSet.contains e.fvarId!)) then
          majorsPos := majorsPos.push i
    trace[Elab.app.elab_as_elim] "motivePos: {motivePos}"
    trace[Elab.app.elab_as_elim] "majorsPos: {majorsPos}"
    return { elimExpr, elimType, motivePos, majorsPos }

def getElabElimInfo (elimName : Name) : MetaM ElabElimInfo := do
  getElabElimExprInfo (← mkConstWithFreshMVarLevels elimName)


/--
Instructs the elaborator that applications of this function should be elaborated like an eliminator.

An eliminator is a function that returns an application of a "motive." A motive is a parameter `p`
whose type is of the form `(x₁ : _) → … → (xₙ : _) → Sort _`, i.e., a function that takes in some
number of arguments (referred to as "major premises") and returns a type. The arguments `x₁`
through `xₙ` of the motive can be arbitrary expressions. When elaborating an eliminator application,
Lean first solves for `p` by matching `p x₁ … xₙ` against the expected type, then replacing `xₙ`
through `x₁` (in that order) with variables to obtain the body of `p`. The elaborator will throw an
error if this process fails (i.e., the resulting motive is not type-correct) or if the expected type
cannot be determined.

Eliminator elaboration can be compared to the `induction` tactic: The expected type is used as the
return value of the motive, with occurrences of the major premises replaced with the arguments.
When more arguments are specified than necessary, the remaining arguments are reverted into the
expected type.

The automatically-generated `rec` and `casesOn` functions of inductive types are always elaborated
as eliminators. Any other functions must be tagged with this attribute in order to be elaborated in
this fashion.

Examples:
```lean example
@[elab_as_elim]
def evenOddRec {motive : Nat → Sort u}
    (even : ∀ n, motive (n * 2)) (odd : ∀ n, motive (n * 2 + 1))
    (n : Nat) : motive n := sorry

-- simple usage
example (a : Nat) : (a * a) % 2 = a % 2 :=
  evenOddRec _ _ a
  /-
  1. basic motive is `fun n => (a + 2) % 2 = a % 2`
  2. major premise `a` substituted: `fun n => (n + 2) % 2 = n % 2`
  3. now elaborate the other parameters as usual:
    "even" (first hole): expected type `∀ n, ((n * 2) * (n * 2)) % 2 = (n * 2) % 2`,
    "odd" (second hole): expected type `∀ n, ((n * 2 + 1) * (n * 2 + 1)) % 2 = (n * 2 + 1) % 2`
  -/

-- complex substitution
example (a : Nat) (f : Nat → Nat) : (f a + 1) % 2 ≠ f a :=
  evenOddRec _ _ (f a)
  /-
  Similar to before, except `f a` is substituted: `motive := fun n => (n + 1) % 2 ≠ n`.
  Now the first hole has expected type `∀ n, (n * 2 + 1) % 2 ≠ n * 2`.
  Now the second hole has expected type `∀ n, (n * 2 + 1 + 1) % 2 ≠ n * 2 + 1`.

  Note that while this might appear to work even if the `elab_as_elim` attribute is omitted from
  `evenOddRec`, the inferred motive if one does so (`fun n => (f a + 1) % 2 ≠ n`) is, in fact,
  insufficiently general: the first hole, for example, ends up with expected type
  `∀ (n : Nat), (f a + 1) % 2 ≠ n * 2`, leaving the first `f a` unsubstituted.
  -/

-- more parameters
example (a : Nat) (h : a % 2 = 1) : (a + 1) % 2 = 0 :=
  evenOddRec _ _ a h
  /-
  Before substitution, `a % 2 = 1` is reverted: `motive := fun n => a % 2 = 0 → (a + 1) % 2 = 0`.
  Substitution: `motive := fun n => n % 2 = 1 → (n + 1) % 2 = 0`
  Now the first hole has expected type `∀ n, n * 2 % 2 = 1 → (n * 2) % 2 = 0`.
  Now the second hole has expected type `∀ n, (n * 2 + 1) % 2 = 1 → (n * 2 + 1) % 2 = 0`.
  -/
```

See also `@[induction_eliminator]` and `@[cases_eliminator]` for registering default eliminators.
-/
@[builtin_doc]
builtin_initialize elabAsElim : TagAttribute ←
  registerTagAttribute `elab_as_elim
    "instructs elaborator that the arguments of the function application should be elaborated as were an eliminator"
    /-
    We apply `elab_as_elim` after compilation because this kind of attribute is not applied to auxiliary declarations
    created by the `WF` and `Structural` modules. This is an "indirect" fix for issue #1900. We should consider
    having an explicit flag in attributes to indicate whether they should be copied to auxiliary declarations or not.
    -/
    (applicationTime := .afterCompilation)
    fun declName => do
      let go : MetaM Unit := do
        let info ← getConstInfo declName
        if (← hasOptAutoParams info.type) then
          throwError "`[elab_as_elim]` attribute cannot be used in declarations containing optional and auto parameters"
        discard <| getElabElimInfo declName
      go.run' {} {}

namespace ElabElim

/-- Context of the `elab_as_elim` elaboration procedure. -/
structure Context where
  elimInfo : ElabElimInfo
  expectedType : Expr

/-- State of the `elab_as_elim` elaboration procedure. -/
structure State where
  /-- The resultant expression being built. -/
  f            : Expr
  /-- `f : fType -/
  fType        : Expr
  /-- User-provided named arguments that still have to be processed. -/
  namedArgs    : List NamedArg
  /-- User-provided arguments that still have to be processed. -/
  args         : List Arg
  /-- Instance implicit arguments collected so far. -/
  instMVars    : Array MVarId := #[]
  /-- Position of the next argument to be processed. We use it to decide whether the argument is the motive or a discriminant. -/
  idx          : Nat := 0
  /-- Store the metavariable used to represent the motive that will be computed at `finalize`. -/
  motive?      : Option Expr := none

abbrev M := ReaderT Context $ StateRefT State TermElabM

/-- Infer the `motive` using the expected type by `kabstract`ing the discriminants. -/
def mkMotive (discrs : Array Expr) (expectedType : Expr) : MetaM Expr := do
  discrs.foldrM (init := expectedType) fun discr motive => do
    let discr ← instantiateMVars discr
    let motiveBody ← kabstract motive discr
    /- We use `transform (usedLetOnly := true)` to eliminate unnecessary let-expressions. -/
    let discrType ← transform (usedLetOnly := true) (← instantiateMVars (← inferType discr))
    return Lean.mkLambda (← mkFreshBinderName) BinderInfo.default discrType motiveBody

/--
If the eliminator is over-applied, we "revert" the extra arguments.
Returns the function with the reverted arguments applied and the new generalized expected type.
-/
def revertArgs (args : List Arg) (f : Expr) (expectedType : Expr) : TermElabM (Expr × Expr) := do
  let (xs, expectedType) ← args.foldrM (init := ([], expectedType)) fun arg (xs, expectedType) => do
    let val ←
      match arg with
      | .expr val => pure val
      | .stx stx => elabTerm stx none
    let val ← instantiateMVars val
    let expectedTypeBody ← kabstract expectedType val
    /- We use `transform (usedLetOnly := true)` to eliminate unnecessary let-expressions. -/
    let valType ← transform (usedLetOnly := true) (← instantiateMVars (← inferType val))
    return (val :: xs, mkForall (← mkFreshBinderName) BinderInfo.default valType expectedTypeBody)
  return (xs.foldl .app f, expectedType)

/--
Construct the resulting application after all discriminants have been elaborated, and we have
consumed as many given arguments as possible.
-/
def finalize : M Expr := do
  unless (← get).namedArgs.isEmpty do
    throwError "failed to elaborate eliminator, unused named arguments: {(← get).namedArgs.map (·.name)}"
  let some motive := (← get).motive?
    | throwError "failed to elaborate eliminator, insufficient number of arguments"
  trace[Elab.app.elab_as_elim] "motive: {motive}"
  forallTelescope (← get).fType fun xs fType => do
    trace[Elab.app.elab_as_elim] "xs: {xs}"
    let mut expectedType := (← read).expectedType
    trace[Elab.app.elab_as_elim] "expectedType:{indentD expectedType}"
    let throwInsufficient := do
      throwError "failed to elaborate eliminator, insufficient number of arguments, expected type:{indentExpr expectedType}"
    let mut f := (← get).f
    if xs.size > 0 then
      -- under-application, specialize the expected type using `xs`
      -- Note: if we ever wanted to support optParams and autoParams, this is where it could be.
      assert! (← get).args.isEmpty
      for x in xs do
        let .forallE _ t b _ ← whnf expectedType | throwInsufficient
        unless ← fullApproxDefEq <| isDefEq t (← inferType x) do
          -- We can't assume that these binding domains were supposed to line up, so report insufficient arguments
          throwInsufficient
        expectedType := b.instantiate1 x
      trace[Elab.app.elab_as_elim] "xs after specialization of expected type: {xs}"
    else
      -- over-application, simulate `revert` while generalizing the values of these arguments in the expected type
      (f, expectedType) ← revertArgs (← get).args f expectedType
      unless ← isTypeCorrect expectedType do
        throwError "failed to elaborate eliminator, after generalizing over-applied arguments, expected type is type incorrect:{indentExpr expectedType}"
    trace[Elab.app.elab_as_elim] "expectedType after processing:{indentD expectedType}"
    let result := mkAppN f xs
    trace[Elab.app.elab_as_elim] "result:{indentD result}"
    unless fType.getAppFn == (← get).motive? do
      throwError "Internal error, eliminator target type isn't an application of the motive"
    let discrs := fType.getAppArgs
    trace[Elab.app.elab_as_elim] "discrs: {discrs}"
    let motiveVal ← mkMotive discrs expectedType
    unless (← isTypeCorrect motiveVal) do
      throwError "failed to elaborate eliminator, motive is not type correct:{indentD motiveVal}"
    unless (← isDefEq motive motiveVal) do
      throwError "failed to elaborate eliminator, invalid motive{indentExpr motiveVal}"
    synthesizeAppInstMVars (← get).instMVars result
    trace[Elab.app.elab_as_elim] "completed motive:{indentD motive}"
    let result ← mkLambdaFVars xs (← instantiateMVars result)
    return result

/--
Return the next argument to be processed.
The result is `.none` if it is an implicit argument which was not provided using a named argument.
The result is `.undef` if `args` is empty and `namedArgs` does contain an entry for `binderName`.
-/
def getNextArg? (binderName : Name) (binderInfo : BinderInfo) : M (LOption Arg) := do
  match findNamedArg? (← get).namedArgs binderName with
  | some namedArg =>
    modify fun s => { s with namedArgs := eraseNamedArg s.namedArgs binderName }
    return .some namedArg.val
  | none =>
    if binderInfo.isExplicit then
      match (← get).args with
      | [] => return .undef
      | arg :: args =>
        modify fun s => { s with args }
        return .some arg
    else
      return .none

/-- Set the `motive` field in the state. -/
def setMotive (motive : Expr) : M Unit :=
  modify fun s => { s with motive? := motive }

/-- Elaborate the given argument with the given expected type. -/
private def elabArg (arg : Arg) (argExpectedType : Expr) : M Expr := do
  match arg with
  | Arg.expr val => ensureArgType (← get).f val argExpectedType
  | Arg.stx stx  =>
    let val ← elabTerm stx argExpectedType
    withRef stx <| ensureArgType (← get).f val argExpectedType

/-- Save information for producing error messages. -/
def saveArgInfo (arg : Expr) (binderName : Name) : M Unit := do
  if arg.isMVar then
    registerMVarArgName arg.mvarId! binderName

/-- Create an implicit argument using the given `BinderInfo`. -/
def mkImplicitArg (argExpectedType : Expr) (bi : BinderInfo) : M Expr := do
  let arg ← mkFreshExprMVar argExpectedType (if bi.isInstImplicit then .synthetic else .natural)
  if bi.isInstImplicit then
    modify fun s => { s with instMVars := s.instMVars.push arg.mvarId! }
  return arg

/-- Main loop of the `elabAsElim` procedure. -/
partial def main : M Expr := do
  let .forallE binderName binderType body binderInfo ← whnfForall (← get).fType |
    finalize
  let addArgAndContinue (arg : Expr) : M Expr := do
    modify fun s => { s with idx := s.idx + 1, f := mkApp s.f arg, fType := body.instantiateBetaRevRange 0 1 #[arg] }
    saveArgInfo arg binderName
    main
  let idx := (← get).idx
  if (← read).elimInfo.motivePos == idx then
    let motive ←
      match (← getNextArg? binderName binderInfo) with
      | .some arg =>
        /- Due to `Lean.Elab.Term.elabAppArgs.elabAsElim?`, this must be a positional argument that is the syntax `_`. -/
        elabArg arg binderType
      | .none | .undef =>
        /- Note: undef occurs when the motive is explicit but missing.
           In this case, we treat it as if it were an implicit argument
           to support writing `h.rec` when `h : False`, rather than requiring `h.rec _`. -/
        mkImplicitArg binderType binderInfo
    setMotive motive
    addArgAndContinue motive
  else if (← read).elimInfo.majorsPos.contains idx then
    match (← getNextArg? binderName binderInfo) with
    | .some arg => let discr ← elabArg arg binderType; addArgAndContinue discr
    | .undef => finalize
    | .none => let discr ← mkImplicitArg binderType binderInfo; addArgAndContinue discr
  else match (← getNextArg? binderName binderInfo) with
    | .some (.stx stx) => addArgAndContinue (← postponeElabTerm stx binderType)
    | .some (.expr val) => addArgAndContinue (← ensureArgType (← get).f val binderType)
    | .undef => finalize
    | .none => addArgAndContinue (← mkImplicitArg binderType binderInfo)

end ElabElim

/-- Return `true` if `declName` is a candidate for `ElabElim.main` elaboration. -/
private def shouldElabAsElim (declName : Name) : CoreM Bool := do
  if (← isRec declName) then return true
  let env ← getEnv
  if isCasesOnRecursor env declName then return true
  if isBRecOnRecursor env declName then return true
  if isRecOnRecursor env declName then return true
  return elabAsElim.hasTag env declName

private def propagateExpectedTypeFor (f : Expr) : TermElabM Bool :=
  match f.getAppFn.constName? with
  | some declName => return !hasElabWithoutExpectedType (← getEnv) declName
  | _ => return true

/-! # Function application elaboration -/

/--
Elaborate a `f`-application using `namedArgs` and `args` as the arguments.
- `expectedType?` the expected type if available. It is used to propagate typing information only. This method does **not** ensure the result has this type.
- `explicit = true` when notation `@` is used, and implicit arguments are assumed to be provided at `namedArgs` and `args`.
- `ellipsis = true` when notation `..` is used. That is, we add `_` for missing arguments.
- `resultIsOutParamSupport` is used to control whether special support is used when processing applications of functions that return
   output parameter of some local instance. Example:
   ```
   GetElem.getElem : {Cont : Type u_1} → {Idx : Type u_2} → {elem : Type u_3} → {dom : cont → idx → Prop} → [self : GetElem cont idx elem dom] → (xs : cont) → (i : idx) → dom xs i → elem
   ```
   The result type `elem` is the output parameter of the local instance `self`.
   When this parameter is set to `true`, we execute `synthesizeSyntheticMVarsUsingDefault`. For additional details, see comment at
   `ElabAppArgs.resultIsOutParam`.
-/
def elabAppArgs (f : Expr) (namedArgs : Array NamedArg) (args : Array Arg)
    (expectedType? : Option Expr) (explicit ellipsis : Bool) (resultIsOutParamSupport := true) : TermElabM Expr := do
  -- Coercions must be available to use this flag.
  -- If `@` is used (i.e., `explicit = true`), we disable `resultIsOutParamSupport`.
  let resultIsOutParamSupport := ((← getEnv).contains ``Lean.Internal.coeM) && resultIsOutParamSupport && !explicit
  let fType ← inferType f
  let fType ← instantiateMVars fType
  withTraceNodeBefore `Elab.app.args
    (fun _ => do
      let mut msgs := #[]
      if explicit then msgs := msgs.push m!"explicit"
      if ellipsis then msgs := msgs.push m!"ellipsis"
      if args.size > 0 then msgs := msgs.push m!"({args.size} args)"
      if namedArgs.size > 0 then msgs := msgs.push m!"({namedArgs.size} namedArgs)"
      return m!"elabAppArgs {MessageData.joinSep msgs.toList " "}{inlineExprTrailing f}") do
  unless namedArgs.isEmpty && args.isEmpty do
    tryPostponeIfMVar fType
  trace[Elab.app.args] "fType: {fType}"
  trace[Elab.app.args] "expectedType: {expectedType?}"
  trace[Elab.app.args] "namedArgs: {namedArgs}"
  trace[Elab.app.args] "args: {args}"
  trace[Elab.app.args] "explicit: {explicit}, ellipsis: {ellipsis}, resultIsOutParamSupport: {resultIsOutParamSupport}"
  if let some elimInfo ← elabAsElim? then
    tryPostponeIfNoneOrMVar expectedType?
    trace[Elab.app.args] "Using ElabAsElim procedure. motivePos: {elimInfo.motivePos}, majorPos: {elimInfo.majorsPos}"
    let some expectedType := expectedType? | throwError "failed to elaborate eliminator, expected type is not available"
    let expectedType ← instantiateMVars expectedType
    if expectedType.getAppFn.isMVar then throwError "failed to elaborate eliminator, expected type is not available"
    ElabElim.main.run { elimInfo, expectedType } |>.run' {
      f, fType
      args := args.toList
      namedArgs := namedArgs.toList
    }
  else
    -- Note: we only expect one `numImplicitParams` to be set.
    let numImplicitParams := namedArgs.foldl (init := 0) (max · ·.numImplicitParams)
    if numImplicitParams > 0 then
      trace[Elab.app.args] "the first {numImplicitParams} parameters are overridden to be implicit"
    ElabAppArgs.main.run { explicit, ellipsis, resultIsOutParamSupport, numImplicitParams } |>.run' {
      args := args.toList
      expectedType?, f, fType
      namedArgs := namedArgs.toList
      propagateExpected := (← propagateExpectedTypeFor f)
    }
where
  /-- Return `some info` if we should elaborate as an eliminator. -/
  elabAsElim? : TermElabM (Option ElabElimInfo) := do
    unless (← read).heedElabAsElim do return none
    if explicit || ellipsis then return none
    let .const declName _ := f | return none
    unless (← shouldElabAsElim declName) do return none
    let elimInfo ← getElabElimInfo declName
    forallTelescopeReducing (← inferType f) fun xs _ => do
      /- Process arguments similar to `Lean.Elab.Term.ElabElim.main` to see if the motive has been
         provided, in which case we use the standard app elaborator.
         If the motive is explicit (like for `False.rec`), then a positional `_` counts as "not provided". -/
      let mut args := args.toList
      let mut namedArgs := namedArgs.toList
      for x in xs[*...elimInfo.motivePos] do
        let localDecl ← x.fvarId!.getDecl
        match findNamedArg? namedArgs localDecl.userName with
        | some _ => namedArgs := eraseNamedArg namedArgs localDecl.userName
        | none   => if localDecl.binderInfo.isExplicit then args := args.tailD []
      -- Invariant: `elimInfo.motivePos < xs.size` due to construction of `elimInfo`.
      let some x := xs[elimInfo.motivePos]? | unreachable!
      let localDecl ← x.fvarId!.getDecl
      if findNamedArg? namedArgs localDecl.userName matches some _ then
        -- motive has been explicitly provided, so we should use standard app elaborator
        return none
      else
        match localDecl.binderInfo.isExplicit, args with
        | true, .expr _ :: _  =>
          -- motive has been explicitly provided, so we should use standard app elaborator
          return none
        | true, .stx arg :: _ =>
          if arg.isOfKind ``Lean.Parser.Term.hole then
            return some elimInfo
          else
            -- positional motive is not `_`, so we should use standard app elaborator
            return none
        | _, _ => return some elimInfo


/-- Auxiliary inductive datatype that represents the resolution of an `LVal`. -/
inductive LValResolution where
  /-- When applied to `f`, effectively expands to `BaseStruct.fieldName (self := Struct.toBase f)`.
  This is a special named argument where it suppresses any explicit arguments depending on it so that type parameters don't need to be supplied. -/
  | projFn   (baseStructName : Name) (structName : Name) (fieldName : Name) (levels : List Level)
  /-- Similar to `projFn`, but for extracting field indexed by `idx`. Works for one-constructor inductive types in general. -/
  | projIdx  (structName : Name) (idx : Nat)
  /-- When applied to `f`, effectively expands to `constName ... (Struct.toBase f)`, with the argument placed in the correct
  positional argument if possible, or otherwise as a named argument. The `Struct.toBase` is not present if `baseStructName == structName`,
  in which case these do not need to be structures. Supports generalized field notation. -/
  | const    (baseStructName : Name) (structName : Name) (constName : Name) (levels : List Level)
  /-- Like `const`, but with `fvar` instead of `constName`.
  The `baseName` is the base name of the type to search for in the parameter list. -/
  | localRec (baseName : Name) (fvar : Expr)

/--
`findMethod? S fName` tries the for each namespace `S'` in the resolution order for `S` to resolve the name `S'.fname`.
If it resolves to `name`, returns `(S', name)`.
-/
private partial def findMethod? (structName fieldName : Name) : MetaM (Option (Name × Name)) := do
  let env ← getEnv
  let find? structName' : MetaM (Option (Name × Name)) := do
    let fullName := privateToUserName structName' ++ fieldName
    -- We do not want to make use of the current namespace for resolution.
    let candidates :=
      (← withTheReader Core.Context ({ · with currNamespace := .anonymous }) do
        resolveGlobalName fullName)
      |>.filter (fun (_, fieldList) => fieldList.isEmpty)
      |>.map Prod.fst
    match candidates with
    | []          => return none
    | [fullName'] => return some (structName', fullName')
    | _ =>
      let candidates := MessageData.joinSep (candidates.map (m!"`{.ofConstName ·}`")) ", "
      throwError "Field name `{fieldName}` is ambiguous: `{fullName}` has possible interpretations {candidates}"
  -- Optimization: the first element of the resolution order is `structName`,
  -- so we can skip computing the resolution order in the common case
  -- of the name resolving in the `structName` namespace.
  find? structName <||> do
    let resolutionOrder ← if isStructure env structName then getStructureResolutionOrder structName else pure #[structName]
    for ns in resolutionOrder[1...resolutionOrder.size] do
      if let some res ← find? ns then
        return res
    return none

/--
If it seems that the user may be attempting to project out the `n`th element of a tuple, or that the
nesting behavior of n-ary products is otherwise relevant, generates a corresponding hint; otherwise,
produces an empty message.
-/
private partial def mkTupleHint (eType : Expr) (idx : Nat) (ref : Syntax) : TermElabM MessageData := do
  let arity := prodArity eType
  if arity > 1 then
    let numComps := arity + 1
    if idx ≤ numComps && ref.getHeadInfo matches .original .. then
      let mut projComps := List.replicate (idx - 1) "2"
      if idx < numComps then projComps := projComps ++ ["1"]
      let proj := ".".intercalate projComps
      let sug := { suggestion := proj, span? := ref,
                   toCodeActionTitle? := some (s!"Change projection `{idx}` to `{·}`") }
      MessageData.hint m!"n-tuples in Lean are actually nested pairs. To access the \
        {idx.toOrdinal} component of this tuple, use the projection `.{proj}` instead:" #[sug]
    else
      return MessageData.hint' m!"n-tuples in Lean are actually nested pairs. For example, to access the \
        \"third\" component of `(a, b, c)`, write `(a, b, c).2.2` instead of `(a, b, c).3`."
  else
    return MessageData.nil
where
  prodArity (type : Expr) :=
    match type.prod? with
    | none => 0
    | some (_, p2) => prodArity p2 + 1

/--
For a fieldname `fieldName`, locate all the environment constants with that name
-/
private def reverseFieldLookup (env : Environment) (fieldName : String) :=
  env.constants.fold (init := #[]) (fun accum name _ =>
      match name with
      | .str _ s => if s = fieldName && !name.isInternal then accum.push name else accum
      | _ => accum)
    |>.qsort (lt := Name.lt)

private def resolveLValAux (e : Expr) (eType : Expr) (lval : LVal) : TermElabM LValResolution := do
  match eType.getAppFn, lval with
  | .const structName _, LVal.fieldIdx ref idx levels =>
    if idx == 0 then
      throwError "Invalid projection: Index must be greater than 0"
    let env ← getEnv
    let failK _ := throwError  "Invalid projection: Projections extract constructor fields for \
      one-constructor inductive types. \
      The expression{indentExpr e}\nhas type{inlineExpr eType}which is not a one-constructor inductive type."

    matchConstStructure eType.getAppFn failK fun _ _ ctorVal => do
      let numFields := ctorVal.numFields
      if idx - 1 < numFields then
        if isStructure env structName then
          let fieldNames := getStructureFields env structName
          return LValResolution.projFn structName structName fieldNames[idx - 1]! levels
        else
          /- `structName` was declared using `inductive` command.
            So, we don't projection functions for it. Thus, we use `Expr.proj` -/
          unless levels.isEmpty do
            throwError "Invalid projection: Explicit universe levels are only supported for inductive types \
              defined using the `structure` command. \
              The expression{indentExpr e}\nhas type{inlineExpr eType}which is not a `structure`."
          return LValResolution.projIdx structName (idx - 1)
      else
        if numFields == 0 then
          throwError  m!"Invalid projection: Projections extract constructor fields for \
            one-constructor inductive types. \
            The expression{indentExpr e}\nhas type{inlineExpr eType}which has no fields."
        let tupleHint ← mkTupleHint eType idx ref
        throwError m!"Invalid projection: Index `{idx}` is invalid for this structure; \
          {numFields.plural "the only valid index is 1" s!"it must be between 1 and {numFields}"}"
          ++ MessageData.note m!"The expression{indentExpr e}\nhas type{inlineExpr eType}which has only \
          {numFields} field{numFields.plural}"
          ++ tupleHint
  | .const structName _, LVal.fieldName ref fieldName levels _ _ => withRef ref do
    let env ← getEnv
    if isStructure env structName then
      if let some baseStructName := findField? env structName (Name.mkSimple fieldName) then
        return LValResolution.projFn baseStructName structName (Name.mkSimple fieldName) levels
    -- Search the local context first
    let fullName := Name.mkStr (privateToUserName structName) fieldName
    for localDecl in (← getLCtx) do
      if localDecl.isAuxDecl then
        if let some localDeclFullName := (← getLCtx).auxDeclToFullName.get? localDecl.fvarId then
          if fullName == privateToUserName localDeclFullName then
            unless levels.isEmpty do
              throwInvalidExplicitUniversesForLocal localDecl.toExpr
            /- LVal notation is being used to make a "local" recursive call. -/
            return LValResolution.localRec structName localDecl.toExpr
    -- Then search the environment
    if let some (baseStructName, fullName) ← findMethod? structName (.mkSimple fieldName) then
      return LValResolution.const baseStructName structName fullName levels
    -- In public scope, retry in private scope as error message hint. Does not cover `import all`.
    let declHint ← (do
      if env.isExporting then
        try
          if let some (_, n) ← withoutExporting <| findMethod? structName (.mkSimple fieldName) then
            return n
        catch _ => pure ()
      return .anonymous)
    throwInvalidFieldAt ref fieldName fullName (declHint := declHint)

  | .forallE .., LVal.fieldName ref fieldName levels suffix? fullRef =>
    let fullName := Name.str `Function fieldName
    if (← getEnv).contains fullName then
      return LValResolution.const `Function `Function fullName levels
    match e.getAppFn, suffix? with
    | Expr.const c _, some suffix =>
      throwUnknownNameWithSuggestions (idOrConst := "constant")  (ref? := fullRef) (c ++ suffix)
    | _, _ =>
      throwInvalidFieldAt ref fieldName fullName
  | .forallE .., .fieldIdx .. =>
    throwError "Invalid projection: Projections cannot be used on functions, and{indentExpr e}\n\
      has function type{inlineExprTrailing eType}"

  | .mvar .., .fieldName _ fieldName levels _ _ =>
    let hint := match reverseFieldLookup (← getEnv) fieldName with
      | #[] => MessageData.nil
      | #[opt] => .hint' m!"Consider replacing the field projection `.{fieldName}` with a call to the function `{.ofConstName opt}`."
      | opts => .hint' m!"Consider replacing the field projection with a call to one of the following:\
          {MessageData.joinSep (opts.toList.map (indentD m!"• `{.ofConstName ·}`")) .nil}"
    throwNamedError lean.invalidField (m!"Invalid field notation: Type of{indentExpr e}\nis not \
      known; cannot resolve field `{fieldName}`" ++ hint)
  | .mvar .., .fieldIdx _ i _ =>
    throwError m!"Invalid projection: Type of{indentExpr e}\nis not known; cannot resolve \
      projection `{i}`"

  | _, _ =>
    match e.getAppFn, lval with
    | Expr.const c _, .fieldName _ref _fieldName _levels (some suffix) fullRef =>
      throwUnknownNameWithSuggestions (idOrConst := "constant") (ref? := fullRef) (c ++ suffix)
    | _, .fieldName .. =>
      throwNamedError lean.invalidField m!"Invalid field notation: Field projection operates on \
        types of the form `C ...` where C is a constant. The expression{indentExpr e}\nhas \
        type{inlineExpr eType}which does not have the necessary form."
    | _, .fieldIdx .. =>
      throwError  m!"Invalid projection: Projection operates on types of the form `C ...` where C \
        is a constant. The expression{indentExpr e}\nhas type{inlineExpr eType}which does not have \
        the necessary form."

where
  throwInvalidFieldAt {α : Type} (ref : Syntax) (fieldName : String) (fullName : Name)
      (declHint := Name.anonymous) : TermElabM α := do
    let msg ←
      -- ordering: put decl hint, if any, last
      mkUnknownIdentifierMessage (declHint := declHint)
        m!"Invalid field `{fieldName}`: The environment does not contain `{fullName}`, so it is not \
          possible to project the field `{fieldName}` from an expression{indentExpr e}\nof \
          type{inlineExprTrailing eType}"

    -- Possible alternatives provided with `@[suggest_for]` annotations
    let suggestions := (← Lean.getSuggestions fullName).filter (·.getPrefix = fullName.getPrefix) |>.toArray
    let suggestForHint ←
      if h : suggestions.size = 0 then
        pure .nil
      else if suggestions.size = 1 then
        MessageData.hint (ref? := ref)
          m!"Perhaps you meant `{.ofConstName suggestions[0]}` in place of `{fullName}`:"
          (suggestions.map fun suggestion => {
            preInfo? := .some s!".",
            suggestion := suggestion.getString!,
            toCodeActionTitle? := .some (s!"Change to .{·}"),
            diffGranularity := .all,
          })
      else
        MessageData.hint (ref? := ref)
          m!"Perhaps you meant one of these in place of `{fullName}`:"
          (suggestions.map fun suggestion => {
            suggestion := suggestion.getString!,
            toCodeActionTitle? := .some (s!"Change to .{·}"),
            messageData? := .some m!"`{.ofConstName suggestion}`",
          })

    -- By using `mkUnknownIdentifierMessage`, the tag `Lean.unknownIdentifierMessageTag` is
    -- incorporated within the message, as required for the "import unknown identifier" code action.
    -- The "outermost" lean.invalidField name is the only one that triggers an error explanation.
    throwNamedErrorAt ref lean.invalidField (msg ++ suggestForHint)


/-- whnfCore + implicit consumption.
   Example: given `e` with `eType := {α : Type} → (fun β => List β) α `, it produces `(e ?m, List ?m)` where `?m` is fresh metavariable. -/
private partial def consumeImplicits (stx : Syntax) (e eType : Expr) (hasArgs : Bool) : TermElabM (Expr × Expr) := do
  let eType ← whnfCore eType
  match eType with
  | .forallE _ d b bi =>
    if bi.isImplicit || (hasArgs && bi.isStrictImplicit) then
      let mvar ← mkFreshExprMVar d
      registerMVarErrorHoleInfo mvar.mvarId! stx
      consumeImplicits stx (mkApp e mvar) (b.instantiate1 mvar) hasArgs
    else if bi.isInstImplicit then
      let mvar ← mkInstMVar d
      let r := mkApp e mvar
      registerMVarErrorImplicitArgInfo mvar.mvarId! stx r
      consumeImplicits stx r (b.instantiate1 mvar) hasArgs
    else match d.getOptParamDefault? with
      | some defVal => consumeImplicits stx (mkApp e defVal) (b.instantiate1 defVal) hasArgs
      -- TODO: we do not handle autoParams here.
      | _ => return (e, eType)
  | _ => return (e, eType)

private partial def resolveLValLoop (lval : LVal) (e eType : Expr) (hasArgs : Bool) : TermElabM (Expr × LValResolution) := do
  let (e, eType) ← consumeImplicits lval.getRef e eType hasArgs
  tryPostponeIfMVar eType
  /- If `eType` is still a metavariable application, we try to apply default instances to "unblock" it. -/
  if (← isMVarApp eType) then
    synthesizeSyntheticMVarsUsingDefault
  let eType ← instantiateMVars eType
  try
    let lvalRes ← resolveLValAux e eType lval
    return (e, lvalRes)
  catch
    | ex@(Exception.error _ _) =>
      let eType? ← unfoldDefinition? eType
      match eType? with
      | some eType => resolveLValLoop lval e eType hasArgs
      | none       => throw ex
    | ex@(Exception.internal _ _) => throw ex

private def resolveLVal (e : Expr) (lval : LVal) (hasArgs : Bool) : TermElabM (Expr × LValResolution) := do
  let eType ← inferType e
  resolveLValLoop lval e eType hasArgs

private partial def mkBaseProjections (baseStructName : Name) (structName : Name) (e : Expr) : TermElabM Expr := do
  let env ← getEnv
  match getPathToBaseStructure? env baseStructName structName with
  | none => panic! "Internal error: Failed to access field in parent structure"
  | some path =>
    path.foldlM (init := e) fun e projFn => do
      let ty ← whnf (← inferType e)
      let .const _ us := ty.getAppFn
        | panic! "Type of structure value cannot be reduced to a constant application"
      let params := ty.getAppArgs
      pure <| mkApp (mkAppN (.const projFn us) params) e

private partial def typeMatchesBaseName (type : Expr) (baseName : Name) : MetaM Bool :=
  withReducibleAndInstances do
    if baseName == `Function then
      return (← whnf type).isForall
    else if type.cleanupAnnotations.isAppOf baseName then
      return true
    else
      let type ← whnfCore type
      if type.isAppOf baseName then
        return true
      else
        match ← unfoldDefinition? type with
        | some type' => typeMatchesBaseName type' baseName
        | none => return false

/--
Auxiliary method for field notation. Tries to add `e` as a new argument to `args` or `namedArgs`.
This method first finds the parameter with a type of the form `(baseName ...)`.
When the parameter is found, if it an explicit one and `args` is big enough, we add `e` to `args`.
Otherwise, if there isn't another parameter with the same name, we add `e` to `namedArgs`.

Remark: `fullName` is the name of the resolved "field" access function. It is used for reporting errors
-/
private partial def addLValArg (baseName : Name) (e : Expr) (args : Array Arg) (namedArgs : Array NamedArg) (f : Expr) (explicit : Bool) :
    MetaM (Array Arg × Array NamedArg) := do
  withoutModifyingState <| go none f (← inferType f) 0 namedArgs (namedArgs.map (·.name)) true
where
  /--
  * `fPreCoercion?` keeps track of what `f` was originally, if there was a coercion. For error reporting.
  * `argIdx` is the position into `args` for the next place an explicit argument can be inserted.
  * `remainingNamedArgs` keeps track of named arguments that haven't been visited yet,
    for handling the case where multiple parameters have the same name.
  * `unusableNamedArgs` keeps track of names that can't be used as named arguments. This is initialized with user-provided named arguments.
  * `allowNamed` is whether or not to allow using named arguments.
    Disabled after using `CoeFun` since those parameter names unlikely to be meaningful,
    and otherwise whether dot notation works or not could feel random.
  -/
  go (fPreCoercion? : Option Expr) (f fType : Expr) (argIdx : Nat) (remainingNamedArgs : Array NamedArg) (unusableNamedArgs : Array Name) (allowNamed : Bool) := withIncRecDepth do
    /- Use metavariables (rather than `forallTelescope`) to prevent `coerceToFunction?` from succeeding when multiple instances could apply -/
    let (xs, bInfos, fType') ← forallMetaTelescope fType
    let mut argIdx := argIdx
    let mut remainingNamedArgs := remainingNamedArgs
    let mut unusableNamedArgs := unusableNamedArgs
    for x in xs, bInfo in bInfos do
      let xDecl ← x.mvarId!.getDecl
      if let some idx := remainingNamedArgs.findFinIdx? (·.name == xDecl.userName) then
        /- If there is named argument with name `xDecl.userName`, then it is accounted for and we can't make use of it. -/
        remainingNamedArgs := remainingNamedArgs.eraseIdx idx
      else
        if ← typeMatchesBaseName xDecl.type baseName then
          /- We found a type of the form (baseName ...), or we found the first explicit argument in useFirstExplicit mode.
             First, we check if the current argument is one that can be used positionally,
             and if the current explicit position "fits" at `args` (i.e., it must be ≤ arg.size) -/
          if h : argIdx ≤ args.size ∧ (explicit || bInfo.isExplicit) then
            /- We can insert `e` as an explicit argument -/
            return (args.insertIdx argIdx (Arg.expr e), namedArgs)
          else
            /- If we can't add `e` to `args`, we try to add it using a named argument, but this is only possible
               if there isn't an argument with the same name occurring before it. -/
            if !allowNamed || unusableNamedArgs.contains xDecl.userName then
              throwUnusableParameter fPreCoercion? f allowNamed xDecl
            else
              return (args, namedArgs.push { name := xDecl.userName, val := Arg.expr e })
        /- Advance `argIdx` and update seen named arguments. -/
        if explicit || bInfo.isExplicit then
          argIdx := argIdx + 1
        unusableNamedArgs := unusableNamedArgs.push xDecl.userName
    /- If named arguments aren't allowed, then it must still be possible to pass the value as an explicit argument.
       Otherwise, we can abort now. -/
    if allowNamed || argIdx ≤ args.size then
      if let fType'@(.forallE ..) ← whnf fType' then
        return ← go fPreCoercion? (mkAppN f xs) fType' argIdx remainingNamedArgs unusableNamedArgs allowNamed
      if let some f' ← coerceToFunction? (mkAppN f xs) then
        return ← go (fPreCoercion?.getD f) f' (← inferType f') argIdx remainingNamedArgs unusableNamedArgs false
    let tyCtorMsg := MessageData.ofLazyM do
      let some decl := (← getEnv).find? baseName | return .ofConstName baseName
      if decl.type.isForall then
        return m!"{.ofConstName baseName} ..."
      else
        return .ofConstName baseName
    throwError m!"Invalid field notation: Function {funMsg fPreCoercion? f} does not have a usable \
      parameter of type `{tyCtorMsg}` for which to substitute{inlineExprTrailing e}"
      ++ .note m!"Such a parameter must be explicit, or implicit with a unique name, to be used by field notation"

  funMsg (fPreCoercion? : Option Expr) (f : Expr) : MessageData :=
    let msg (e : Expr) : MessageData :=
      -- Eta reduce since often coercions are written with lambdas.
      -- This might be somewhat misleading, since the lambda can rephrase parameters.
      let e := e.getAppFn.eta
      if let .const c .. := e then
        -- avoid `@`
        m!"`{.ofConstName c}`"
      else
        m!"`{e}`"
    if let some fPreCoercion := fPreCoercion? then
      m!"{msg f} (coerced from {msg fPreCoercion})"
    else
      msg f

  throwUnusableParameter (fPreCoercion? : Option Expr) (f : Expr) (allowNamed : Bool) (xDecl : MetavarDecl) :=
    let fmsg := funMsg fPreCoercion? f
    let note : MessageData := if !allowNamed && !xDecl.userName.hasMacroScopes then
      .note m!"Field notation cannot refer to parameter `{xDecl.userName}` \
        by name because that constant was coerced to a function"
    else if allowNamed then
      let param := if xDecl.userName.hasMacroScopes then .nil else m!" `{xDecl.userName}`"
      .note m!"The parameter{param} cannot be referred to by name \
         because that function has a preceding parameter of the same name"
    else .nil
    -- Transforming field notation into direct application is too involved to offer a confident
    -- concrete edit suggestion here
    let hint := MessageData.hint' <|
      m!"Consider rewriting this application without field notation (e.g., `C.f x` instead of `x.f`)" ++
      if allowNamed then
        m!" or changing the parameter names of the function to avoid this conflict"
      else .nil
    throwError m!"Invalid field notation: {fmsg} has a parameter with \
      expected type{indentExpr xDecl.type}\nbut it cannot be used" ++ note ++ hint

/-- Adds the `TermInfo` for the field of a projection. See `Lean.Parser.Term.identProjKind`. -/
private def addProjTermInfo
    (stx               : Syntax)
    (e                 : Expr)
    (expectedType?     : Option Expr := none)
    (lctx?             : Option LocalContext := none)
    (elaborator        : Name := Name.anonymous)
    (isBinder force    : Bool := false)
    (isDisplayableTerm : Bool := false)
    : TermElabM Expr :=
  addTermInfo (Syntax.node .none Parser.Term.identProjKind #[stx]) e expectedType? lctx? elaborator isBinder force isDisplayableTerm

/--
Reports `constName`, which is used through field notation at the field `ref`, if it is deprecated.
If the replacement is in the same namespace, offers to replace the field by it.
-/
private def checkDeprecatedField (ref : Syntax) (constName : Name) : TermElabM Unit :=
  withRef ref <| checkDeprecatedCore constName <| .custom fun newName => do
    if newName.getPrefix == constName.getPrefix then
      Linter.mkReplacementHint ref newName.getString!
    else
      return .nil

/--
Reports the constant `e` resolved from the leading-dot identifier `ref` if it is deprecated, offering
to replace `ref` by a leading-dot identifier for the replacement if it is in the same namespace, and by
the replacement's shortest name otherwise.
-/
private def checkDeprecatedDotIdent (ref : Syntax) (e : Expr) : TermElabM Unit := do
  let .const declName _ := e.getAppFn | return
  withRef ref <| checkDeprecatedCore declName <| .custom fun newName => do
    if newName.getPrefix == declName.getPrefix then
      Linter.mkReplacementHint ref ("." ++ newName.getString!)
    else if let some replacement ← unresolveNameGlobalAvoidingLocals? newName then
      Linter.mkReplacementHint ref replacement.toString
    else
      return .nil

private def elabAppLValsAux (namedArgs : Array NamedArg) (args : Array Arg) (expectedType? : Option Expr) (explicit ellipsis : Bool)
    (f : Expr) (lvals : List LVal) : TermElabM Expr :=
  let rec loop : Expr → List LVal → TermElabM Expr
  | f, []          => elabAppArgs f namedArgs args expectedType? explicit ellipsis
  | f, lval::lvals => do
    if let LVal.fieldName (ref := ref) .. := lval then
      addDotCompletionInfo ref f expectedType?
    let hasArgs := !namedArgs.isEmpty || !args.isEmpty
    let (f, lvalRes) ← resolveLVal f lval hasArgs
    match lvalRes with
    | LValResolution.projIdx structName idx =>
      let f ← mkProjAndCheck structName idx f
      let f ← addTermInfo lval.getRef f
      loop f lvals
    | LValResolution.projFn baseStructName structName fieldName levels =>
      let f ← mkBaseProjections baseStructName structName f
      let some info := getFieldInfo? (← getEnv) baseStructName fieldName | unreachable!
      if (← isInaccessiblePrivateName info.projFn) then
        throwError "Field `{fieldName}` from structure `{structName}` is private"
      let projFn ← withRef lval.getRef <| withoutCheckDeprecated <| mkConst info.projFn levels
      checkDeprecatedField lval.getRef info.projFn
      let projFn ← addProjTermInfo lval.getRef projFn
      let baseStructInfo ← getConstInfoInduct baseStructName
      let namedArg : NamedArg :=
        { name := `self, val := Arg.expr f, numImplicitParams := baseStructInfo.numParams }
      if lvals.isEmpty then
        let namedArgs ← addNamedArg namedArgs namedArg
        elabAppArgs projFn namedArgs args expectedType? explicit ellipsis
      else
        let f ← elabAppArgs projFn #[namedArg] #[] (expectedType? := none) (explicit := false) (ellipsis := false)
        loop f lvals
    | LValResolution.const baseStructName structName constName levels =>
      let f ← if baseStructName != structName then mkBaseProjections baseStructName structName f else pure f
      let projFn ← withRef lval.getRef <| withoutCheckDeprecated <| mkConst constName levels
      checkDeprecatedField lval.getRef constName
      let projFn ← addProjTermInfo lval.getRef projFn
      if lvals.isEmpty then
        let (args, namedArgs) ← addLValArg baseStructName f args namedArgs projFn explicit
        elabAppArgs projFn namedArgs args expectedType? explicit ellipsis
      else
        let (args, namedArgs) ← addLValArg baseStructName f #[] #[] projFn (explicit := false)
        let f ← elabAppArgs projFn namedArgs args (expectedType? := none) (explicit := false) (ellipsis := false)
        loop f lvals
    | LValResolution.localRec baseName fvar =>
      let fvar ← addProjTermInfo lval.getRef fvar
      if lvals.isEmpty then
        let (args, namedArgs) ← addLValArg baseName f args namedArgs fvar explicit
        elabAppArgs fvar namedArgs args expectedType? explicit ellipsis
      else
        let (args, namedArgs) ← addLValArg baseName f #[] #[] fvar (explicit := false)
        let f ← elabAppArgs fvar namedArgs args (expectedType? := none) (explicit := false) (ellipsis := false)
        loop f lvals
  loop f lvals

private def elabAppLVals (f : Expr) (lvals : List LVal) (namedArgs : Array NamedArg) (args : Array Arg)
    (expectedType? : Option Expr) (explicit ellipsis : Bool) : TermElabM Expr := do
  elabAppLValsAux namedArgs args expectedType? explicit ellipsis f lvals

def elabExplicitUnivs (lvls : Array Syntax) : TermElabM (List Level) := do
  lvls.foldrM (init := []) fun stx lvls => return (← elabLevel stx)::lvls

/-!
# Interaction between `errToSorry` and `observing`.

- The method `elabTerm` catches exceptions, logs them, and returns a synthetic sorry (IF `ctx.errToSorry` == true).

- When we elaborate choice nodes (and overloaded identifiers), we track multiple results using the `observing x` combinator.
  The `observing x` executes `x` and returns a `TermElabResult`.

`observing x` does not check for synthetic sorry's, just an exception. Thus, it may think `x` worked when it didn't
if a synthetic sorry was introduced. We decided that checking for synthetic sorrys at `observing` is not a good solution
because it would not be clear to decide what the "main" error message for the alternative is. When the result contains
a synthetic `sorry`, it is not clear which error message corresponds to the `sorry`. Moreover, while executing `x`, many
error messages may have been logged. Recall that we need an error per alternative at `mergeFailures`.

Thus, we decided to set `errToSorry` to `false` whenever processing choice nodes and overloaded symbols.

Important: we rely on the property that after `errToSorry` is set to
false, no elaboration function executed by `x` will reset it to
`true`.
-/

/--
Elaborates the resolutions of a function. The `fns` array is the output of `resolveName'`.
-/
private def elabAppFnResolutions (fRef : Syntax) (fns : List (Expr × Syntax × List Syntax × List Level)) (lvals : List LVal)
    (namedArgs : Array NamedArg) (args : Array Arg) (expectedType? : Option Expr) (explicit ellipsis overloaded : Bool)
    (acc : Array (TermElabResult Expr)) (forceTermInfo : Bool := false) (isDotIdent : Bool := false) :
    TermElabM (Array (TermElabResult Expr)) := do
  let overloaded := overloaded || fns.length > 1
  -- Set `errToSorry` to `false` if `fns` > 1. See comment above about the interaction between `errToSorry` and `observing`.
  withReader (fun ctx => { ctx with errToSorry := fns.length == 1 && ctx.errToSorry }) do
    fns.foldlM (init := acc) fun acc (f, fIdent, fields, projLevels) => do
      let lastIdx := fields.length - 1
      let lvals' := fields.mapIdx fun idx field =>
        let suffix? := if idx == 0       then some <| toName fields else none
        let levels  := if idx == lastIdx then projLevels            else []
        LVal.fieldName field field.getId.getString! levels suffix? fRef
      let s ← observing do
        if isDotIdent then checkDeprecatedDotIdent fIdent f else checkDeprecated fIdent f
        let f ← addTermInfo fIdent f expectedType? (force := forceTermInfo)
        let e ← elabAppLVals f (lvals' ++ lvals) namedArgs args expectedType? explicit ellipsis
        if overloaded then ensureHasType expectedType? e else return e
      return acc.push s
where
  toName (fields : List Syntax) : Name :=
    let rec go
      | []              => .anonymous
      | field :: fields => .mkStr (go fields) field.getId.toString
    go fields.reverse

private def elabAppFnId (fIdent : Syntax) (fExplicitUnivs : List Level) (lvals : List LVal)
    (namedArgs : Array NamedArg) (args : Array Arg) (expectedType? : Option Expr) (explicit ellipsis overloaded : Bool)
    (acc : Array (TermElabResult Expr)) :
    TermElabM (Array (TermElabResult Expr)) := do
  let (n, fRes) ← withRef fIdent <| resolveName' fIdent fExplicitUnivs expectedType?
  if fRes.isEmpty then throwUnknownIdWithSuggestions n
  elabAppFnResolutions fIdent fRes lvals namedArgs args expectedType? explicit ellipsis overloaded acc
where
  throwUnknownIdWithSuggestions (n : Name) := withRef fIdent do
    let env ← getEnv
    -- check for scope errors before trying auto implicits
    if env.isExporting then
      if let [(npriv, _)] ← withoutExporting <| resolveGlobalName (enableLog := false) n then
        throwUnknownNameWithSuggestions (declHint := npriv) n
    if !(← read).autoBoundImplicitForbidden n then
      if (← read).autoBoundImplicitContext.isSome then
        let allowed := autoImplicit.get (← getOptions)
        let relaxed := relaxedAutoImplicit.get (← getOptions)
        match checkValidAutoBoundImplicitName n (allowed := allowed) (relaxed := relaxed) with
          | .ok true => throwAutoBoundImplicitLocal n
          | .ok false => throwUnknownNameWithSuggestions n
          | .error msg => throwUnknownNameWithSuggestions (extraMsg := msg) n
    throwUnknownNameWithSuggestions n

/--
Resolves `(.$id:ident)` using the expected type to infer the namespace for `id`.

To infer a namespace from the expected type, we do the following operations:
- put it into WHNF using `whnfCore`, while consuming annotations
- enter the bodies of pi types
- if the type is of the form `c x₁ ... xₙ` with `c` a constant, then try using `c` as the namespace,
  and if that doesn't work, try unfolding the expression and continuing.
-/
private partial def resolveDottedIdentFn (idRef : Syntax) (id : Name) (explicitUnivs : List Level) (expectedType? : Option Expr) : TermElabM (List (Expr × Syntax × List Syntax × List Level)) := do
  unless id.isAtomic do
    throwError "Invalid dotted identifier notation: The name `{id}` must be atomic"
  tryPostponeIfNoneOrMVar expectedType?
  let some expectedType := expectedType?
    | throwNoExpectedType
  addCompletionInfo <| CompletionInfo.dotId idRef id (← getLCtx) expectedType?
  -- We will check deprecations in `elabAppFnResolutions`.
  withoutCheckDeprecated do
  withForallBody expectedType fun resultType => do
    go resultType expectedType #[]
where
  throwNoExpectedType {α} : TermElabM α := do
    let hint ← match reverseFieldLookup (← getEnv) (id.getString!) with
      | #[] => pure MessageData.nil
      | suggestions =>
        let oneOfThese := if h : suggestions.size = 1 then m!"`{.ofConstName suggestions[0]}" else m!"one of these"
        m!"Using {oneOfThese} would be unambiguous:".hint (suggestions.map fun suggestion => {
          suggestion := mkIdent suggestion
          toCodeActionTitle? := .some (s!"Change to {·}")
          messageData? := .some m!"`{.ofConstName suggestion}`",
        })
    throwNamedError lean.invalidDottedIdent (m!"Invalid dotted identifier notation: The expected type of `.{id}` could not be determined" ++ hint)
  /-- A weak version of forallTelescopeReducing that only uses whnfCore, to avoid unfolding definitions except by `unfoldDefinition?` below. -/
  withForallBody {α} (type : Expr) (k : Expr → TermElabM α) : TermElabM α := do
    let type ← whnfCoreUnfoldingAnnotations type
    if type.isForall then
      forallTelescope type fun _ body => do
        withForallBody body k
    else
      k type
  go (resultType : Expr) (expectedType : Expr) (previousExceptions : Array Exception) : TermElabM (List (Expr × Syntax × List Syntax × List Level)) := do
    let resultType ← instantiateMVars resultType
    let resultTypeFn := resultType.getAppFn
    try
      tryPostponeIfMVar resultTypeFn
      match resultTypeFn with
      | .const declName .. =>
        let env ← getEnv
        if (← isInaccessiblePrivateName declName) then
          throwError "The private declaration `{.ofConstName declName}` is not accessible in the current context"
        -- Recall that the namespace for private declarations is non-private.
        let fullName := privateToUserName declName ++ id
        -- Resolve the name without making use of the current namespace, like in `findMethod?`.
        let candidates := ResolveName.resolveGlobalName env (← getOptions) Name.anonymous (← getOpenDecls) fullName
          |>.filter (fun (_, fieldList) => fieldList.isEmpty)
          |>.map Prod.fst
        if !candidates.isEmpty then
          candidates.mapM fun resolvedName => return (← mkConst resolvedName explicitUnivs, ← getRef, [], [])
        else if let some (fvar, []) ← resolveLocalName fullName then
          unless explicitUnivs.isEmpty do
            throwInvalidExplicitUniversesForLocal fvar
          return [(fvar, ← getRef, [], [])]
        else
          throwUnknownIdentifierAt (← getRef) (declHint := fullName) <| m!"Unknown constant `{.ofConstName fullName}`"
            ++ .note m!"Inferred this name from the expected resulting type of `.{id}`:{indentExpr expectedType}"
      | .sort .. =>
        throwNamedError lean.invalidDottedIdent "Invalid dotted identifier notation: Not supported on type universe{indentExpr resultTypeFn}"
      | _ =>
        if expectedType.getAppFn.isMVar then
          throwNoExpectedType
        else
          throwNamedError lean.invalidDottedIdent "Invalid dotted identifier notation: The expected type of `.{id}`{indentExpr expectedType}\n\
            is not of the form `C ...` or `... → C ...` where C is a constant"
    catch
      | ex@(.error ..) =>
        match (← unfoldDefinition? resultType) with
        | some resultType =>
          withForallBody resultType fun resultType => do
            go resultType expectedType (previousExceptions.push ex)
        | none =>
          previousExceptions.forM fun ex => logException ex
          throw ex
      | ex@(.internal _ _) => throw ex

/--
Adds a `ChoiceResolutionInfo` node for the alternative `chosenAltIdx` of the `choice` node
`choiceStx` to the saved `InfoState` of a successful elaboration candidate.
Since `observing` captures the `InfoState` of each candidate and `applyResult` restores it for
the candidate that is eventually picked, the `ChoiceResolutionInfo` node ends up in the
`InfoTree` if and only if the candidate is picked. `elabAppAux` drops it again from the
candidates it retains for an ambiguity error, where no candidate is picked.
-/
private def addChoiceResolutionInfo (choiceStx : Syntax) (chosenAltIdx : Nat) :
    TermElabResult Expr → TermElabResult Expr
  | .ok e s =>
    if s.meta.core.infoState.enabled then
      let tree := InfoTree.node (.ofChoiceResolutionInfo { stx := choiceStx, chosenAltIdx }) {}
      .ok e { s with meta.core.infoState.trees := s.meta.core.infoState.trees.push tree }
    else
      .ok e s
  | r => r

private partial def elabAppFn (f : Syntax) (lvals : List LVal) (namedArgs : Array NamedArg) (args : Array Arg)
    (expectedType? : Option Expr) (explicit ellipsis overloaded : Bool) (acc : Array (TermElabResult Expr)) : TermElabM (Array (TermElabResult Expr)) := do
  if f.getKind == choiceKind then
    -- Set `errToSorry` to `false` when processing choice nodes. See comment above about the interaction between `errToSorry` and `observing`.
    withReader (fun ctx => { ctx with errToSorry := false }) do
      let mut acc := acc
      for alt in f.getArgs, chosenAltIdx in 0...* do
        let startIdx := acc.size
        acc ← elabAppFn alt lvals namedArgs args expectedType? explicit ellipsis true acc
        -- Record which alternative of the choice node each candidate stems from so that the
        -- `InfoTree` contains the resolution of the choice node for the candidate that is
        -- eventually committed in `applyResult`.
        for candidateIdx in startIdx...acc.size do
          acc := acc.modify candidateIdx (addChoiceResolutionInfo f chosenAltIdx)
      return acc
  else
    let elabFieldName (e field : Syntax) (explicitUnivs : List Level) := do
      let comps := field.identComponents
      let lastIdx := comps.length - 1
      let newLVals := comps.mapIdx fun idx comp =>
        let levels := if idx = lastIdx then explicitUnivs else []
        let suffix? := none -- We use `none` since the field can't be part of a composite name
        LVal.fieldName comp comp.getId.getString! levels suffix? f
      elabAppFn e (newLVals ++ lvals) namedArgs args expectedType? explicit ellipsis overloaded acc
    let elabFieldIdx (e idxStx : Syntax) (explicitUnivs : List Level) := do
      let some idx := idxStx.isFieldIdx?
        | throwError "Internal error: Unexpected field index syntax `{idxStx}`"
      elabAppFn e (LVal.fieldIdx idxStx idx explicitUnivs :: lvals) namedArgs args expectedType? explicit ellipsis overloaded acc
    let elabDottedIdent (id : Syntax) (explicitUnivs : List Level) : TermElabM (Array (TermElabResult Expr)) := do
      let res ← withRef f <| resolveDottedIdentFn id id.getId.eraseMacroScopes explicitUnivs expectedType?
      -- Use (forceTermInfo := true) because we want to record the result of .ident resolution even in patterns
      elabAppFnResolutions f res lvals namedArgs args expectedType? explicit ellipsis overloaded acc
        (forceTermInfo := true) (isDotIdent := true)
    match f with
    | `($(e).$idx:fieldIdx)
    | `($e |>.$idx:fieldIdx) =>
      elabFieldIdx e idx []
    | `($(e).$idx:fieldIdx.{$us,*})
    | `($e |>.$idx:fieldIdx.{$us,*}) =>
      let us ← elabExplicitUnivs us
      elabFieldIdx e idx us
    | `($(e).$field:ident)
    | `($e |>.$field:ident) =>
      elabFieldName e field []
    | `($(e).$field:ident.{$us,*})
    | `($e |>.$field:ident.{$us,*}) =>
      let us ← elabExplicitUnivs us
      elabFieldName e field us
    | `($_:ident@$_:term) =>
      throwError m!"Expected a function, but found the named pattern{indentD f}"
        ++ .note m!"Named patterns `<identifier>@<term>` can only be used when pattern-matching"
    | `($id:ident) => do
      elabAppFnId id [] lvals namedArgs args expectedType? explicit ellipsis overloaded acc
    | `($id:ident.{$us,*}) => do
      let us ← elabExplicitUnivs us
      elabAppFnId id us lvals namedArgs args expectedType? explicit ellipsis overloaded acc
    | `(.$id:ident) => elabDottedIdent id []
    | `(.$id:ident.{$us,*}) =>
      let us ← elabExplicitUnivs us
      elabDottedIdent id us
    | `(@$_:ident)
    | `(@$_:ident.{$_us,*})
    | `(@$(_).$_:fieldIdx)
    | `(@$(_).$_:ident)
    | `(@$(_).$_:ident.{$_us,*})
    | `(@.$_:ident)
    | `(@.$_:ident.{$_us,*}) =>
      elabAppFn (f.getArg 1) lvals namedArgs args expectedType? (explicit := true) ellipsis overloaded acc
    | `(@$_)     => throwUnsupportedSyntax -- invalid occurrence of `@`
    | `(_)       => throwError "A placeholder `_` cannot be used where a function is expected"
    | _ => do
      let catchPostpone := !overloaded
      /- If we are processing a choice node, then we should use `catchPostpone == false` when elaborating terms.
        Recall that `observing` does not catch `postponeExceptionId`. -/
      if lvals.isEmpty && namedArgs.isEmpty && args.isEmpty then
        /- Recall that elabAppFn is used for elaborating atomics terms **and** choice nodes that may contain
          arbitrary terms. If they are not being used as a function, we should elaborate using the expectedType. -/
        let s ← observing do
          if overloaded then
            elabTermEnsuringType f expectedType? catchPostpone
          else
            elabTerm f expectedType?
        return acc.push s
      else
        let s ← observing do
          let f ← elabTerm f none catchPostpone
          let e ← elabAppLVals f lvals namedArgs args expectedType? explicit ellipsis
          if overloaded then ensureHasType expectedType? e else return e
        return acc.push s

/-- Return the successful candidates. Recall we have Syntax `choice` nodes and overloaded symbols when we open multiple namespaces. -/
private def getSuccesses (candidates : Array (TermElabResult Expr)) : TermElabM (Array (TermElabResult Expr)) := do
  let r₁ := candidates.filter fun | EStateM.Result.ok .. => true | _ => false
  if r₁.size ≤ 1 then return r₁
  let r₂ ← candidates.filterM fun
    | .ok e s => do
      if e.isMVar then
        /- Make sure `e` is not a delayed coercion.
           Recall that coercion insertion may be delayed when the type and expected type contains
           metavariables that block TC resolution.
           When processing overloaded notation, we disallow delayed coercions at `e`. -/
        try
          s.restore
          synthesizeSyntheticMVars -- Tries to process pending coercions (and elaboration tasks)
          let e ← instantiateMVars e
          if e.isMVar then
          /- If `e` is still a metavariable, and its `SyntheticMVarDecl` is a coercion, we discard this solution -/
            if let some synDecl ← getSyntheticMVarDecl? e.mvarId! then
              if synDecl.kind matches SyntheticMVarKind.coe .. then
                return false
        catch _ =>
          -- If `synthesizeSyntheticMVars` failed, we just eliminate the candidate.
          return false
      return true
    | _ => return false
  if r₂.size == 0 then
    return r₁
  if r₂.size == 1 then
    return r₂
  /-
  If there are still more than one solution, discard solutions that have pending metavariables.
  We added this extra filter to address regressions introduced after fixing
  `isDefEqStuckEx` behavior at `ExprDefEq.lean`.
  -/
  let r₂ ← candidates.filterM fun
    | .ok _ s => do
      try
        s.restore
        synthesizeSyntheticMVars (postpone := .no)
        return true
      catch _ =>
        return false
    | _ => return false
  if r₂.size == 0 then
    return r₁
  return r₂
/--
  Throw an error message that describes why each possible interpretation for the overloaded notation and symbols did not work.
  We use a nested error message to aggregate the exceptions produced by each failure.
-/
private def mergeFailures (failures : Array (TermElabResult Expr)) : TermElabM α := do
  -- Retain partial `InfoTree` subtrees in an `.ofChoiceInfo` node in case of multiple failures.
  -- This ensures that the language server still has `Info` to work with when multiple overloaded
  -- elaborators fail.
  withInfoContext (mkInfo := pure <| .ofChoiceInfo { elaborator := .anonymous, stx := (← getRef) }) do
    for failure in failures do
      let .error _ s := failure | unreachable!
      if let some tree := s.meta.core.infoState.trees[0]? then
        let ctxTree : InfoTree ← withoutModifyingState do
          s.restore
          let ctx ← CommandContextInfo.save
          return .context (.commandCtx ctx) tree
        pushInfoTree ctxTree
  let exs := failures.map fun | .error ex _ => ex | _ => unreachable!
  throwErrorWithNestedErrors "overloaded" exs

private def elabAppAux (f : Syntax) (namedArgs : Array NamedArg) (args : Array Arg) (ellipsis : Bool) (expectedType? : Option Expr) : TermElabM Expr := do
  let candidates ← elabAppFn f [] namedArgs args expectedType? (explicit := false) (ellipsis := ellipsis) (overloaded := false) #[]
  if h : candidates.size = 1 then
    applyResult candidates[0]
  else
    let successes ← getSuccesses candidates
    if h : successes.size = 1 then
      applyResult successes[0]
    else if successes.size > 1 then
      -- Retain `InfoTree` subtrees in an `.ofChoiceInfo` node in case of ambiguity.
      withInfoContext (mkInfo := pure <| .ofChoiceInfo { elaborator := .anonymous, stx := (← getRef) }) do
        let mut msgs : Array MessageData := #[]
        for success in successes do
          let .ok e s := success | unreachable!
          let (tree?, msg) ← withoutModifyingState do
            s.restore
            let msg ← addMessageContext m!"{e} : {← inferType e}"
            -- Drop the `ChoiceResolutionInfo` of the candidate: no candidate is committed when the
            -- overload is ambiguous, so recording one as picked would be wrong.
            let trees := s.meta.core.infoState.trees.filter fun
              | .node (.ofChoiceResolutionInfo _) _ => false
              | _ => true
            let tree? : Option InfoTree ←
              if !trees.isEmpty then
                let ctx ← CommandContextInfo.save
                pure <| some <| .context (.commandCtx ctx) <|
                  .node (.ofPartialTermInfo { elaborator := .anonymous, stx := (← getRef), lctx := (← getLCtx), expectedType? })
                    trees
              else
                pure none
            return (tree?, msg)
          if let some tree := tree? then
            pushInfoTree tree
          msgs := msgs.push msg
        throwErrorAt f "Ambiguous term{indentD f}\nPossible interpretations:{toMessageList msgs}"
    else
      withRef f <| mergeFailures candidates

/--
  We annotate recursive applications with their `Syntax` node to make sure we can produce error messages with
  correct position information at `WF` and `Structural`. `mkRecAppWithSyntax` stores a copy of the syntax that
  does not reference the input string; otherwise, `Expr` traversals such as hash-consing would visit the whole
  input string once per recursive application. The annotation must be erased before the definition is sent to
  the kernel.
-/
private def annotateIfRec (stx : Syntax) (e : Expr) : TermElabM Expr := do
  if (← read).saveRecAppSyntax then
    let resultFn := e.getAppFn
    if resultFn.isFVar then
      let localDecl ← resultFn.fvarId!.getDecl
      if localDecl.isAuxDecl then
        return mkRecAppWithSyntax e stx
  return e

@[builtin_term_elab app] def elabApp : TermElab := fun stx expectedType? =>
  universeConstraintsCheckpoint do
    let (f, namedArgs, args, ellipsis) ← expandApp stx
    annotateIfRec stx (← elabAppAux f namedArgs args (ellipsis := ellipsis) expectedType?)

private def elabAtom : TermElab := fun stx expectedType? => do
  annotateIfRec stx (← elabAppAux stx #[] #[] (ellipsis := false) expectedType?)

@[builtin_term_elab ident] def elabIdent : TermElab := elabAtom
@[builtin_term_elab namedPattern] def elabNamedPattern : TermElab := elabAtom
@[builtin_term_elab dotIdent] def elabDotIdent : TermElab := elabAtom
@[builtin_term_elab explicitUniv] def elabExplicitUniv : TermElab := elabAtom
@[builtin_term_elab pipeProj] def elabPipeProj : TermElab
  | `($e |>.%$tk$f$[.{$us?,*}]? $args*), expectedType? =>
    universeConstraintsCheckpoint do
      let (namedArgs, args, ellipsis) ← expandArgs args
      let mut stx ← `($e |>.%$tk$f$[.{$us?,*}]?)
      if let (some startPos, some stopPos) := (e.raw.getPos?, f.raw.getTailPos?) then
        stx := ⟨stx.raw.setInfo <| .synthetic (canonical := true) startPos stopPos⟩
      elabAppAux stx namedArgs args (ellipsis := ellipsis) expectedType?
  | _, _ => throwUnsupportedSyntax

@[builtin_term_elab explicit] def elabExplicit : TermElab := fun stx expectedType? =>
  match stx with
  | `(@$_:ident)               => elabAtom stx expectedType?  -- Recall that `elabApp` also has support for `@`
  | `(@$_:ident.{$_us,*})      => elabAtom stx expectedType?
  | `(@$(_).$_:fieldIdx)       => elabAtom stx expectedType?
  | `(@$(_).$_:ident)          => elabAtom stx expectedType?
  | `(@$(_).$_:ident.{$_us,*}) => elabAtom stx expectedType?
  | `(@.$_:ident)              => elabAtom stx expectedType?
  | `(@.$_:ident.{$_us,*})     => elabAtom stx expectedType?
  | `(@($t))                   => elabTerm t expectedType? (implicitLambda := false)   -- `@` is being used just to disable implicit lambdas
  | `(@$t)                     => elabTerm t expectedType? (implicitLambda := false)   -- `@` is being used just to disable implicit lambdas
  | _                          => throwUnsupportedSyntax

@[builtin_term_elab choice] def elabChoice : TermElab := elabAtom
@[builtin_term_elab proj] def elabProj : TermElab := elabAtom

builtin_initialize
  registerTraceClass `Elab.app
  registerTraceClass `Elab.app.args (inherited := true)
  registerTraceClass `Elab.app.propagateExpectedType (inherited := true)
  registerTraceClass `Elab.app.finalize (inherited := true)
  registerTraceClass `Elab.app.elab_as_elim (inherited := true)

end Lean.Elab.Term
