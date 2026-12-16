/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.AppBuilder
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.LCNF.Bind
public import Lean.Compiler.NeverExtractAttr
import Lean.Meta.CasesInfo
import Lean.Meta.WHNF
import Lean.Compiler.NoncomputableAttr
import Lean.Compiler.LCNF.Util
import Lean.Compiler.LCNF.WithPtrEq
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.Options
import Init.Data.Format.Macro
import Init.Omega
import Lean.OriginalConstKind

namespace Lean.Compiler.LCNF
namespace ToLCNF

/--
Return `true` if `e` is a `lcProof` application.
Recall that we use `lcProof` to erase all nested proofs.
-/
def isLCProof (e : Expr) : Bool :=
  e.isAppOfArity ``lcProof 1

/-- Create the temporary `lcProof` -/
def mkLcProof (p : Expr) :=
  mkApp (mkConst ``lcProof []) p

/--
Auxiliary inductive datatype for constructing LCNF `Code` objects.
The `toLCNF` function maintains a sequence of elements that is eventually
converted into `Code`.
-/
inductive Element where
  | jp  (decl : FunDecl .pure)
  | fun (decl : FunDecl .pure)
  | let (decl : LetDecl .pure)
  | cases (p : Param .pure) (cases : Cases .pure)
  | unreach (p : Param .pure)
  deriving Inhabited

/--
State for `BindCasesM` monad
Mapping from `_alt.<idx>` variables to new join points
-/
abbrev BindCasesM.State := FVarIdMap (FunDecl .pure)

/-- Auxiliary monad for implementing `bindCases` -/
abbrev BindCasesM := StateRefT BindCasesM.State CompilerM

/--
This method returns code that at each exit point of `cases`, it jumps to `jpDecl`.
It is similar to `Code.bind`, but we add special support for `inlineMatcher`.
The `inlineMatcher` function inlines the auxiliary `_match_<idx>` declarations.
To make sure there is no code duplication, `inlineMatcher` creates auxiliary declarations `_alt.<idx>`.
We can say the `_alt.<idx>` declarations are pre join points. For each auxiliary declaration used at
an exit point of `cases`, this method creates an new auxiliary join point that invokes `_alt.<idx>`,
and then jumps to `jpDecl`. The goal is to make sure the auxiliary join point is the only occurrence
of `_alt.<idx>`, then `simp` will inline it.
That is, our goal is to try to promote the pre join points `_alt.<idx>` into a proper join point.
-/
partial def bindCases (jpDecl : FunDecl .pure) (cases : Cases .pure) : CompilerM (Code .pure) := do
  let (alts, s) ← visitAlts cases.alts |>.run {}
  let resultType ← mkCasesResultType alts
  let result := .cases ⟨cases.typeName, resultType, cases.discr, alts⟩
  let result := s.foldl (init := result) fun result _ altJp => .jp altJp result
  return .jp jpDecl result
where
  visitAlts (alts : Array (Alt .pure)) : BindCasesM (Array (Alt .pure)) :=
    alts.mapMonoM (·.mapCodeM go)

  findFun? (f : FVarId) : CompilerM (Option (FunDecl .pure)) := do
    if let some funDecl ← findFunDecl? (pu := .pure) f then
      return funDecl
    else if let some (.fvar f' #[]) ← findLetValue? (pu := .pure) f then
      findFun? f'
    else
      return none

  go (code : Code .pure) : BindCasesM (Code .pure) := do
    match code with
    | .let decl k =>
      if let .return fvarId := k then
        /-
        Check whether the current let-declaration is of the form
        ```
        let _x := _alt.<idx> args
        return _x
        ```
        where `_alt.<idx>` is an auxiliary declaration created by `inlineMatcher`
        -/
        if decl.fvarId == fvarId then
          match decl.value with
          | .fvar f args =>
            let binderName ← getBinderName f
            if binderName.getPrefix == `_alt then
              if let some funDecl ← findFun? f then
                eraseLetDecl decl
                if let some altJp := (← get).get? f then
                  /- We already have an auxiliary join point for `f`, then, we just use it. -/
                  return .jmp altJp.fvarId args
                else
                  /-
                  We have not created a join point for `f` yet.
                  The join point has the form
                  ```
                  jp altJp jpParams :=
                    let _x := f jpParams
                    jmp jpDecl _x
                  ```
                  Then, we replace the current `let`-declaration with `jmp altJp args`
                  -/
                  let mut jpParams := #[]
                  let mut subst : FVarSubst .pure := {}
                  let mut jpArgs := #[]
                  /- Remark: `funDecl.params.size` may be greater than `args.size`. -/
                  for param in funDecl.params[*...args.size] do
                    let type ← replaceExprFVars param.type subst (translator := true)
                    let paramNew ← mkAuxParam type
                    jpParams := jpParams.push paramNew
                    subst := subst.insert param.fvarId (.fvar paramNew.fvarId)
                    jpArgs := jpArgs.push (Arg.fvar paramNew.fvarId)
                  let letDecl ← mkAuxLetDecl (.fvar f jpArgs)
                  let jpValue := .let letDecl (.jmp jpDecl.fvarId #[.fvar letDecl.fvarId])
                  let altJp ← mkAuxJpDecl jpParams jpValue
                  modify fun map => map.insert f altJp
                  return .jmp altJp.fvarId args
          | _ => pure ()
      let k ← go k
      if let some altJp := (← get).get? decl.fvarId then
        -- The new join point depends on this variable. Thus, we must insert it here
        modify fun s => s.erase decl.fvarId
        return .let decl (.jp altJp k)
      else
        return .let decl k
    | .fun decl k => return .fun decl (← go k)
    | .jp decl k =>
      let value ← go decl.value
      let type ← value.inferParamType decl.params
      let decl ← decl.update' type value
      return .jp decl (← go k)
    | .cases c =>
      let alts ← c.alts.mapM fun
        | .alt ctorName params k => return .alt ctorName params (← go k)
        | .default k => return .default (← go k)
      if alts.isEmpty then
        throwError "`Code.bind` failed, empty `cases` found"
      let resultType ← mkCasesResultType alts
      return .cases ⟨c.typeName, resultType, c.discr, alts⟩
    | .return fvarId => return .jmp jpDecl.fvarId #[.fvar fvarId]
    | .jmp .. | .unreach .. => return code

def seqToCode (seq : Array Element) (k : Code .pure) : CompilerM (Code .pure) := do
  go seq seq.size k
where
  go (seq : Array Element) (i : Nat) (c : Code .pure) : CompilerM (Code .pure) := do
    if i > 0 then
      match seq[i-1]! with
      | .jp decl => go seq (i - 1) (.jp decl c)
      | .fun decl => go seq (i - 1) (.fun decl c)
      | .let decl => go seq (i - 1) (.let decl c)
      | .unreach _ =>
        let type ← c.inferType
        eraseCode c
        seq[*...i].forM fun
          | .let decl => eraseLetDecl decl
          | .jp decl | .fun decl => eraseFunDecl decl
          | .cases _ cs => eraseCode (.cases cs)
          | .unreach auxParam => eraseParam auxParam
        return .unreach type
      | .cases auxParam cases =>
        if let .return fvarId := c then
          if auxParam.fvarId == fvarId then
            eraseParam auxParam
            go seq (i - 1) (.cases cases)
          else
            -- `cases` is dead code
            go seq (i - 1) c
        else if auxParam.type.headBeta.isForall then
          /-
          `cases` produces a function. Thus, we create a local function to store
          result instead of a join point that takes a closure.
          -/
          eraseParam auxParam
          let auxFunDecl := ⟨auxParam.fvarId, auxParam.binderName, #[], auxParam.type, .cases cases⟩
          modifyLCtx fun lctx => lctx.addFunDecl auxFunDecl
          let auxFunDecl ← auxFunDecl.etaExpand
          go seq (i - 1) (.fun auxFunDecl c)
        else
          /- Create a join point for `c` and jump to it from `cases` -/
          let jpDecl ← mkAuxJpDecl' auxParam c
          go seq (i - 1) (← bindCases jpDecl cases)
    else
      return c

structure Context where
  /--
  Whether uses of `noncomputable` defs should be ignored; used in contexts that will be erased
  eventually.
  -/
  ignoreNoncomputable : Bool := false
  /--
  The expected type of the expression that is currently being handled if available. This type is
  only used to propagate potential borrow annotations as they are not propagated everywhere by the
  elaborator.
  -/
  expectedType : Option Expr

/--
Key for the LCNF translation cache. `ignoreNoncomputable` is part of the key
because entries cached in irrelevant positions skip the `checkComputable`
check and must not be reused in relevant positions.
-/
structure CacheKey where
  expr : Expr
  expectedType? : Option Expr
  ignoreNoncomputable : Bool
  deriving BEq, Hashable

structure State where
  /-- Local context containing the original Lean types (not LCNF ones). -/
  lctx : LocalContext := {}
  /-- Cache from Lean regular expression to LCNF argument. -/
  cache : PHashMap CacheKey (Arg .pure) := {}
  /--
  Determines whether caching has been disabled due to finding a use of
  a constant marked with `never_extract`.
  -/
  shouldCache : Bool := true
  /-- `toLCNFType` cache -/
  typeCache : Std.HashMap Expr Expr := {}
  /-- isTypeFormerType cache -/
  isTypeFormerTypeCache : Std.HashMap Expr Bool := {}
  /-- LCNF sequence, we chain it to create a LCNF `Code` object. -/
  seq : Array Element := #[]
  /--
  Fields that are type formers must be replaced with `◾`
  in the resulting code. Otherwise, we have data occurring in
  types.
  When converting a `casesOn` into LCNF, we add constructor fields
  that are types and type formers into this set. See `visitCases`.
  -/
  toAny : FVarIdSet := {}

abbrev M := ReaderT Context <| StateRefT State CompilerM

@[inline] def liftMetaM (x : MetaM α) : M α := do
  x.run' { lctx := (← get).lctx }

/-- Add LCNF element to the current sequence -/
def pushElement (elem : Element) : M Unit := do
  modify fun s => { s with seq := s.seq.push elem }

def mkUnreachable (type : Expr) : M (Arg .pure) := do
  let p ← mkAuxParam type
  pushElement (.unreach p)
  return .fvar p.fvarId

def mkAuxLetDecl (e : LetValue .pure) (prefixName := `_x) : M FVarId := do
  match e with
  | .fvar fvarId #[] => return fvarId
  | _ =>
    let letDecl ← mkLetDecl (← mkFreshBinderName prefixName) (← e.inferType) e
    pushElement (.let letDecl)
    return letDecl.fvarId

def letValueToArg (e : LetValue .pure) (prefixName := `_x) : M (Arg .pure) :=
  return .fvar (← mkAuxLetDecl e prefixName)

/-- Create `Code` that executes the current `seq` and then returns `result` -/
def toCode (result : Arg .pure) : M (Code .pure) := do
  match result with
  | .fvar fvarId => seqToCode (← get).seq (.return fvarId)
  | .erased | .type .. =>
    let fvarId ← mkAuxLetDecl .erased
    seqToCode (← get).seq (.return fvarId)

def run (expectedType : Expr) (x : M α) : CompilerM α :=
  x.run { expectedType } |>.run' {}

@[inline]
def withExpectedType (e : Option Expr) (x : M α) : M α :=
  withReader (fun ctx => { ctx with expectedType := e }) do
    x

@[inline]
def withoutExpectedType (x : M α) : M α :=
  withExpectedType none do
    x

/--
Return true iff `type` is `Sort _` or `As → Sort _`.
-/
partial def isTypeFormerType (type : Expr) : M Bool := do
  match quick (← getEnv) type with
  | .true => return true
  | .false => return false
  | .undef =>
    if let some result := (← get).isTypeFormerTypeCache[type]? then
      return result
    let result ← liftMetaM <| Meta.isTypeFormerType type
    modify fun s => { s with isTypeFormerTypeCache := s.isTypeFormerTypeCache.insert type result }
    return result
where
  quick (env : Environment) : Expr → LBool
  | .forallE _ _ b _ => quick env b
  | .mdata _ b => quick env b
  | .letE .. => .undef
  | .sort _ => .true
  | .bvar .. => .false
  | type =>
    match type.getAppFn with
    | .bvar .. => .false
    | .const declName _ =>
      if let some (.inductInfo ..) := env.find? declName then
        .false
      else
        .undef
    | _ => .undef

def withNewScope (x : M α) : M α := do
  let saved ← get
  -- typeCache and isTypeFormerTypeCache are not backtrackable
  let saved := { saved with typeCache := {}, isTypeFormerTypeCache := {} }
  modify fun s => { s with seq := #[] }
  try
    x
  finally
    let saved := { saved with
      typeCache := (← get).typeCache
      isTypeFormerTypeCache := (← get).isTypeFormerTypeCache
    }
    set saved

/--
Replace free variables in `type'` that occur in `toAny` into `◾`.
Recall that we populate `toAny` with the free variable ids of fields that
are type formers. This can happen when we have a field whose type is, for example, `Type u`.
-/
def applyToAny (type : Expr) : M Expr := do
  let toAny := (← get).toAny
  return type.replace fun
    | .fvar fvarId => if toAny.contains fvarId then some anyExpr else none
    | _ => none

def toLCNFType (type : Expr) : M Expr := do
  match (← get).typeCache[type]? with
  | some type' => return type'
  | none =>
    let type' ← liftMetaM <| LCNF.toLCNFType type
    let type' ← applyToAny type'
    modify fun s => { s with typeCache := s.typeCache.insert type type' }
    return type'

def cleanupBinderName (binderName : Name) : CompilerM Name :=
  if binderName.hasMacroScopes then
    let binderName := binderName.eraseMacroScopes
    mkFreshBinderName binderName
  else
    return binderName

/-- Create a new local declaration using a Lean regular type. -/
def mkParam (binderName : Name) (type : Expr) (borrow : Bool := isMarkedBorrowed type) :
    M (Param .pure) := do
  let binderName ← cleanupBinderName binderName
  let type' ← toLCNFType type
  let param ← LCNF.mkParam binderName type' borrow
  modify fun s => { s with lctx  := s.lctx.mkLocalDecl param.fvarId binderName type .default }
  return param

def mkLetDecl (binderName : Name) (type : Expr) (value : Expr) (type' : Expr) (arg : Arg .pure) :
    M (LetDecl .pure) := do
  let binderName ← cleanupBinderName binderName
  let value' ← match arg with
    | .fvar fvarId => pure <| .fvar fvarId #[]
    | .erased | .type .. => pure .erased
  let letDecl ← LCNF.mkLetDecl binderName type' value'
  modify fun s => { s with
    lctx := s.lctx.mkLetDecl letDecl.fvarId binderName type value false
    seq := s.seq.push <| .let letDecl
  }
  return letDecl

def visitLambda (e : Expr) : M (Array (Param .pure) × Expr × Option Expr) := do
  go e #[] #[] (← read).expectedType
where
  go (e : Expr) (xs : Array Expr) (ps : Array (Param .pure)) (eType? : Option Expr) := do
    if let .lam binderName type body _ := e then
      let type := type.instantiateRev xs
      if let some (.forallE _ type' eType _) := eType? then
        let borrow := isMarkedBorrowed type || isMarkedBorrowed type'
        let p ← mkParam binderName type borrow
        -- no need to instantiate eType, we only ever check it for `isMarkedBorrowed`
        go body (xs.push p.toExpr) (ps.push p) (some eType)
      else
        let p ← mkParam binderName type
        go body (xs.push p.toExpr) (ps.push p) none
    else
      return (ps, e.instantiateRev xs, eType?.map (·.instantiateRev xs))

def visitBoundedLambda (e : Expr) (n : Nat) : M (Array (Param .pure) × Expr) :=
  go e n #[] #[]
where
  go (e : Expr) (n : Nat) (xs : Array Expr) (ps : Array (Param .pure)) := do
    if n == 0 then
      return (ps, e.instantiateRev xs)
    else if let .lam binderName type body _ := e then
      let type := type.instantiateRev xs
      let p ← mkParam binderName type
      go body (n-1) (xs.push p.toExpr) (ps.push p)
    else
      return (ps, e.instantiateRev xs)

def mustEtaExpand (env : Environment) (e : Expr) : Bool :=
  if let .const declName _ := e.getAppFn then
    match env.find? declName with
    | some (.recInfo ..) | some (.ctorInfo ..) | some (.quotInfo ..) => true
    | _ => isCasesOnLike env declName || isNoConfusion env declName ||
           env.isProjectionFn declName || declName == ``Eq.ndrec
  else
    false

/--
Eta-expand with `n` lambdas.
-/
def etaExpandNMeta (e : Expr) (n : Nat) : MetaM Expr := do
  if n == 0 then
    return e
  else
    Meta.forallBoundedTelescope (← Meta.inferType e) n fun xs _ =>
      Meta.mkLambdaFVars xs (mkAppN e xs)
/--
Eta-expand with `n` lambdas.
-/
def etaExpandN (e : Expr) (n : Nat) : M Expr := do
  liftMetaM <| etaExpandNMeta e n

def checkComputable (ref : Name) : M Unit := do
  if (← read).ignoreNoncomputable then
    return
  -- `withPtrEq` is `noncomputable` but compiled specially, see `visitWithPtrEq`.
  if ref matches ``Quot.mk | ``Quot.lift | ``withPtrEq || isExtern (← getEnv) ref || (getImplementedBy? (← getEnv) ref).isSome then
    return
  -- The executable code of a recursive definition comes from its `_unsafe_rec` implementation (see
  -- `getDeclInfo?`), so `ref` is noncomputable whenever that implementation is. This case arises in a
  -- `noncomputable section`, where the failure to compile the `_unsafe_rec` version is tolerated and
  -- only that auxiliary is marked `noncomputable`, leaving `ref` itself unmarked.
  if isNoncomputable (← getEnv) ref || isNoncomputable (← getEnv) (mkUnsafeRecName ref) then
    if ref == `Erased.out then
      throwNamedError lean.dependsOnNoncomputable m!"failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'."
    throwNamedError lean.dependsOnNoncomputable m!"failed to compile definition, consider marking it as 'noncomputable' because it depends on '{.ofConstName ref}', which is 'noncomputable'"
  else if getOriginalConstKind? (← getEnv) ref matches some .axiom | some .quot | some .induct | some .thm then
    throwNamedError lean.dependsOnNoncomputable f!"`{ref}` not supported by code generator; consider marking definition as `noncomputable`"

/--
Given a motive `fun ... => ∀ (h₁ : p₁) ... (hₙ : pₙ), ...` where all `pᵢ` are propositions,
returns `min maxArgs n`.
-/
def countProofOverApp (motive : Expr) (maxArgs : Nat) : MetaM Nat := do
  Meta.lambdaTelescope motive fun _ body => do
    Meta.forallTelescope body fun forallVars _ => do
      let n := min maxArgs forallVars.size
      for h : i in 0...n do
        have h : i < min maxArgs forallVars.size := h.2
        unless ← Meta.isProof forallVars[i] do
          return i
      return n

/--
Given `e : ∀ (h₁ : p₁) ... (hₙ : pₙ), b h₁ ... hₙ`,
returns the beta reduced `e (lcProof p₁) ... (lcProof pₙ)`.
-/
def mkProofOverApp (e : Expr) (n : Nat) : MetaM Expr := do
  let mut type ← Meta.inferType e
  if type.getNumHeadForalls < n then
    type ← Meta.forallBoundedTelescope type n Meta.mkForallFVars
  go type n #[]
where
  go (type : Expr) (n : Nat) (vars : Array Expr) : MetaM Expr :=
    match n with
    | 0 => return e.beta vars
    | k + 1 =>
      match type with
      | .forallE _ t b _ =>
        let t := t.instantiateRev vars
        go b k (vars.push (mkLcProof t))
      | .mdata _ type => go type n vars
      | _ => Meta.throwFunctionExpected (e.beta vars)

/--
Eta reduce implicits. We use this function to eliminate introduced by the implicit lambda feature,
where it generates terms such as `fun {α} => ReaderT.pure`
-/
partial def etaReduceImplicit (e : Expr) : Expr :=
  match e with
  | .lam _ d b bi =>
    if bi.isImplicit then
      let b' := etaReduceImplicit b
      match b' with
      | .app f (.bvar 0) =>
        if !f.hasLooseBVar 0 then
          f.lowerLooseBVars 1 1
        else
          e.updateLambdaE! d b'
      | _ => e.updateLambdaE! d b'
    else
      e
  | _ => e

def litToValue (lit : Literal) : LitValue :=
  match lit with
  | .natVal val => .nat val
  | .strVal val => .str val
  | .byteArrayVal val => .byteArray val

def constantReplacer (e : Expr) : M (Option Expr) := do
  e.withApp fun fn args => do
    if let some e ← replaceUnsafeRecName fn args then return some e
    if let some e ← inlineMatcher e fn args then return some e
    if let some e ← csimp fn args then return some e
    if let some e ← macroInline fn args then return some e
    return none
where
  replaceUnsafeRecName (fn : Expr) (args : Array Expr) : M (Option Expr) := do
    let .const declName us := fn | return none
    let some safeDeclName := isUnsafeRecName? declName | return none
    return some <| mkAppN (.const safeDeclName us) args

  macroInline (fn : Expr) (args : Array Expr) : M (Option Expr) := do
    let .const declName us := fn | return none
    unless hasMacroInlineAttribute (← getEnv) declName do return none
    let val ← Core.instantiateValueLevelParams (← getConstInfo declName) us
    return some <| val.beta args

  csimp (fn : Expr) (args : Array Expr) : M (Option Expr) := do
    if let some fn ← CSimp.replaceConstant? (← getEnv) fn then
      return some <| mkAppN fn args
    else
      return none

  inlineMatcher (e : Expr) (fn : Expr) (args : Array Expr) : M (Option Expr) := do
    let .const declName us := fn | return none
    if let some info ← Meta.getMatcherInfo? declName then
      let numArgs := args.size
      if numArgs < info.arity then
        etaExpandN e (info.arity - numArgs)
      else
        let overappliedArgs := args[info.arity...*].toArray
        let mut args := args[0...info.arity].toArray
        let altNumParams := info.altNumParams
        let rec aux (i : Nat) (args : Array Expr) (letFVars : Array Expr) : MetaM Expr := do
          if h : i < altNumParams.size then
            let altIdx := i + info.getFirstAltPos
            let numParams := altNumParams[i]
            let alt ← normalizeAlt args[altIdx]! numParams
            Meta.withLetDecl (← mkFreshUserName `_alt) (← Meta.inferType alt) alt fun altFVar =>
              aux (i+1) (args.set! altIdx altFVar) (letFVars.push altFVar)
          else
            let info ← getConstInfo declName
            let value := (← Core.instantiateValueLevelParams info us).beta args
            Meta.mkLetFVars letFVars value
        let inlined ← liftMetaM <| aux 0 args #[]
        return some <| mkAppN inlined overappliedArgs
    else if ← Meta.isMatcherLike declName then
      let info ← getConstInfo declName
      let value ← Core.instantiateValueLevelParams info us
      /-
      Currently the only declarations that are "matcher like" are `match_on_same_ctor.het`, for them
      each alternative is used uniquely so we can just beta reduce without introducing code
      duplication. If more "matcher like" things are introduced we might have to extend this with a
      generalized notion of matcher information.
      -/
      return some <| value.beta args
    else
      return none

  normalizeAlt (e : Expr) (numParams : Nat) : MetaM Expr :=
    Meta.lambdaTelescope e fun xs body => do
      if xs.size == numParams then
        return e
      else if xs.size > numParams then
        let body ← Meta.mkLambdaFVars xs[numParams...*] body
        let body ← Meta.withLetDecl (← mkFreshUserName `_k) (← Meta.inferType body) body fun x => Meta.mkLetFVars #[x] x
        Meta.mkLambdaFVars xs[*...numParams] body
      else
        Meta.mkLambdaFVars xs (← etaExpandNMeta body (numParams - xs.size))

/--
Put the given expression in `LCNF`.

- Nested proofs are replaced with `lcProof`-applications.
- Eta-expand applications of declarations that satisfy `shouldEtaExpand`.
- Put computationally relevant expressions in A-normal form.
-/
public partial def toLCNF (e : Expr) (eType : Expr) : CompilerM (Code .pure) := do
  run eType do toCode (← visit e)
where
  visitCore (e : Expr) : M (Arg .pure) := withIncRecDepth do
    let eType? := (← read).expectedType
    let ignoreNoncomputable := (← read).ignoreNoncomputable
    let key : CacheKey := { expr := e, expectedType? := eType?, ignoreNoncomputable }
    if let some arg := (← get).cache.find? key then
      return arg
    let r : Arg .pure ← match e with
      | .app ..      => visitApp e
      | .const ..    => visitApp e
      | .proj s i e  => visitProj s i e
      | .mdata d e   => visitMData d e
      | .lam ..      => visitLambda e
      | .letE ..     => visitLet e #[]
      | .lit lit     => visitLit lit
      | .fvar fvarId => if (← get).toAny.contains fvarId then pure .erased else pure (.fvar fvarId)
      | .forallE .. | .mvar .. | .bvar .. | .sort ..  => unreachable!
    modify fun s => if s.shouldCache then { s with cache := s.cache.insert key r } else s
    return r

  visit (e : Expr) : M (Arg .pure) := withIncRecDepth do
    if isLCProof e then
      return .erased
    let type ← liftMetaM <| Meta.inferType e
    if (← liftMetaM <| Meta.isProp type) then
      /- We erase proofs. -/
      return .erased
    if (← isTypeFormerType type) then
      /-
      We erase type formers unless they occur as application arguments.
      Recall that we usually do not generate code for functions that return type,
      by this branch can be reachable if we cannot establish whether the function produces a type or not.
      -/
      return .erased
    visitCore e

  visitLit (lit : Literal) : M (Arg .pure) :=
    letValueToArg (.lit (litToValue lit))

  visitAppArg (e : Expr) : M (Arg .pure) := do
    if isLCProof e then
      return .erased
    let type ← liftMetaM <| Meta.inferType e
    if (← liftMetaM <| Meta.isProp type) then
      /- We erase proofs. -/
      return .erased
    if (← isTypeFormerType type) then
      /- Predicates are erased (e.g., `Eq`) -/
      if isPredicateType (← toLCNFType type) then
        return .erased
      else
        /- Types and Type formers are not put into A-normal form -/
        return .type (← toLCNFType e)
    else
      visitCore e

  /-- Giving `f` a constant `.const declName us`, convert `args` into `args'`, and return `.const declName us args'` -/
  visitAppDefaultConst (f : Expr) (args : Array Expr) : M (Arg .pure) := do
    let env ← getEnv
    let .const declName us := f | unreachable!
    -- A recursor reference reaching this fallback had no structural translation (special-cased
    -- recursors like `Eq.rec` and `casesOn` never reach it, `csimp` replacements were applied
    -- above) and is only satisfiable when an implementation is available: extern/implemented_by,
    -- already compiled (e.g. `Mathlib.Util.CompileInductive` directly compiles same-module
    -- `recOn`/`brecOn`, imported ones are visible through their module's entries), or still
    -- postponed (the dependency resume in `PassManager.run` forces those after `toDecl`).
    -- Otherwise fail here, during `toDecl`, so contexts interpreting compilation failures
    -- (`noncomputable section`) observe the failure even under postponed compilation. Without
    -- postponement, the later phases report it.
    unless (← read).ignoreNoncomputable || !(← compiler.postponeCompile.getM) do
      if isRecOnRecursor env declName || isBRecOnRecursor env declName
          || (env.find? declName |>.any (· matches .recInfo ..)) then
        unless isExtern env declName || (getImplementedBy? env declName).isSome
            || (← getBaseDecl? declName).isSome
            || (postponedCompileDeclsExt.getState env |>.contains declName) do
          throwError f!"code generator does not support recursor `{declName}` yet, consider using 'match ... with' and/or structural recursion"
    let args ← args.mapM (withoutExpectedType do visitAppArg ·)
    if hasNeverExtractAttribute env declName then
      modify fun s => {s with shouldCache := false }
    letValueToArg <| .const declName us args

  /-- Eta expand if under applied, otherwise apply k -/
  etaIfUnderApplied (e : Expr) (arity : Nat) (k : M (Arg .pure)) : M (Arg .pure) := do
    let numArgs := e.getAppNumArgs
    if numArgs < arity then
      visit (← etaExpandN e (arity - numArgs))
    else
      k

  /--
  If `args.size == arity`, then just return `app`.
  Otherwise return
  ```
  let k := app
  k args[arity...*]
  ```
  -/
  mkOverApplication (app : (Arg .pure)) (args : Array Expr) (arity : Nat) : M (Arg .pure) := do
    if args.size == arity then
      return app
    else
      match app with
      | .fvar f =>
        let mut argsNew := #[]
        for h : i in arity...args.size do
          argsNew := argsNew.push (← visitAppArg args[i])
        letValueToArg <| .fvar f argsNew
      | .erased | .type .. => return .erased

  /--
  Visit a `matcher`/`casesOn` alternative.
  -/
  visitAlt (casesAltInfo : CasesAltInfo) (e : Expr) (nproofs : Nat) : M (Expr × (Alt .pure)) := do
    withNewScope do
    match casesAltInfo with
    | .default numHyps =>
      let c ← toCode (← visit (← liftMetaM <| mkProofOverApp e (numHyps + nproofs)))
      let altType ← c.inferType
      return (altType, .default c)
    | .ctor ctorName numParams =>
      let mut (ps, e) ← withoutExpectedType do
        visitBoundedLambda e numParams
      if ps.size < numParams then
        e ← etaExpandN e (numParams - ps.size)
        let (ps', e', _) ← withoutExpectedType do
          ToLCNF.visitLambda e
        ps := ps ++ ps'
        e := e'
      /-
      Insert the free variable ids of fields that are type formers into `toAny`.
      Recall that we do not want to have "data" occurring in types.
      -/
      ps ← ps.mapM fun p => do
        let type ← inferType p.toExpr
        if (← isTypeFormerType type) then
          modify fun s => { s with toAny := s.toAny.insert p.fvarId }
        /-
        Recall that we may have dependent fields. Example:
        ```
        | ctor (α : Type u) (as : List α) => ...
        ```
        and we must use `applyToAny` to make sure the field `α` (which is data) does
        not occur in the type of `as : List α`.
        -/
        p.update (← applyToAny p.type)
      let c ← toCode (← visit (← liftMetaM <| mkProofOverApp e nproofs))
      let altType ← c.inferType
      return (altType, .alt ctorName ps c)

  visitCases (casesInfo : CasesInfo) (e : Expr) : M (Arg .pure) :=
    etaIfUnderApplied e casesInfo.arity do
      let args := e.getAppArgs
      let nproofs ← liftMetaM <| countProofOverApp args[casesInfo.motivePos]! (args.size - casesInfo.arity)
      let arity := casesInfo.arity + nproofs
      let mut resultType ← toLCNFType (← liftMetaM do Meta.inferType (mkAppN e.getAppFn args[*...arity]))
      let typeName := casesInfo.indName
      let .inductInfo indVal ← getConstInfo typeName | unreachable!
      if casesInfo.numAlts == 0 then
        /- `casesOn` of an empty type. -/
        mkUnreachable resultType
      else if ← Meta.MetaM.run' <| Meta.isInductivePredicateVal indVal then
        assert! casesInfo.numAlts == 1
        let numParams := indVal.numParams
        let numIndices := indVal.numIndices
        let .ctorInfo ctorVal ← getConstInfo indVal.ctors[0]! | unreachable!
        let .ctor _ numCtorFields := casesInfo.altNumParams[0]! | unreachable!
        let fieldArgs : Array Expr ←
          Meta.MetaM.run' <| Meta.forallTelescope ctorVal.type fun params indApp => do
            let ⟨indAppF, indAppArgs⟩ := indApp.getAppFnArgs
            assert! indAppF == typeName
            -- TODO: We only use `toArray` so that we get access to `findIdx?`. Remove
            -- this when that changes.
            let indexArgs := indAppArgs[numParams...*].toArray

            let mut fieldArgs := .emptyWithCapacity numCtorFields
            for i in *...numCtorFields do
              let p := params[numParams + i]!
              let fieldArg ← if let some indexIdx := indexArgs.findIdx? (· == p) then
                pure args[numParams + 1 + indexIdx]!
              else
                pure <| mkLcProof (← p.fvarId!.getType)
              fieldArgs := fieldArgs.push fieldArg
            return fieldArgs
        let f := args[casesInfo.altsRange.lower]!
        if args.size == casesInfo.arity then
          visit (mkAppN f fieldArgs)
        else
          withoutExpectedType do
            let result ← visit (← liftMetaM <| mkProofOverApp (mkAppN f fieldArgs) nproofs)
            mkOverApplication result args arity
      else
        let mut alts := #[]
        let discr ← withoutExpectedType do
          visitAppArg args[casesInfo.discrPos]!
        let discrFVarId ← match discr with
          | .fvar discrFVarId => pure discrFVarId
          | .erased | .type .. => mkAuxLetDecl .erased
        for i in casesInfo.altsRange, numParams in casesInfo.altNumParams do
          let (altType, alt) ← visitAlt numParams args[i]! nproofs
          resultType := joinTypes altType resultType
          alts := alts.push alt
        let cases := ⟨typeName, resultType, discrFVarId, alts⟩
        let auxDecl ← mkAuxParam resultType
        pushElement (.cases auxDecl cases)
        let result := .fvar auxDecl.fvarId
        withoutExpectedType do
          mkOverApplication result args arity

  visitCtor (arity : Nat) (e : Expr) : M (Arg .pure) :=
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let f := e.getAppFn
      let args := e.getAppArgs
      let env ← getEnv
      let .const declName us := f | unreachable!
      let ctorInfo? ← isCtor? declName
      let args ← args.mapIdxM fun idx arg =>
        -- We can rely on `toMono` erasing ctor params eventually; we do not do so here so that type
        -- inference on the value is preserved.
        withReader (fun ctx =>
            { ctx with ignoreNoncomputable := ctx.ignoreNoncomputable || ctorInfo?.any (idx < ·.numParams) }) do
          visitAppArg arg
      if hasNeverExtractAttribute env declName then
        modify fun s => {s with shouldCache := false }
      letValueToArg <| .const declName us args

  visitQuotLift (e : Expr) : M (Arg .pure) := do
    let arity := 6
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let mut args := e.getAppArgs
      let α ← visitAppArg args[0]!
      let r ← visitAppArg args[1]!
      let f ← visitAppArg args[3]!
      let q ← visitAppArg args[5]!
      let .const _ [u, _] := e.getAppFn | unreachable!
      let invq ← mkAuxLetDecl (.const ``Quot.lcInv [u] #[α, r, q])
      match f with
      | .erased => return .erased
      | .type _ => unreachable!
      | .fvar fvarId => mkOverApplication (← letValueToArg <| .fvar fvarId #[.fvar invq]) args arity

  visitEqRec (e : Expr) : M (Arg .pure) :=
    let arity := 6
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let args := e.getAppArgs
      let minor := if e.isAppOf ``Eq.rec || e.isAppOf ``Eq.ndrec then args[3]! else args[5]!
      let minor ← visit minor
      mkOverApplication minor args arity

  visitHEqRec (e : Expr) : M (Arg .pure) :=
    let arity := 7
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let args := e.getAppArgs
      let minor := if e.isAppOf ``HEq.rec || e.isAppOf ``HEq.ndrec then args[3]! else args[6]!
      let minor ← visit minor
      mkOverApplication minor args arity

  visitFalseRec (e : Expr) : M (Arg .pure) :=
    let arity := 2
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let type ← toLCNFType (← liftMetaM do Meta.inferType e)
      mkUnreachable type

  visitLcUnreachable (e : Expr) : M (Arg .pure) :=
    let arity := 1
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let type ← toLCNFType (← liftMetaM do Meta.inferType e)
      mkUnreachable type

  visitAndIffRecCore (e : Expr) (minorPos : Nat) : M (Arg .pure) :=
    let arity := 5
    withoutExpectedType do
    etaIfUnderApplied e arity do
      let args := e.getAppArgs
      let ha := mkLcProof args[0]! -- We should not use `lcErased` here since we use it to create a pre-LCNF Expr.
      let hb := mkLcProof args[1]!
      let minor := args[minorPos]!
      let minor := minor.beta #[ha, hb]
      visit (mkAppN minor args[arity...*])

  visitNoConfusion (e : Expr) : M (Arg .pure) := do
    let .const declName _ := e.getAppFn | unreachable!
    let info := getNoConfusionInfo (← getEnv) declName
    let typeName := declName.getPrefix
    withoutExpectedType do
    etaIfUnderApplied e info.arity do
      let args := e.getAppArgs
      let visitMajor (numNonPropFields : Nat) := do
        etaIfUnderApplied e (info.arity+1) do
          let major := args[info.arity]!
          let major ← expandNoConfusionMajor major numNonPropFields
          let major := mkAppN major args[(info.arity+1)...*]
          visit major

      match info with
      | .regular _ lhsPos rhsPos =>
        let lhs ← liftMetaM do Meta.whnf args[lhsPos]!
        let rhs ← liftMetaM do Meta.whnf args[rhsPos]!
        let lhs ← liftMetaM lhs.toCtorIfLit
        let rhs ← liftMetaM rhs.toCtorIfLit
        match (← liftMetaM <| Meta.isConstructorApp? lhs), (← liftMetaM <| Meta.isConstructorApp? rhs) with
        | some lhsCtorVal, some rhsCtorVal =>
          if lhsCtorVal.name == rhsCtorVal.name then
            let numNonPropFields ← liftMetaM <| Meta.forallTelescope lhsCtorVal.type fun params _ =>
              params[lhsCtorVal.numParams...*].foldlM (init := 0) fun n param => do
                let type ← param.fvarId!.getType
                return if !(← Meta.isProp type) then n + 1 else n
            visitMajor numNonPropFields
          else
            let type ← toLCNFType (← liftMetaM <| Meta.inferType e)
            mkUnreachable type
        | _, _ =>
          throwError "code generator failed, unsupported occurrence of `{.ofConstName declName}`"
      | .perCtor _ numNonPropFields =>
        visitMajor numNonPropFields

  expandNoConfusionMajor (major : Expr) (numFields : Nat) : M Expr := do
    match numFields with
    | 0 => return major
    | n+1 =>
      if let .lam _ d b _ := major then
        let proof := mkLcProof d
        expandNoConfusionMajor (b.instantiate1 proof) n
      else
        expandNoConfusionMajor (← etaExpandN major (n+1)) (n+1)

  /-- Checks the type at which `withPtrEq` is used and replaces it with `withPtrEqUnsafe`. -/
  visitWithPtrEq (e : Expr) : M (Arg .pure) :=
    -- Expanding only the implicit type argument would be undone by `etaReduceImplicit`.
    etaIfUnderApplied e 5 do
      let .const _ us := e.getAppFn | unreachable!
      let args := e.getAppArgs
      liftMetaM <| checkWithPtrEqType args[0]!
      visitCore (mkAppN (.const ``withPtrEqUnsafe us) args)

  visitProjFn (projInfo : ProjectionFunctionInfo) (e : Expr) : M (Arg .pure) := do
    let typeName := projInfo.ctorName.getPrefix
    if isRuntimeBuiltinType typeName then
      let numArgs := e.getAppNumArgs
      let arity := projInfo.numParams + 1
      if numArgs < arity then
        visit (← etaExpandN e (arity - numArgs))
      else
        visitAppDefaultConst e.getAppFn e.getAppArgs
    else
      let .const declName us := e.getAppFn | unreachable!
      let info ← getConstInfo declName
      let f ← Core.instantiateValueLevelParams info us
      visit (f.beta e.getAppArgs)

  visitApp (e : Expr) : M (Arg .pure) := do
    if let some e ← constantReplacer e then
      visitCore e
    else
      visitAppCore e

  visitAppCore (e : Expr) : M (Arg .pure) := do
    if let .const declName us := e.getAppFn then
      checkComputable declName
      if declName == ``Quot.lift then
        visitQuotLift e
      else if declName == ``Quot.mk then
        visitCtor 3 e
      else if declName == ``Eq.rec || declName == ``Eq.recOn || declName == ``Eq.ndrec then
        visitEqRec e
      else if declName == ``HEq.rec || declName == ``HEq.ndrec then
        visitHEqRec e
      else if declName == ``And.rec || declName == ``Iff.rec then
        visitAndIffRecCore e (minorPos := 3)
      else if declName == ``False.rec || declName == ``Empty.rec then
        visitFalseRec e
      else if declName == ``lcUnreachable then
        visitLcUnreachable e
      else if declName == ``withPtrEq then
        visitWithPtrEq e
      else if let some casesInfo ← getCasesInfo? declName then
        visitCases casesInfo e
      else if let some arity ← getCtorArity? declName then
        visitCtor arity e
      else if isNoConfusion (← getEnv) declName then
        visitNoConfusion e
      else if let some projInfo ← getProjectionFnInfo? declName then
        visitProjFn projInfo e
      else
        e.withApp visitAppDefaultConst
    else
      e.withApp fun f args => do
        match (← withoutExpectedType do visit f) with
        | .erased | .type .. => return .erased
        | .fvar fvarId =>
          let args ← args.mapM (withoutExpectedType do visitAppArg ·)
          letValueToArg <| .fvar fvarId args

  visitLambda (e : Expr) : M (Arg .pure) := do
    let b := etaReduceImplicit e
    /-
    Note: we don't want to eta-reduce arbitrary lambda expressions since it can
    affect the current inline heuristics. For example, suppose that `foo` is marked
    as `[inline]`. If we eta-reduce
    ```
    let f := fun b => foo a b
    ```
    we obtain the LCNF
    ```
    let f := foo a
    ```
    which will be inlined everywhere in the current implementation, if we don't eta-reduce,
    we obtain
    ```
    fun f b := foo a
    ```
    which will inline foo in the body of `f`, but will only inline `f` if it is small.
    -/
    if !b.isLambda && !mustEtaExpand (← getEnv) b then
      /-
      We use eta-reduction to make sure we avoid the overhead introduced by
      the implicit lambda feature when declaring instances.
      Example: `fun {α} => ReaderT.pure
      -/
      visit b
    else
      let funDecl ← withNewScope do
        let (ps, e, eType?) ← ToLCNF.visitLambda e
        let e ← withExpectedType eType? do
          visit e
        let c ← toCode e
        mkAuxFunDecl ps c
      pushElement (.fun funDecl)
      return .fvar funDecl.fvarId

  visitMData (_mdata : MData) (e : Expr) : M (Arg .pure) := do
    visit e

  visitProj (s : Name) (i : Nat) (e : Expr) : M (Arg .pure) := do
    if isRuntimeBuiltinType s then
      let structInfo := getStructureInfo (← getEnv) s
      let projExpr ← liftMetaM <| Meta.mkProjection e structInfo.fieldNames[i]!
      visitApp projExpr
    else
      match (← withoutExpectedType do visit e) with
      | .erased | .type .. => return .erased
      | .fvar fvarId => letValueToArg <| .proj s i fvarId

  visitLet (e : Expr) (xs : Array Expr) : M (Arg .pure) := do
    match e with
    | .letE binderName type value body _ =>
      let type := type.instantiateRev xs
      let value := value.instantiateRev xs
      if (← (liftMetaM <| Meta.isProp type) <||> isTypeFormerType type) then
        visitLet body (xs.push value)
      else
        let type' ← toLCNFType type
        let value' ← withExpectedType type' do
          visit value
        let letDecl ← mkLetDecl binderName type value type' value'
        visitLet body (xs.push (.fvar letDecl.fvarId))
    | _ =>
      let e := e.instantiateRev xs
      visit e

end ToLCNF

export ToLCNF (toLCNF)

end Lean.Compiler.LCNF
