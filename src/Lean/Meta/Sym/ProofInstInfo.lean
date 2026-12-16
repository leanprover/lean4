/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Sym.SymM
import Lean.Meta.Sym.IsClass
import Lean.Meta.Sym.Util
import Lean.Meta.Sym.Eta
import Lean.Meta.LetToHave
import Lean.Meta.WHNF
import Lean.Meta.InferType
namespace Lean.Meta.Sym

/-!
The passes of `preprocessType` traverse the type in de Bruijn form and enter binders without
instantiating them, so that each subterm is visited once. Unfolding a definition with smart
unfolding needs the binders of an open application as local declarations.
-/

namespace UnfoldReducible

/-! Both passes head-beta-reduce the types of `fun` and `∀` binders, as `mkBinding` does. -/

structure Binder where
  name : Name
  type : Expr
  bi : BinderInfo := .default
  value? : Option (Expr × Bool) := none

structure State where
  cache : Std.HashMap (ExprPtr × Nat) Expr := {}
  nextScope : Nat := 1

/-- The enclosing binders, innermost first, and an identifier of the innermost one. -/
abbrev M := ReaderT (List Binder × Nat) (StateRefT State MetaM)

def withBinder (b : Binder) (k : M α) : M α := do
  let scope := (← get).nextScope
  modify fun s => { s with nextScope := scope + 1 }
  withReader (fun (bs, _) => (b :: bs, scope)) k

/-- Runs `k` with the binders `bs`, outermost first, as local declarations after `xs`. -/
def withDecls (bs : List Binder) (xs : Array Expr) (k : Array Expr → MetaM α) : MetaM α :=
  match bs with
  | [] => k xs
  | b :: bs =>
    let type := b.type.instantiateRev xs
    match b.value? with
    | some (v, nondep) =>
      withLetDecl b.name type (v.instantiateRev xs) (nondep := nondep) fun x =>
        withDecls bs (xs.push x) k
    | none => withLocalDecl b.name b.bi type fun x => withDecls bs (xs.push x) k

/-- Runs `k` with the enclosing binders as local declarations. -/
def withBinderDecls (k : Array Expr → MetaM α) : M α := do
  withDecls (← read).1.reverse #[] k

/-- `unfoldReducibleStep` on `e`, whose loose bound variables refer to the enclosing binders. -/
def step (e : Expr) : M (Option Expr) := do
  let .const declName _ := e.getAppFn | return none
  unless isUnfoldReducibleCandidate (← getEnv) declName do return none
  if e.hasLooseBVars && (← getEnv).contains (mkSmartUnfoldingNameFor declName) then
    withBinderDecls fun xs => do
      let .visit r ← unfoldReducibleStep (e.instantiateRev xs) | return none
      return some (r.abstract xs)
  else
    let .visit r ← unfoldReducibleStep e | return none
    return some r

partial def visit (e : Expr) : M Expr := do
  let scope := (← read).2
  let key := ({ expr := e : ExprPtr }, if e.hasLooseBVars then scope else 0)
  if let some r := (← get).cache[key]? then
    return r
  let r ← withIncRecDepth do
    checkSystem "unfoldReducible"
    if let some e' ← step e then
      visit e'
    else match e with
      | .app .. => e.withApp fun f args => return mkAppN (← visit f) (← args.mapM visit)
      | .forallE n d b bi =>
        let d ← visit d
        return e.updateForallE! d.headBeta (← withBinder { name := n, type := d, bi } (visit b))
      | .lam n d b bi =>
        let d ← visit d
        return e.updateLambdaE! d.headBeta (← withBinder { name := n, type := d, bi } (visit b))
      | .letE n t v b nondep =>
        let t ← visit t
        let v ← visit v
        return e.updateLetE! t v (← withBinder { name := n, type := t, value? := some (v, nondep) } (visit b))
      | .mdata _ b => return e.updateMData! (← visit b)
      | .proj _ _ b => return e.updateProj! (← visit b)
      | _ => return e
  modify fun s => { s with cache := s.cache.insert key r }
  return r

end UnfoldReducible

/-- `Sym.unfoldReducible e`. -/
def unfoldReducibleType (e : Expr) : MetaM Expr := do
  if !(← isUnfoldReducibleTarget e) then
    return e
  UnfoldReducible.visit e |>.run ([], 0) |>.run' {}

namespace ZetaReduce

structure Context where
  zetaDelta : Bool
  zetaHave : Bool

abbrev M := ReaderT Context (StateRefT (Std.HashMap ExprPtr Expr) MetaM)

partial def visit (e : Expr) : M Expr := do
  if let some r := (← get)[{ expr := e : ExprPtr }]? then
    return r
  let r ← withIncRecDepth do
    checkSystem "zetaReduce"
    if let .fvar fvarId := e.getAppFn then
      if (← read).zetaDelta then
        if let some value := (← fvarId.findDecl?).bind (·.value?) then
          return ← visit ((← instantiateMVars value).beta e.getAppArgs)
    match e with
    | .letE _ t v b nondep =>
      let t ← visit t
      let v ← visit v
      if !nondep || (← read).zetaHave then
        visit (b.instantiateBetaRevRange 0 1 #[v])
      else
        let b ← visit b
        if b.hasLooseBVar 0 then
          return e.updateLetE! t v b
        else
          return b.lowerLooseBVars 1 1
    | .app .. => e.withApp fun f args => return mkAppN (← visit f) (← args.mapM visit)
    | .forallE _ d b _ => return e.updateForallE! (← visit d).headBeta (← visit b)
    | .lam _ d b _ => return e.updateLambdaE! (← visit d).headBeta (← visit b)
    | .mdata _ b => return e.updateMData! (← visit b)
    | .proj _ _ b => return e.updateProj! (← visit b)
    | _ => return e
  modify fun cache => cache.insert { expr := e } r
  return r

end ZetaReduce

/--
`Meta.zetaReduce e (zetaDelta := zetaDelta) (zetaHave := zetaHave)`: zeta-reduces the `let`s of
`e`, and its `have`s if `zetaHave`. It removes the unused `have`s. With `zetaDelta`, it also
zeta-delta-reduces the free variables of `e`.
-/
def zetaReduce (e : Expr) (zetaDelta : Bool) (zetaHave := true) : MetaM Expr :=
  ZetaReduce.visit e |>.run { zetaDelta, zetaHave } |>.run' {}


/--
Zeta-reduces `type`, except for the `have`s and nondependent `let`s in the domains of its first
`num?` binders (all if `none`), which become `have`s. A backward rule turns these domains into new
goals.
-/
partial def zetaReduceExceptDomainHaves (type : Expr) (num? : Option Nat) (zetaDelta : Bool) : MetaM Expr :=
  go type num? #[] #[]
where
  -- `subst` instantiates the loose bound variables of `type`; `xs` are the binders among them.
  go (type : Expr) (num? : Option Nat) (subst xs : Array Expr) : MetaM Expr := do
    if num? != some 0 then
      match type with
      | .forallE n d b bi =>
        let d ← letToHave (d.instantiateRev subst)
        let d ← zetaReduce d zetaDelta (zetaHave := false)
        return ← withLocalDecl n bi d fun x => go b (num?.map (· - 1)) (subst.push x) (xs.push x)
      | .letE _ _ v b _ => return ← go b num? (subst.push (v.instantiateRev subst)) xs
      | _ => pure ()
    mkForallFVars xs (← zetaReduce (type.instantiateRev subst) (zetaDelta := zetaDelta))

/--
Preprocesses types used for pattern matching and unification. It instantiates assigned
metavariables first, since a metavariable in a pattern is an opaque constant.
`num?` is the number of binders that become pattern variables (all if `none`).
-/
public def preprocessType (type : Expr) (zetaReduceLHSOnly := false) (zetaDelta := false)
    (num? : Option Nat := none) : MetaM Expr := do
  let type ← instantiateMVars type
  let type ← unfoldReducibleType type
  let type ← Core.betaReduce type
  let type ← if zetaReduceLHSOnly then
    forallTelescope type fun xs body => do
      match_expr body with
      | f@Eq α lhs rhs => mkForallFVars xs <| mkApp3 f α (← zetaReduce lhs (zetaDelta := zetaDelta)) rhs
      | f@Iff lhs rhs => mkForallFVars xs <| mkApp2 f (← zetaReduce lhs (zetaDelta := zetaDelta)) rhs
      | _ => zetaReduce type (zetaDelta := zetaDelta)
  else
    zetaReduceExceptDomainHaves type num? zetaDelta
  etaReduceAll type

/--
Analyzes whether the given free variables (aka arguments) are proofs or instances.
Returns `none` if no arguments are proofs or instances.
-/
public def mkProofInstArgInfo? (xs : Array Expr) : MetaM (Option ProofInstInfo) := do
  let mut argsInfo := #[]
  let mut found := false
  for x in xs do
    let type ← Meta.inferType x
    let isInstance := (← isClass? type).isSome
    let isProof ← isProp type
    if isInstance || isProof then
      found := true
    argsInfo := argsInfo.push { isInstance, isProof }
  if found then
    return some { argsInfo }
  else
    return none

/--
Analyzes the type signature of `declName` and returns information about which arguments
are proofs or instances. Returns `none` if no arguments are proofs or instances.
-/
public def mkProofInstInfo? (declName : Name) : MetaM (Option ProofInstInfo) := do
  let info ← getConstInfo declName
  let type ← preprocessType info.type
  forallTelescopeReducing type fun xs _ => mkProofInstArgInfo? xs

/--
Returns information about the type signature of `declName`. It contains information about which arguments
are proofs or instances. Returns `none` if no arguments are proofs or instances.
-/
public def getProofInstInfo? (declName : Name) : SymM (Option ProofInstInfo) := do
  if let some r := (← get).proofInstInfo.find? declName then
    return r
  else
    let r ← mkProofInstInfo? declName
    modify fun s => { s with proofInstInfo := s.proofInstInfo.insert declName r }
    return r

/--
Returns information about the type of the local declaration `fvarId`. It contains information about
which arguments are proofs or instances. Returns `none` if no arguments are proofs or instances.
-/
public def getProofInstInfoOfFVar? (fvarId : FVarId) : SymM (Option ProofInstInfo) := do
  if let some r := (← get).proofInstInfoFVar.find? fvarId then
    return r
  else
    let r ← forallTelescopeReducing (← fvarId.getType) fun xs _ => mkProofInstArgInfo? xs
    modify fun s => { s with proofInstInfoFVar := s.proofInstInfoFVar.insert fvarId r }
    return r

/--
Returns information about which arguments of the function `e` are proofs or instances, see
`getProofInstInfo?` and `getProofInstInfoOfFVar?`. Returns `none` if `e` is neither a constant
nor a local declaration.
-/
public def getProofInstInfoOfExpr? (e : Expr) : SymM (Option ProofInstInfo) := do
  match e with
  | .const declName _ => getProofInstInfo? declName
  | .fvar fvarId => getProofInstInfoOfFVar? fvarId
  | _ => return none -- TODO: if needed

end Lean.Meta.Sym
