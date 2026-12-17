/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.InferType
import Lean.Meta.Sym.ExprPtr

/-!
Construction of `defeqCongr` casts, which tell the kernel where definitional unfolding is needed
when checking a term against an expected type that differs from its type.
-/

namespace Lean.Meta

namespace DefeqTemplate

structure Binder where
  name   : Name
  type   : Expr
  value? : Option Expr
  bi     : BinderInfo

structure State where
  lctx  : LocalContext
  /-- Free variables for a prefix of the binders entered so far, created when a marker needs them. -/
  fvars : Array Expr := #[]

abbrev M := ReaderT (Array Binder) (StateRefT State MetaM)

def withBinder (b : Binder) (k : M α) : M α := do
  let depth := (← read).size
  let r ← withReader (·.push b) k
  modify fun s => { s with fvars := s.fvars.take depth }
  return r

/-- Wraps `e`, whose loose bound variables refer to the binders entered so far, in `defeqHere`. -/
def mark (e : Expr) : M Expr := do
  let binders ← read
  let mut { lctx, fvars } ← get
  for h : i in [fvars.size:binders.size] do
    let b := binders[i]
    let fvarId ← mkFreshFVarId
    let type := b.type.instantiateRev fvars
    lctx := match b.value? with
      | some v => lctx.mkLetDecl fvarId b.name type (v.instantiateRev fvars)
      | none => lctx.mkLocalDecl fvarId b.name type b.bi
    fvars := fvars.push (mkFVar fvarId)
  set { lctx, fvars : State }
  let (β, u) ← withLCtx lctx (← getLocalInstances) do
    let β ← inferType (e.instantiateRev fvars)
    return (β, ← getLevel β)
  return mkApp2 (mkConst ``defeqHere [u]) (β.abstract fvars) e

/--
Returns `a` with each maximal subterm that differs syntactically from the corresponding subterm
of `e` wrapped in `defeqHere`.

For applications with different heads, `a`'s arguments are compared with the trailing arguments
of `e` and only the function part is marked, as in a recursive call `(below).1 y` against
`f n y`. If one of these arguments has to be marked as a whole, the application is marked as a
whole instead.
-/
partial def go (a e : Expr) : M Expr := do
  if Sym.isSameExpr a e || a == e then return a
  match a, e with
  | .mdata d a', _ => return .mdata d (← go a' e)
  | _, .mdata _ e' => go a e'
  | .app .., .app .. =>
    let f := a.getAppFn
    let n := a.getAppNumArgs
    let as := a.getAppArgs
    let es := e.getAppArgs
    if n == es.size && (Sym.isSameExpr f e.getAppFn || f == e.getAppFn) then
      let mut args := as
      for i in [0:n] do
        args := args.set! i (← go as[i]! es[i]!)
      return mkAppN f args
    else if n < es.size then
      let mut args := as
      for i in [0:n] do
        let arg ← go as[i]! es[es.size - n + i]!
        if arg.isAppOfArity ``defeqHere 2 && Sym.isSameExpr arg.appArg! as[i]! then
          return ← mark a
        args := args.set! i arg
      return mkAppN (← mark f) args
    else
      mark a
  | .lam n d b bi, .lam _ d' b' _ =>
    let d₂ ← go d d'
    return a.updateLambdaE! d₂ (← withBinder ⟨n, d, none, bi⟩ (go b b'))
  | .forallE n d b bi, .forallE _ d' b' _ =>
    let d₂ ← go d d'
    return a.updateForallE! d₂ (← withBinder ⟨n, d, none, bi⟩ (go b b'))
  | .letE n t v b _, .letE _ t' v' b' _ =>
    let t₂ ← go t t'
    let v₂ ← go v v'
    return a.updateLetE! t₂ v₂ (← withBinder ⟨n, t, some v, .default⟩ (go b b'))
  | .proj s i x, .proj s' i' y =>
    if s == s' && i == i' then return a.updateProj! (← go x y) else mark a
  | _, _ => mark a

end DefeqTemplate

/--
Returns `e : aType` as a term of type `expected`, using `defeqCongr` with a template that marks
where `aType` and `expected` differ syntactically.
-/
public def mkDefeqCongr (expected aType e : Expr) : MetaM Expr := do
  if Sym.isSameExpr aType expected || aType == expected then return e
  let tmpl ← (DefeqTemplate.go aType expected).run #[] |>.run' { lctx := ← getLCtx }
  let u ← getLevel expected
  return mkApp3 (mkConst ``defeqCongr [u]) expected tmpl e

end Lean.Meta
