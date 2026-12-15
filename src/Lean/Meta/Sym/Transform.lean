/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module
prelude
public import Lean.Meta.Sym.SymM
public import Lean.Meta.Transform
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.MaxFVar
import Lean.Meta.Sym.Util
namespace Lean.Meta.Sym
open Lean.Meta.Sym.Internal

/--
Runs `k` with the `SymM` invariant checks of `shareCommon` disabled, for passes that establish
these invariants themselves.
-/
public def withoutInvariantChecks (k : SymM α) : SymM α :=
  withReader (fun ctx => { ctx with
    config := { ctx.config with enforceUnfoldReducible := false, enforceFoldProjs := false } }) k

/-- Fills the `maxFVar` cache for `e` and for the types of `xs`. -/
def cacheMaxFVars (xs : Array Expr) (e : Expr) : SymM Unit := do
  discard <| getMaxFVar? e
  for x in xs do
    discard <| getMaxFVar? (← x.fvarId!.getType)

/--
`mkLetFVars (usedLetOnly := usedLetOnly) (generalizeNondepLet := false) xs e` for the let-variables
`xs`, on maximally shared terms.
-/
def mkLetFVarsS (xs : Array Expr) (e : Expr) (usedLetOnly : Bool) : SymM Expr :=
  xs.size.foldRevM (init := e) fun i _ b => do
    let x := xs[i]
    let .ldecl _ _ n t v nondep _ ← x.fvarId!.getDecl | unreachable!
    discard <| getMaxFVar? b
    let b' ← abstractFVars b #[x]
    if usedLetOnly && !b'.hasLooseBVars then
      return b
    mkLetS n t v b' nondep

namespace Transform

structure Context where
  pre : Expr → SymM TransformStep
  post : Expr → SymM TransformStep
  usedLetOnly : Bool

abbrev M := ReaderT Context <| StateRefT (Std.HashMap ExprPtr Expr) SymM

mutual

partial def visit (e : Expr) : M Expr := do
  if let some r := (← get)[{ expr := e : ExprPtr }]? then
    return r
  let r ← withIncRecDepth do
    checkSystem "transform"
    match (← (← read).pre e) with
    | .done e => shareCommonInc e
    | .visit e => visitPost (← visit (← shareCommonInc e))
    | .continue e? =>
      let e ← match e? with
        | some e => shareCommonInc e
        | none => pure e
      match e with
      | .forallE .. => visitForall #[] e
      | .lam .. => visitLambda #[] e
      | .letE .. => visitLet #[] e
      | .app .. => e.withApp fun f args => do
        visitPost (← mkAppNS (← visit f) (← args.mapM visit))
      | .mdata _ b => visitPost (← (e.updateMDataS! (← visit b) : SymM Expr))
      | .proj _ _ b => visitPost (← (e.updateProjS! (← visit b) : SymM Expr))
      | _ => visitPost e
  modify fun cache => cache.insert { expr := e } r
  return r

partial def visitPost (e : Expr) : M Expr := do
  match (← (← read).post e) with
  | .done e => shareCommonInc e
  | .visit e => visit (← shareCommonInc e)
  | .continue e? =>
    match e? with
    | some e => shareCommonInc e
    | none => pure e

partial def visitLambda (fvars : Array Expr) (e : Expr) : M Expr := do
  match e with
  | .lam n d b c =>
    withLocalDeclS n c (← visit (← instantiateRevS d fvars)) fun x =>
      visitLambda (fvars.push x) b
  | e =>
    let b ← visit (← instantiateRevS e fvars)
    cacheMaxFVars fvars b
    visitPost (← mkLambdaFVarsS fvars b)

partial def visitForall (fvars : Array Expr) (e : Expr) : M Expr := do
  match e with
  | .forallE n d b c =>
    withLocalDeclS n c (← visit (← instantiateRevS d fvars)) fun x =>
      visitForall (fvars.push x) b
  | e =>
    let b ← visit (← instantiateRevS e fvars)
    cacheMaxFVars fvars b
    visitPost (← mkForallFVarsS fvars b)

partial def visitLet (fvars : Array Expr) (e : Expr) : M Expr := do
  match e with
  | .letE n t v b nondep =>
    let t ← visit (← instantiateRevS t fvars)
    let v ← visit (← instantiateRevS v fvars)
    withLetDeclS n t v (nondep := nondep) fun x => visitLet (fvars.push x) b
  | e =>
    let b ← visit (← instantiateRevS e fvars)
    visitPost (← mkLetFVarsS fvars b (← read).usedLetOnly)

end

end Transform

/--
`Meta.transform` on a maximally shared term `input`, with maximally shared results. It enters a
binder with `instantiateRevS` and leaves it with `abstractFVars` after filling the `maxFVar` cache
for the result, so that each abstraction skips the subterms of the result that do not mention the
binder. `pre` and `post` may return terms built from maximally shared subterms.
-/
public def transform (input : Expr)
    (pre : Expr → SymM TransformStep := fun _ => return .continue)
    (post : Expr → SymM TransformStep := fun e => return .done e)
    (usedLetOnly := false) : SymM Expr :=
  Transform.visit input |>.run { pre, post, usedLetOnly } |>.run' {}

end Lean.Meta.Sym
