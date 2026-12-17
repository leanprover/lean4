/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Sym.SymM
public import Lean.Meta.Transform
import Lean.Util.ForEachExpr
import Lean.Meta.DefeqCongr
public import Lean.Meta.Sym.AlphaShareBuilder
namespace Lean.Meta.Sym
open Lean.Meta.Sym.Internal

/--
Similar to `withLocalDecl`, but the free variable passed to `k` is registered in the
`SymM` share set. Use it when the free variable is substituted into maximally shared
terms, e.g. via `instantiateRevS`.
-/
public def withLocalDeclS [Monad n] [MonadControlT MetaM n] [MonadLiftT SymM n]
    (name : Name) (bi : BinderInfo) (type : Expr) (k : Expr → n α) : n α :=
  withLocalDecl name bi type fun x => do k (← (mkFVarS x.fvarId! : SymM Expr))

/-- `withLetDecl` variant that registers the free variable in the share set. See `withLocalDeclS`. -/
public def withLetDeclS [Monad n] [MonadControlT MetaM n] [MonadLiftT SymM n]
    (name : Name) (type val : Expr) (k : Expr → n α) (nondep := false) : n α :=
  withLetDecl name type val (nondep := nondep) fun x => do k (← (mkFVarS x.fvarId! : SymM Expr))

/--
Instantiates metavariables and applies `shareCommon`, which maintains the `SymM`
invariants enabled in the current configuration (see `Sym.Config`).
-/
public def preprocessExpr (e : Expr) : SymM Expr := do
  -- This function relies on `shareCommon` to unfold reducible constants, so the
  -- corresponding check must not have been disabled (e.g., via `withoutShareCommonChecks`).
  assert! (← getConfig).enforceUnfoldReducible
  shareCommon (← instantiateMVars e)

/--
Helper function that removes gaps, instantiate metavariables, and applies `shareCommon`.
Gaps are `none` cells at `lctx.decls`. In `SymM`, we assume these cells don't exist.
-/
def preprocessLCtx (lctx : LocalContext) : SymM LocalContext := do
  let auxDeclToFullName := lctx.auxDeclToFullName
  let mut fvarIdToDecl := {}
  let mut decls := {}
  let mut index := 0
  for decl in lctx do
    let decl ← match decl with
      | .cdecl _ fvarId userName type bi kind =>
        let type ← preprocessExpr type
        pure <| LocalDecl.cdecl index fvarId userName type bi kind
      | .ldecl _ fvarId userName type value nondep kind =>
        let type ← preprocessExpr type
        let value ← preprocessExpr value
        pure <| LocalDecl.ldecl index fvarId userName type value nondep kind
    index := index + 1
    decls := decls.push (some decl)
    fvarIdToDecl := fvarIdToDecl.insert decl.fvarId decl
  return { fvarIdToDecl, decls, auxDeclToFullName }

/--
`mvarNew` lives in `lctxNew`, which differs from the current local context only in the types of
some hypotheses. Returns a term of the current context that passes these hypotheses to `mvarNew`
through `defeqCongr`. If a `let`-variable or an auxiliary declaration is affected, returns
`mvarNew` unchanged.
-/
def castHyps (lctxNew : LocalContext) (localInsts : LocalInstances) (mvarNew : Expr) : MetaM Expr := do
  let decls := (← getLCtx).foldl (init := #[]) fun ds d => ds.push d
  let changed (d : LocalDecl) : Bool :=
    let d' := lctxNew.get! d.fvarId
    !(isSameExpr d.type d'.type || d.type == d'.type)
  let some i := decls.findIdx? fun d => !d.isAuxDecl && changed d | return mvarNew
  let hs := decls.extract i
  -- Abstracting over an auxiliary declaration would make the proof refer to the declaration
  -- being defined.
  if hs.any fun d => d.isLet || d.isAuxDecl then return mvarNew
  let f ← withLCtx lctxNew localInsts do mkLambdaFVars (hs.map (·.toExpr)) mvarNew
  let args ← hs.mapM fun d => do
    if changed d then mkDefeqCongr (lctxNew.get! d.fvarId).type d.type d.toExpr else pure d.toExpr
  return (mkAppN f args).headBeta

/--
Instantiates assigned metavariables, applies `shareCommon`, and eliminates holes (aka `none` cells)
in the local context.
-/
public def preprocessMVar (mvarId : MVarId) : SymM MVarId := do
  let mvarDecl ← mvarId.getDecl
  let lctx ← preprocessLCtx mvarDecl.lctx
  let type ← preprocessExpr mvarDecl.type
  let mvarNew ← mkFreshExprMVarAt lctx mvarDecl.localInstances type .syntheticOpaque mvarDecl.userName
  mvarId.withContext do
    let proof ← castHyps lctx mvarDecl.localInstances mvarNew
    mvarId.assign (← mkDefeqCongr mvarDecl.type (← inferType proof) proof)
  return mvarNew.mvarId!

/-- Debug helper: throws if any subexpression of `e` is not in the table of maximally shared terms. -/
public def _root_.Lean.Expr.checkMaxShared (e : Expr) (msg := "") : SymM Unit := do
  e.forEach fun e => do
    if let some prev := (← get).share.set.find? { expr := e } then
      unless isSameExpr prev.expr e do
        throwNotMaxShared e
    else
      throwNotMaxShared e
where
  throwNotMaxShared (e : Expr) : SymM Unit := do
    let msg := if msg == "" then msg else s!"[{msg}] "
    throwError "{msg}term is not in the maximally shared table{indentExpr e}"

/-- Debug helper: throws if any subexpression of the goal's target type is not in the table of maximally shared. -/
public def _root_.Lean.MVarId.checkMaxShared (mvarId : MVarId) (msg := "") : SymM Unit := do
  (← mvarId.getDecl).type.checkMaxShared msg

/-- Quick filter for checking whether we can skip `normalizeLevels`. -/
def levelsAlreadyNormalized (e : Expr) : Bool :=
  Option.isNone <| e.find? fun
    | .const _ us => us.any (! ·.isAlreadyNormalizedCheap)
    | .sort u => !u.isAlreadyNormalizedCheap
    | _ => false

/--
Normalizes universe levels in constants and sorts.
-/
public def normalizeLevels (e : Expr) : CoreM Expr := do
  if levelsAlreadyNormalized e then return e
  let pre (e : Expr) := do
    match e with
    | .sort u => return .done <| e.updateSort! u.normalize
    | .const _ us => return .done <| e.updateConst! (us.map Level.normalize)
    | _ => return .continue
  Core.transform e (pre := pre)

public def mkNotS (p : Expr) : SymM Expr := do
  mkAppS (← mkConstS ``Not) p

public def mkAndS (p q : Expr) : SymM Expr := do
  mkAppS₂ (← mkConstS ``And) p q

public def mkOrS (p q : Expr) : SymM Expr := do
  mkAppS₂ (← mkConstS ``Or) p q

public def mkExistsS (u : Level) (α p : Expr) : SymM Expr := do
  mkAppS₂ (← mkConstS ``Exists [u]) α p

end Lean.Meta.Sym
