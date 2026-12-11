/-
Copyright (c) 2022 Siddhartha Gadgil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Mario Carneiro, Kim Morrison
-/
module
prelude
public import Lean.Meta.Reduce
public import Lean.Meta.Tactic.Apply
public import Lean.Meta.Tactic.Replace
public import Lean.Meta.DiscrTree.Main
import Lean.Meta.AppBuilder
public section

/-!
# `symm` tactic

This implements the `symm` tactic, which can apply symmetry theorems to either the goal or a
hypothesis.
-/

open Lean Meta

namespace Lean.Meta.Symm

/-- Environment extensions for symm lemmas -/
builtin_initialize symmExt :
    SimpleScopedEnvExtension (Name × Array DiscrTree.Key) (DiscrTree Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun dt (n, ks) => dt.insertKeyValue ks n
    initial := {}
  }

/--
Tags symmetry lemmas to be used by the `symm` tactic.

A symmetry lemma should be of the form `r x y → r y x` where `r` is an arbitrary relation.
-/
@[builtin_doc]
builtin_initialize registerBuiltinAttribute {
  name := `symm
  descr := "symmetric relation"
  add := fun decl _ kind => MetaM.run' do
    let declTy := (← getConstInfo decl).type
    let (xs, _, targetTy) ← withReducible <| forallMetaTelescopeReducing declTy
    let fail := throwError
      "@[symm] attribute only applies to lemmas proving x ∼ y → y ∼ x, got {declTy}"
    let some _ := xs.back? | fail
    let targetTy ← reduce targetTy
    let .app (.app rel _) _ := targetTy | fail
    let key ← withReducible <| DiscrTree.mkPath rel
    symmExt.add (decl, key) kind
}

/--
This error is a consistency check. It should not fire unless `@[symm]` erroneously admitted the lemma.
-/
private def throwInvalidSymmLemma {α} (lem : Name) : MetaM α :=
  throwError m!"Invalid symmetry lemma `{.ofConstName lem}`. (Please report this issue.)"

end Lean.Meta.Symm

open Lean.Meta.Symm

namespace Lean.Expr

/-- Return the symmetry lemmas that match the target type. -/
def getSymmLems (tgt : Expr) : MetaM (Array Name) := do
  let .app (.app rel _) _ := tgt
    | throwError "Symmetry lemmas only apply to binary relations, not{indentExpr tgt}"
  (symmExt.getState (← getEnv)).getMatch rel

private def postprocessSymmArgs (lem : Name) (g? : Option MVarId)
    (xs : Array Expr) (bis : Array BinderInfo) : MetaM (Option MessageData) := do
  try
    synthAppInstances `symm g? xs bis (synthAssignedInstances := true) (allowSynthFailures := false)
  catch ex =>
    return m!"Cannot apply symmetry lemma `{.ofConstName lem}`: {ex.toMessageData}"
  unless ← xs.allM (fun g => g.mvarId!.isAssigned) do
    return m!"Cannot solve for all arguments of symmetry lemma `{.ofConstName lem}`."
  return none

private def throwSymmErrors {α} (errors : Array MessageData) (tgt : Expr) : MetaM α := do
  if errors.isEmpty then
    throwError m!"No applicable symmetry lemma found for{indentExpr tgt}"
      ++ .note m!"Additional symmetry lemmas can be registered using the `[symm]` attribute"
  else
    throwError MessageData.joinSep errors.toList "\n\n"

/--
Given a term `e : a ~ b`, construct a term of type `b ~ a` using `@[symm]` lemmas.

If `synthInstances` is true (default: true), then tries synthesizing instance arguments and
then checks that every argument is solved for. Otherwise, if it is false, no synthesis or checking
is done — the resulting lemma may have new metavariables that the caller must solve for.
-/
def applySymm (e : Expr) (synthInstances : Bool := true) : MetaM Expr := do
  let tgt := (← instantiateMVars (← inferType e)).cleanupAnnotations
  let lems ← tgt.getSymmLems
  let s ← saveState
  let mut errors := #[]
  for lem in lems do
    restoreState s
    let lem' ← mkConstWithFreshMVarLevels lem
    let (xs, bis, _) ← withReducible <| forallMetaTelescopeReducing (← inferType lem')
    let some h := Expr.mvarId! <$> xs.back? | throwInvalidSymmLemma lem
    let hTy ← h.getType
    unless ← isDefEq hTy tgt do
      errors := errors.push <| ← addMessageContext m!"\
        Cannot apply symmetry lemma `{.ofConstName lem}`. \
        Expression {← mkHasTypeButIsExpectedMsg tgt hTy}"
      continue
    h.assign e
    if synthInstances then
      if let some error ← postprocessSymmArgs lem none xs.pop bis.pop then
        errors := errors.push <| ← addMessageContext error
        continue
    return ← instantiateMVars <| mkAppN lem' xs
  throwSymmErrors errors tgt

end Lean.Expr

namespace Lean.MVarId

/--
Apply a symmetry lemma (i.e. marked with `@[symm]`) to a metavariable.

The type of `g` should be of the form `a ~ b`, and is used to index the symm lemmas.
-/
def applySymm (g : MVarId) : MetaM MVarId := do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let lems ← tgt.getSymmLems
  let state ← saveState
  let mut errors := #[]
  for lem in lems do
    restoreState state
    let lem' ← mkConstWithFreshMVarLevels lem
    let (xs, bis, ty) ← withReducible <| forallMetaTelescopeReducing (← inferType lem')
    let some g' := Expr.mvarId! <$> xs.back? | throwInvalidSymmLemma lem
    g'.setTag (← g.getTag)
    unless ← isDefEq tgt ty do
      errors := errors.push <| ← addMessageContext m!"\
        Cannot apply symmetry lemma `{.ofConstName lem}`. \
        Goal {← mkHasTypeButIsExpectedMsg tgt ty}"
      continue
    g.assign (mkAppN lem' xs)
    if let some error ← Expr.postprocessSymmArgs lem g xs.pop bis.pop then
      errors := errors.push <| ← addMessageContext error
      continue
    return g'
  Expr.throwSymmErrors errors tgt

/-- Use a symmetry lemma (i.e. marked with `@[symm]`) to replace a hypothesis in a goal. -/
def applySymmAt (h : FVarId) (g : MVarId) : MetaM MVarId := do
  let h' ← (Expr.fvar h).applySymm
  pure (← g.replace h h').mvarId

/-- For every hypothesis `h : a ~ b` where a `@[symm]` lemma is available,
add a hypothesis `h_symm : b ~ a`. -/
def symmSaturate (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g' := g
  let hyps ← getLocalHyps
  let types ← hyps.mapM inferType
  for h in hyps do try
    let symm ← h.applySymm
    let symmType ← inferType symm
    if ¬ (← types.anyM (isDefEq symmType)) then
      (_, g') ← g'.note ((← h.fvarId!.getUserName).appendAfter "_symm") symm
  catch _ => g' ← pure g'
  return g'

end Lean.MVarId
