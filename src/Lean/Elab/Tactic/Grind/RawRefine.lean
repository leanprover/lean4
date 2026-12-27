/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Elab.Tactic.Grind.Basic
import Lean.Elab.RawTerm
import Lean.Meta.Sym.Util

/-!
`refine raw⟦ … ⟧` in `sym =>` mode. The general `refine` elaborates the term and then
preprocesses every new goal for `sym` separately. For a raw term, the parser instead preprocesses
each binder once when it creates the local context for the holes below it, so all holes under the
same binders share the preprocessed local context.
-/


namespace Lean.Elab.Tactic.Grind
open Meta RawTerm

/-- `refine raw⟦ … ⟧` in `sym =>` mode, for `e` of kind `Parser.Term.rawTerm`. -/
public def refineRawTerm (e : Syntax) : GrindTacticM Unit := do
  let goal ← getMainGoal
  -- The goal's local context already satisfies the `SymM` invariants.
  let parse ← rawStxParser e
  let transparency ← getTransparency
  -- parse within `SymM`, so that `prep` updates its state; but with the transparency of term
  -- elaboration rather than `grind`'s, as for `raw⟦ … ⟧` as a term (e.g. for `?[]`)
  let r ← liftSymM <| controlAt MetaM fun runInBase =>
    withTransparency transparency <| goal.mvarId.withContext <|
      parse fun e => runInBase (Sym.preprocessExpr e)
  -- before the type check, which may need what they solve (e.g. an instance)
  runTacHoles r.tacHoles
  unless ← isDefEq (← inferType r.expr) (← goal.mvarId.getType) do
    throwError "type mismatch: the raw term has type{indentExpr (← inferType r.expr)}\n\
      but the goal is{indentExpr (← goal.mvarId.getType)}"
  goal.mvarId.assign r.expr
  -- the `SymM` invariants of the new goals, as established by `Sym.preprocessMVar`: maximal
  -- sharing, and a local context without gaps
  if Sym.sym.debug.get (← getOptions) then
    liftSymM <| r.holes.forM fun (m : MVarId) => m.withContext do
      m.checkMaxShared "refine raw⟦⟧ hole"
      unless (← getLCtx).decls.all (·.isSome) do
        throwError "refine raw⟦⟧ hole: the local context has gaps"
      for decl in (← getLCtx) do
        decl.type.checkMaxShared s!"refine raw⟦⟧ local {decl.userName}"
        if let some v := decl.value? then
          v.checkMaxShared s!"refine raw⟦⟧ local {decl.userName} (value)"
  replaceMainGoal (r.holes.toList.map fun m => { goal with mvarId := m })

end Lean.Elab.Tactic.Grind
