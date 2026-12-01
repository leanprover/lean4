/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Elab.Tactic.Grind.Basic
public import Lean.Elab.RawTerm
import Lean.Meta.Sym.Util

/-!
`refine raw⟦ … ⟧` in `sym =>` mode. The general `refine` elaborates the term and then
preprocesses every new goal for `sym` separately. For a raw term, the parser instead preprocesses
each binder once when it creates the local context for the holes below it, so all holes under the
same binders share the preprocessed local context.
-/

public section

namespace Lean.Elab.Tactic.Grind
open Meta RawTerm

/-- `refine raw⟦ … ⟧` in `sym =>` mode, for `e` of kind `Parser.Term.rawTerm`. -/
def refineRawTerm (e : Syntax) : GrindTacticM Unit := do
  let goal ← getMainGoal
  -- The goal's local context already satisfies the `SymM` invariants.
  let (symCtx, st0) ← liftSymM do return (← read, ← get)
  let stRef ← IO.mkRef st0
  let prep : Expr → MetaM Expr := fun e => do
    let (r, s) ← StateRefT'.run (ReaderT.run (Sym.preprocessExpr e) symCtx) (← stRef.get)
    stRef.set s
    return r
  let r ← goal.mvarId.withContext do
    parseRawStx e (prep := prep)
  liftSymM <| set (← stRef.get)
  unless ← isDefEq (← inferType r.expr) (← goal.mvarId.getType) do
    throwError "type mismatch: the raw term has type{indentExpr (← inferType r.expr)}\n\
      but the goal is{indentExpr (← goal.mvarId.getType)}"
  goal.mvarId.assign r.expr
  if Sym.sym.debug.get (← getOptions) then
    liftSymM <| r.holes.forM fun (m : MVarId) => m.withContext do
      m.checkMaxShared "refine raw⟦⟧ hole"
      for decl in (← getLCtx) do
        decl.type.checkMaxShared s!"refine raw⟦⟧ local {decl.userName}"
  replaceMainGoal (r.holes.toList.map fun m => { goal with mvarId := m })

end Lean.Elab.Tactic.Grind
