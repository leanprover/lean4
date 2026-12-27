/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Elab.RawTerm.Parser
public import Lean.Elab.Term.TermElabM
import Lean.Elab.RawTerm.Delab
import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.Parser.Tactic
import Lean.Elab.SyntheticMVars
import Lean.Meta.Tactic.TryThis

/-!
Elaborators for raw terms: `raw⟦ … ⟧`, `show_raw_term` (term and tactic) and `#print raw`. The format and its parser are described in `Lean.Elab.RawTerm.Parser`.
-/


namespace Lean.Elab.RawTerm
open Meta Term

register_builtin_option raw.check : Bool := {
  defValue := false
  descr := "type check each raw term right away, reporting type errors at the ill-typed subterm"
}

/-- Solve the `?(tac)` holes of a raw term by running their tactics, as for `by tac`. -/
public def runTacHoles (holes : Array TacHole) : TermElabM Unit := do
  for h in holes do
    let tac : TSyntax ``Parser.Tactic.tacticSeq := ⟨h.tac⟩
    -- `runTactic` takes a `by` block; positioned at the tactics, like their errors
    let byTac ← withRef tac `(by $tac)
    -- `runTactic` assigns the tactics' info tree to this hole (as for `by`), for the goal view
    -- and hovers in the tactics
    pushInfoTree (.hole h.mvarId)
    withRef byTac <| Term.runTactic h.mvarId byTac .term

/-- The parser for the body of the raw term `stx` (a `Parser.Term.rawTerm`), as a `MetaM` function
of `prep` (see `parse`). The caller runs the `?(tac)` holes (`runTacHoles`). -/
public def rawStxParser (stx : Syntax) : TermElabM ((Expr → MetaM Expr) → MetaM Result) := do
  let body := stx[1]
  let some pos := body.getPos? | throwError "raw term without position"
  let check := raw.check.get (← getOptions)
  return fun prep => parse body.getAtomVal pos.byteIdx (prep := prep) (check := check)

/-- Parse the body of the raw term `stx` (a `Parser.Term.rawTerm`). -/
public def parseRawStx (stx : Syntax) : TermElabM Result := do
  (← rawStxParser stx) pure

@[builtin_term_elab Parser.Term.rawTerm] def elabRawTerm : TermElab := fun stx _ => do
  let r ← parseRawStx stx
  runTacHoles r.tacHoles
  return r.expr

/-- Print `e` as a raw term. Constants created since `oldEnv` (matchers, abstracted proofs, …)
are inlined, since the raw term replaces the code that created them. -/
def toRawTermText (oldEnv : Environment) (e : Expr) : MetaM String := do
  let e ← Delab.inlineNewConsts oldEnv (← instantiateMVars e).headBeta
  return "raw⟦ " ++ (← Delab.exprToRaw e) ++ " ⟧"

@[builtin_term_elab Parser.Term.showRawTerm] def elabShowRawTerm : TermElab := fun stx ty => do
  let oldEnv ← getEnv
  let e ← elabTermEnsuringType stx[1] ty
  synthesizeSyntheticMVarsNoPostponing
  Tactic.TryThis.addSuggestion stx[0] (← toRawTermText oldEnv e) (origSpan? := stx)
  return e

@[builtin_tactic Parser.Tactic.showRawTerm] def evalShowRawTerm : Tactic.Tactic := fun stx =>
  Tactic.withMainContext do
    let g ← Tactic.getMainGoal
    let oldEnv ← getEnv
    Tactic.evalTactic stx[1]
    let e ← instantiateMVars (mkMVar g)
    let tac := if e.hasExprMVar then "refine" else "exact"
    Tactic.TryThis.addSuggestion stx[0] (tac ++ " " ++ (← toRawTermText oldEnv e))
      (origSpan? := stx)

@[builtin_command_elab Parser.Command.printRaw] def elabPrintRaw : Lean.Elab.Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n ← realizeGlobalConstNoOverload stx[2]
    let ci ← getConstInfo n
    let mut msg := "type:\n" ++ (← Delab.exprToRaw ci.type)
    if let some v := ci.value? (allowOpaque := true) then
      msg := msg ++ "\nvalue:\n" ++ (← Delab.exprToRaw v)
    logInfo msg

end Lean.Elab.RawTerm
