/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Elab.RawTerm.Parser
public import Lean.Elab.Term.TermElabM
import Lean.Elab.RawTerm.Subst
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
  descr := "kernel-check each raw term right away (on failure, locate the ill-typed subterm)"
}

open Parser in
/-- Parse the tactic `src`, which starts at byte `off` of the current file, with the positions it
has in the file, so that errors of the tactic are reported there. -/
def parseTacticAt (src : String) (off : Nat) : CoreM Syntax := do
  let fileMap ← getFileMap
  let input := fileMap.source
  let stop : String.Pos.Raw := ⟨off + src.utf8ByteSize⟩
  -- otherwise (e.g. a raw term that is not from the current file), parse `src` on its own
  unless String.Pos.Raw.extract input ⟨off⟩ stop == src do
    match runParserCategory (← getEnv) `tactic src with
    | .ok stx => return stx
    | .error e => throwError "cannot parse tactic `{src}`: {e}"
  let fileName ← getFileName
  let some ictx := (if h : stop ≤ input.rawEndPos then
      some { inputString := input, fileName, fileMap, endPos := stop, endPos_valid := h : InputContext }
    else none) | throwError "invalid position of `{src}`"
  let env ← getEnv
  let s := (andthenFn whitespace (categoryParserFnImpl `tactic)).run ictx
    { env, options := ← getOptions } (getTokenTable env) { mkParserState input with pos := ⟨off⟩ }
  let s := if s.allErrors.isEmpty && s.pos != stop then s.mkError "end of input" else s
  if let some (pos, _, e) := s.allErrors[0]? then
    throwErrorAt (Syntax.ofRange ⟨pos, pos⟩) m!"cannot parse tactic: {toString e}"
  return s.stxStack.back

/-- The tactic runner for `?(tac)` holes: parses the tactic text and runs it in the current
term elaboration context. -/
def mkRunTac : TermElabM (MVarId → String → Nat → MetaM Unit) := do
  let ctx ← read
  let st ← get
  return fun mvarId src off => do
    let stx ← parseTacticAt src off
    -- report errors at the `?(…)` in the source
    let ref := Syntax.ofRange ⟨⟨off⟩, ⟨off + src.utf8ByteSize⟩⟩
    let (gs, _) ← withRef ref <| (Term.withoutErrToSorry <|
      Tactic.run mvarId (Tactic.evalTactic stx)).run ctx st
    unless gs.isEmpty do throwErrorAt ref "`?({src})` left goals open"

/-- The parser for the body of the raw term `stx` (a `Parser.Term.rawTerm`), as a `MetaM` function
of `prep` (see `parse`), which runs `?(tac)` holes in the current term elaboration context. -/
public def rawStxParser (stx : Syntax) : TermElabM ((Expr → MetaM Expr) → MetaM Result) := do
  let body := stx[1]
  let some pos := body.getPos? | throwError "raw term without position"
  let runTac ← mkRunTac
  let check := raw.check.get (← getOptions)
  return fun prep =>
    parse body.getAtomVal pos.byteIdx (prep := prep) (runTac? := some runTac) (check := check)

/-- Parse the body of the raw term `stx` (a `Parser.Term.rawTerm`). -/
public def parseRawStx (stx : Syntax) : TermElabM Result := do
  (← rawStxParser stx) pure

@[builtin_term_elab Parser.Term.rawTerm] def elabRawTerm : TermElab := fun stx _ => do
  return (← parseRawStx stx).expr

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

/-- Find a smallest pair of differing subterms. -/
partial def findDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  let sub := match a, b with
    | .app f a, .app g b => (findDiff f g).orElse fun _ => findDiff a b
    | .lam _ t a _, .lam _ s b _ | .forallE _ t a _, .forallE _ s b _ =>
      (findDiff t s).orElse fun _ => findDiff a b
    | .letE _ t v a _, .letE _ s w b _ =>
      (findDiff t s).orElse fun _ => (findDiff v w).orElse fun _ => findDiff a b
    | .proj _ _ a, .proj _ _ b => findDiff a b
    | _, _ => none
  sub.orElse fun _ => some (a, b)

/-- A description of the top of `e`, without expanding its (possibly shared) subterms. -/
def describeNode : Expr → String
  | .lam n _ _ bi => s!"lam {n} {repr bi}"
  | .forallE n _ _ bi => s!"forall {n} {repr bi}"
  | .letE n _ _ _ nd => s!"let {n} nondep={nd}"
  | e@(.app ..) => s!"application of {sketch e.getAppFn} to {e.getAppNumArgs} arguments"
  | e => sketch e
where
  sketch : Expr → String
    | .const n _ => s!"constant {n}"
    | .bvar i => s!"#{i}"
    | .fvar x => s!"free variable {x.name}"
    | .mvar m => s!"metavariable {m.name}"
    | .lit (.natVal v) => s!"literal {v}"
    | .lit (.strVal v) => s!"literal {repr (v.take 50).toString}"
    | .lit (.byteArrayVal v) => s!"byte array literal of size {v.size}"
    | .sort l => s!"sort {l}"
    | .proj s i _ => s!"projection {s}.{i}"
    | .mdata .. => "metadata"
    | .app .. => "application"
    | .lam .. => "fun"
    | .forallE .. => "∀"
    | .letE .. => "let"

/-- Print `e` as a raw term, parse it again and compare (modulo `mdata`). Returns a description
of the problem, if any. -/
public def roundtrip (e : Expr) (maxBytes := 0) : MetaM (Option String) := do
  let s ← try Delab.exprToRaw e (maxBytes := maxBytes)
    catch ex => return some s!"delab: {← ex.toMessageData.toString}"
  let r ← try parse s (allowHoles := false)
    catch ex => return some s!"parse: {← ex.toMessageData.toString}\n{s.take 2000}"
  let e := stripMData e
  if r.expr == e then return none
  let some (x, y) := findDiff e r.expr | return some "mismatch"
  return some s!"mismatch: {describeNode x} vs. {describeNode y}\n{s.take 2000}"

end Lean.Elab.RawTerm
