/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Elab.Term
meta import Lean.Parser.Do

public section

namespace Lean.Elab.Do

open Lean Meta Parser.Term

/-- Return true if we should not lift nested action `(← …)` out of syntax nodes with the given kind. -/
private def liftNestedActionDelimiter (k : SyntaxNodeKind) : Bool :=
  k == ``Parser.Term.do ||
  k == ``Parser.Term.doSeqIndent ||
  k == ``Parser.Term.doSeqBracketed ||
  k == ``Parser.Term.termReturn ||
  k == ``Parser.Term.termUnless ||
  k == ``Parser.Term.termTry ||
  k == ``Parser.Term.termFor

private def letDeclArgHasBinders (letDeclArg : Syntax) : Bool :=
  let k := letDeclArg.getKind
  if k == ``Parser.Term.letPatDecl then
    false
  else if k == ``Parser.Term.letEqnsDecl then
    true
  else if k == ``Parser.Term.letIdDecl then
    -- letIdLhs := letId >> many (ppSpace >> letIdBinder) >> optType
    let binders := letDeclArg[1]
    binders.getNumArgs > 0
  else
    false

/-- Return `true` if the given `letDecl` contains binders. -/
private def letDeclHasBinders (letDecl : Syntax) : Bool :=
  letDeclArgHasBinders letDecl[0]

/-- Return true if we should generate an error message when lifting a nested action over this kind of syntax. -/
private def nestedActionForbiddenBinder (stx : Syntax) : Bool :=
  let k := stx.getKind
  -- TODO: make this extensible in the future.
  if k == ``Parser.Term.fun || k == ``Parser.Term.matchAlts ||
     k == ``Parser.Term.doLetRec || k == ``Parser.Term.letrec then
     -- It is never ok to lift over this kind of binder
    true
  -- The following kinds of `let`-expressions require extra checks to decide whether they contain binders or not
  else if k == ``Parser.Term.letDecl then
    letDeclHasBinders stx
  else
    false

-- TODO: we must track whether we are inside a quotation or not.
private partial def hasNestedActionsToLift : Syntax → Bool
  | Syntax.node _ k args =>
    if liftNestedActionDelimiter k then false
    -- NOTE: We don't check for lifts in quotations here, which doesn't break anything but merely makes this rare case a
    -- bit slower
    else if k == ``Parser.Term.nestedAction then true
    -- For `pure` if-then-else, we only lift `(<- ...)` occurring in the condition.
    else if k == ``termDepIfThenElse || k == ``termIfThenElse then args.size >= 2 && hasNestedActionsToLift args[1]!
    else args.any hasNestedActionsToLift
  | _ => false

private partial def expandNestedActionsAux (baseId : Name) (inQuot : Bool) (inBinder : Bool) : Syntax → StateT (Array DoElem) TermElabM Syntax
  | stx@(Syntax.node i k args) =>
    if k == choiceKind then do
      -- choice node: check that lifts are consistent
      let alts ← stx.getArgs.mapM (expandNestedActionsAux baseId inQuot inBinder · |>.run #[])
      let (_, lifts) := alts[0]!
      unless alts.all (·.2 == lifts) do
        throwErrorAt stx "Cannot lift nested action `{stx}` over inconsistent syntax variants.\nConsider lifting out the binding manually."
      modify (· ++ lifts)
      return .node i k (alts.map (·.1))
    else if liftNestedActionDelimiter k then
      return stx
    -- For `pure` if-then-else, we only lift `(<- ...)` occurring in the condition.
    else if h : args.size >= 2 ∧ (k == ``termDepIfThenElse || k == ``termIfThenElse) then do
      let inAntiquot := stx.isAntiquot && !stx.isEscapedAntiquot
      let arg1 ← expandNestedActionsAux baseId (inQuot && !inAntiquot || stx.isQuot) inBinder args[1]
      let args := args.set! 1 arg1
      return Syntax.node i k args
    else if k == ``Parser.Term.nestedAction && !inQuot then withFreshMacroScope do
      if inBinder then
        throwErrorAt stx "Cannot lift nested action `{stx}` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`."
      let arg ← expandNestedActionsAux baseId inQuot inBinder args[1]!
      -- Pre-stage0-update format stored a term in `args[1]`; the new format stores a doElem.
      -- Wrap raw terms in `doExpr` so the subsequent `let _ ← _` quotation parses correctly.
      let isDoElem :=
        (Parser.getParserCategory? (← getEnv) `doElem).any (·.kinds.contains arg.getKind)
      let act : DoElem ←
        if isDoElem then pure ⟨arg⟩
        else let t : Term := ⟨arg⟩; `(doElem| $t:term)
      -- keep name deterministic across choice branches
      let id ← mkIdentFromRef (.num baseId (← get).size)
      let auxDoElem ← `(doElem| let $id:ident ← $act)
      modify fun s => s.push auxDoElem
      return id
    else do
      let inAntiquot := stx.isAntiquot && !stx.isEscapedAntiquot
      let inBinder   := inBinder || (!inQuot && nestedActionForbiddenBinder stx)
      let args ← args.mapM (expandNestedActionsAux baseId (inQuot && !inAntiquot || stx.isQuot) inBinder)
      return Syntax.node i k args
  | stx => return stx

def expandNestedActions (stx : TSyntax kind) : TermElabM (Array DoElem × TSyntax kind) := do
  if !hasNestedActionsToLift stx then
    return (#[], stx)
  else
    let baseId ← withFreshMacroScope (MonadQuotation.addMacroScope `__do_lift)
    let (stx, doElemsNew) ← (expandNestedActionsAux baseId false false stx).run #[]
    return (doElemsNew, ⟨stx⟩)

end Lean.Elab.Do
