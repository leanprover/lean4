/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Elab.Syntax
public import Lean.Elab.AuxDef
public import Lean.Elab.BuiltinNotation
import Lean.PrettyPrinter.Delaborator.Basic
import Lean.Elab.DeprecatedSyntax.Basic

public section

namespace Lean.Elab.Command
open Lean.Syntax
open Lean.Parser.Term hiding macroArg
open Lean.Parser.Command

/-- Wrap all occurrences of the given `ident` nodes in antiquotations -/
private partial def antiquote (vars : Array Syntax) : Syntax → Syntax
  | stx => match stx with
  | `($id:ident) =>
    if vars.any (fun var => var.getId == id.getId) then
      mkAntiquotNode id (kind := `term) (isPseudoKind := true)
    else
      stx
  | _ => match stx with
    | Syntax.node i k args => Syntax.node i k (args.map (antiquote vars))
    | stx => stx

 def addInheritDocDefault (rhs : Term) (attrs? : Option (TSepArray ``attrInstance ",")) :
    Option (TSepArray ``attrInstance ",") :=
  attrs?.map fun attrs =>
    match rhs with
    | `($f:ident $_args*) | `($f:ident) =>
      attrs.getElems.map fun stx => Unhygienic.run do
        if let `(attrInstance| $attr:ident) := stx then
          if attr.getId.eraseMacroScopes == `inherit_doc then
            return ← `(attrInstance| $attr:ident $f:ident)
        pure ⟨stx⟩
    | _ => attrs

/-- Convert `notation` command lhs item into a `syntax` command item -/
def expandNotationItemIntoSyntaxItem : TSyntax ``notationItem → MacroM (TSyntax `stx)
  | `(notationItem| $_:ident$[:$prec?]?) => `(stx| term $[:$prec?]?)
  | `(notationItem| $s:str)              => `(stx| $s:str)
  -- TODO(kmill): use after stage0 update
  -- | `(notationItem| $u:unicodeAtom)      => `(stx| $u:unicodeAtom)
  -- | _                                    => Macro.throwUnsupported
  | stx =>
    if stx.raw.isOfKind ``Parser.Syntax.unicodeAtom then
      return ⟨stx.raw⟩
    else
      Macro.throwUnsupported

/-- Convert `notation` command lhs item into a pattern element -/
def expandNotationItemIntoPattern (stx : Syntax) : MacroM Syntax :=
  let k := stx.getKind
  if k == ``Lean.Parser.Command.identPrec then
    return mkAntiquotNode stx[0] (kind := `term) (isPseudoKind := true)
  else if k == strLitKind then
    strLitToPattern stx
  else if k == ``Parser.Syntax.unicodeAtom then
    let preserveForPP := !stx[4].isNone
    if preserveForPP then
      -- Use the ascii atom for the pattern; that way delaboration gives the ASCII version,
      -- which is the preferred form according to `ParserDescr.unicodeSymbol`.
      strLitToPattern stx[3]
    else
      strLitToPattern stx[1]
  else
    Macro.throwUnsupported

def removeParenthesesAux (parens body : Syntax) : Syntax :=
  match parens.getHeadInfo, body.getHeadInfo, body.getTailInfo, parens.getTailInfo with
  | .original lead _ _ _, .original _ pos trail pos',
    .original endLead endPos _ endPos', .original _ _ endTrail _ =>
      body.setHeadInfo (.original lead pos trail pos') |>.setTailInfo (.original endLead endPos endTrail endPos')
  | _, _, _, _ => body

partial def removeParentheses (stx : Syntax) : MacroM Syntax := do
  match stx with
  | `(($h:hygieneInfo $e)) => pure $ removeParenthesesAux stx (← removeParentheses $ (← Term.expandCDot? e h.getHygieneInfo).getD e)
  | _ =>
    match stx with
    | .node info kind args => pure $ .node info kind (←args.mapM removeParentheses)
    | _ => pure stx

partial def hasDuplicateAntiquot (stxs : Array Syntax) : Bool := Id.run do
  let mut seen := NameSet.empty
  for stx in stxs do
    for node in Syntax.topDown stx true do
      if node.isAntiquot then
        let ident := node.getAntiquotTerm.getId
        if seen.contains ident then
          return true
        else
          seen := seen.insert ident
  pure false

/--
Returns the constant `c` and the arguments `args` if the notation's expansion `qrhs` is of the form
`c args*` and can be unexpanded: `c` must be a declaration in the current scope and `args` must
contain each variable from the LHS at most once.
-/
def getUnexpanderArgs? (qrhs : Term) : OptionT MacroM (Name × Array Syntax) := do
  let (c, args) ← match qrhs with
    | `($c:ident $args*) => pure (c, args)
    | `($c:ident)        => pure (c, #[])
    | _                  => failure
  let [(c, [])] ← Macro.resolveGlobalName c.getId | failure
  /-
  Try to remove all non semantic parenthesis. Since the parenthesizer
  runs after appUnexpanders we should not match on parenthesis that the user
  syntax inserted here for example the right hand side of:
  notation "{" x "|" p "}" => setOf (fun x => p)
  Should be matched as: setOf fun x => p
  -/
  let args ← liftM <| args.mapM removeParentheses
  /-
  The user could mention the same antiquotation from the lhs multiple
  times on the rhs, this heuristic does not support this.
  -/
  guard !hasDuplicateAntiquot args
  return (c, args)

/-- Try to derive an unexpander from a notation, see `getUnexpanderArgs?`. -/
def mkUnexpander (attrKind : TSyntax ``attrKind) (pat qrhs : Term) : OptionT MacroM Syntax := do
  let (c, args) ← getUnexpanderArgs? qrhs
  -- replace head constant with antiquotation so we're not dependent on the exact pretty printing of the head
  -- The reference is attached to the syntactic representation of the called function itself, not the entire function application
  let lhs ← `($$f:ident)
  let lhs := Syntax.mkApp lhs (.mk args)
  let vis := Parser.Command.visibility.ofAttrKind attrKind
  `(@[$attrKind app_unexpander $(mkIdent c)] $vis:visibility
    aux_def unexpand $(mkIdent c) : Lean.PrettyPrinter.Unexpander := fun
      | `($lhs)             => withRef f `($pat)
      | _                   => throw ())

/--
Converts `stx` into a template whose holes are the antiquotations of `vars`. If `quote` is set,
identifiers are resolved like in a quotation term.
-/
private partial def toTemplate (vars : Array Name) (quote : Bool) : Syntax → TermElabM SyntaxTemplate
  | .ident _ rawVal val preresolved => do
    let rawVal := rawVal.toString
    if !quote then
      return .ident rawVal val [] false
    if !Term.Quotation.hygiene.get (← getOptions) then
      return .ident rawVal val preresolved false
    let consts ← resolveGlobalName val
    let sectionVars := Term.Quotation.resolveSectionVariable (← read).sectionVars val
    let namespaces ← resolveNamespaceCore (allowEmpty := true) val
    let preresolved := (consts ++ sectionVars).map (fun (n, projs) => Preresolved.decl n projs) ++
      namespaces.map .namespace ++
      preresolved
    return .ident rawVal val preresolved true
  | stx@(.node _ k args) => do
    if stx.isAntiquot then
      let some idx := vars.idxOf? stx.getAntiquotTerm.getId
        | throwErrorAt stx "unexpected antiquotation"
      return .var idx
    return .node k (← args.mapM (toTemplate vars quote))
  | .atom _ val => return .atom val
  | .missing => throwUnsupportedSyntax

private partial def collectTemplateVars (s : Array Bool) : SyntaxTemplate → Array Bool
  | .var idx => s.setIfInBounds idx true
  | .node _ args => args.foldl collectTemplateVars s
  | _ => s

/--
Returns whether the expansion `rhs` of a notation with variables `vars` can be turned into a
template.
-/
private def canUseTemplate (vars : Array Name) (rhs : Syntax) : Bool :=
  vars.allDiff && (rhs.find? fun stx => stx.isAnyAntiquot || stx.isMissing).isNone

/--
Adds info about the variables of a notation at their binders `varStxs` and at their occurrences in
the expansion `qrhs`, as for the variables of a quotation pattern.
-/
private def addVarInfos (varStxs : Array Syntax) (qrhs : Syntax) : TermElabM Unit := do
  let type := mkApp (mkConst ``TSyntax) (toExpr [`term])
  Meta.withLocalDeclsDND (varStxs.map (·.getId, type)) fun fvars => do
    for varStx in varStxs, fvar in fvars do
      Term.addLocalVarInfo varStx fvar
    for stx in qrhs.topDown do
      if stx.isAntiquot then
        if let some idx := varStxs.findIdx? (·.getId == stx.getAntiquotTerm.getId) then
          Term.addTermInfo' stx.getAntiquotTerm fvars[idx]!

/--
Registers the macro and, if possible, the unexpander of a notation with parser declaration `kind` as
a `NotationRule`.
-/
private def addNotationRule (attrKind : TSyntax ``attrKind) (kind : Name) (varStxs : Array Syntax)
    (pat qrhs : Term) : CommandElabM Unit := do
  let vars := varStxs.map (·.getId)
  let unexpander? ← liftMacroM <| getUnexpanderArgs? qrhs |>.run
  let rule ← runTermElabM fun _ => withoutExporting do
    addVarInfos varStxs qrhs
    -- As for `macro_rules`, the rule of a deprecated notation does not report deprecated constants
    if isDeprecatedSyntax (← getEnv) kind then
      Term.withoutCheckDeprecated <| Term.Quotation.runPrecheck qrhs
    else
      Term.Quotation.runPrecheck qrhs
    let unexpandArgs? ← unexpander?.mapM fun (_, args) => args.mapM (toTemplate vars (quote := false))
    -- The unexpander cannot produce the notation if a variable does not occur in the arguments
    let unexpandArgs? := unexpandArgs?.filter fun args =>
      args.foldl collectTemplateVars (.replicate vars.size false) |>.all id
    return {
      numVars := vars.size
      pat := ← toTemplate vars (quote := false) pat
      rhs := ← toTemplate vars (quote := true) qrhs
      unexpandArgs?
      : NotationRule }
  modifyEnv (notationRuleExt.insert · kind rule)
  let attrKind ← liftMacroM <| toAttributeKind attrKind
  liftCoreM <| macroAttribute.addValueOfDecl kind kind attrKind
  if let (some (c, _), some _) := (unexpander?, rule.unexpandArgs?) then
    recordExtraModUseFromDecl (isMeta := false) c
    liftCoreM <| PrettyPrinter.Delaborator.appUnexpanderAttribute.addValueOfDecl kind c attrKind

@[builtin_command_elab Lean.Parser.Command.notation] def elabNotation : CommandElab
  | ref@`($[$doc?:docComment]? $[@[$attrs?,*]]? $attrKind:attrKind
      notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $rhs) => do
    let attrs? := addInheritDocDefault rhs attrs?
    let prio ← liftMacroM <| evalOptPrio prio?
    -- build parser
    let syntaxParts ← liftMacroM <| items.mapM expandNotationItemIntoSyntaxItem
    let cat := mkIdentFrom ref `term
    let kind ← elabSyntax (← `($[$doc?:docComment]? $[@[$attrs?,*]]? $attrKind:attrKind
      syntax $[: $prec?]? $[(name := $name?)]? (priority := $(quote prio)) $[$syntaxParts]* : $cat))
    -- build macro rules
    let vars := items.filter fun item => item.raw.getKind == ``identPrec
    let vars := vars.map fun var => var.raw[0]
    let qrhs := ⟨antiquote vars rhs⟩
    let patArgs ← liftMacroM <| items.mapM expandNotationItemIntoPattern
    let pat : Term := ⟨mkNode kind patArgs⟩
    let varNames := vars.map (·.getId)
    -- Make sure the quotation pre-checker takes section variables into account for local notation.
    let withPrecheckScope (x : CommandElabM Unit) : CommandElabM Unit := do
      if isLocalAttrKind attrKind then
        let opts ← getOptions
        let opts := Term.Quotation.quotPrecheck.allowSectionVars.set opts true
        withScope (fun sc => { sc with opts }) x
      else
        x
    if canUseTemplate varNames rhs && (← getEnv).contains kind then
      withPrecheckScope <| addNotationRule attrKind kind vars pat qrhs
    else
      let macroDecl ← `($attrKind:attrKind macro_rules | `($pat) => ``($qrhs))
      withPrecheckScope <| elabCommand macroDecl
      if let some delabDecl := (← liftMacroM <| mkUnexpander attrKind pat qrhs |>.run) then
        -- Deprecated constants on the right-hand side were reported by the quotation precheck.
        withoutCheckDeprecated <| elabCommand delabDecl
  | _ => throwUnsupportedSyntax

end Lean.Elab.Command
