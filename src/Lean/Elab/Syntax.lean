/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Elab.Command
public import Lean.Parser.Syntax
public meta import Lean.Parser.Syntax
import Lean.Elab.DeprecatedSyntax.Basic
import Init.Data.String.Modify
import Init.Omega

public section

namespace Lean.Elab.Term
/--
Expand `optional «precedence»` where
 «precedence» := leading_parser " : " >> precedenceParser -/
def expandOptPrecedence (stx : Syntax) : MacroM (Option Nat) :=
  if stx.isNone then
    return none
  else
    return some (← evalPrec stx[0][1])

/-- A `ParserDescr` generated from `syntax` syntax. -/
structure ToParserDescrResult where
  /-- Term of type `ParserDescr`. -/
  stx : Term
  /--
  The value of `stx`, unless it refers to a `ParserDescr` declaration whose value is not recorded in
  `Parser.parserDescrExt`.
  -/
  val? : Option ParserDescr
  /-- Number of syntax nodes the parser produces. -/
  stackSz : Nat
  deriving Inhabited

private def mkParserSeq (ds : Array ToParserDescrResult) : TermElabM ToParserDescrResult := do
  if h₀ : ds.size = 0 then
    throwUnsupportedSyntax
  else if h₁ : ds.size = 1 then
    pure ds[0]
  else
    let mut r := ds[0]
    for d in ds[1...ds.size] do
      r := {
        stx := ← `(ParserDescr.binary `andthen $(r.stx) $(d.stx))
        val? := return .binary `andthen (← r.val?) (← d.val?)
        stackSz := r.stackSz + d.stackSz
      }
    return r

structure ToParserDescrContext where
  catName  : Name
  first    : Bool
  leftRec  : Bool -- true iff left recursion is allowed
  /-- See comment at `Parser.ParserCategory`. -/
  behavior : Parser.LeadingIdentBehavior

abbrev ToParserDescrM := ReaderT ToParserDescrContext (StateRefT (Option Nat) TermElabM)
abbrev ToParserDescr := ToParserDescrM ToParserDescrResult
private def markAsTrailingParser (lhsPrec : Nat) : ToParserDescrM Unit := set (some lhsPrec)

@[inline] private def withNotFirst {α} (x : ToParserDescrM α) : ToParserDescrM α :=
  withReader (fun ctx => { ctx with first := false }) x

def ensureUnaryOutput (x : ToParserDescrResult) : ToParserDescrResult :=
  if x.stackSz != 1 then
    { stx := Unhygienic.run ``(ParserDescr.unary $(quote `group) $(x.stx))
      val? := x.val?.map (.unary `group)
      stackSz := 1 }
  else
    x

@[inline] private def withNestedParser (x : ToParserDescr) : ToParserDescr := do
  withReader (fun ctx => { ctx with leftRec := false, first := false }) x

/-- (Try to) add a term info for the category `catName` at `ref`. -/
def addCategoryInfo (ref : Syntax) (catName : Name) : TermElabM Unit := do
  let declName := ``Lean.Parser.Category ++ catName
  if (← getEnv).contains declName then
    addTermInfo' ref (Lean.mkConst declName)

/-- (Try to) add a term info for the alias with info `info` at `ref`. -/
def addAliasInfo (ref : Syntax) (info : Parser.ParserAliasInfo) : TermElabM Unit := do
  if (← getInfoState).enabled then
    if (← getEnv).contains info.declName then
      addTermInfo' ref (Lean.mkConst info.declName)

def checkLeftRec (stx : Syntax) : ToParserDescrM Bool := do
  let ctx ← read
  unless ctx.first && stx.getKind == ``Lean.Parser.Syntax.cat do
    return false
  let cat := stx[0].getId.eraseMacroScopes
  unless cat == ctx.catName do
    return false
  addCategoryInfo stx cat
  let prec? ← liftMacroM <| expandOptPrecedence stx[1]
  unless ctx.leftRec do
    throwErrorAt stx[3] "invalid occurrence of `{cat}`, parser algorithm does not allow this form of left recursion"
  markAsTrailingParser (prec?.getD 0)
  return true

def elabParserName? (stx : Syntax.Ident) : TermElabM (Option Parser.ParserResolution) := do
  match ← Parser.resolveParserName stx with
  | [n@(.category catId)] =>
    if let some cat := Parser.getParserCategory? (← getEnv) catId then
      if !(← hasConst cat.declName) && (← withoutExporting <| hasConst cat.declName) then
        throwError "unknown category `{catId}`, must be imported publicly"
      recordExtraModUseFromDecl (isMeta := true) cat.declName
    addCategoryInfo stx catId
    return n
  | [n@(.parser parser _)] =>
    if getIRPhases (← getEnv) parser == .runtime then
      throwError m!"Declaration `{.ofConstName parser}` must be marked or imported as `meta` to be used as parser"
    recordExtraModUseFromDecl (isMeta := true) parser
    addTermInfo' stx (Lean.mkConst parser)
    withRef stx <| checkDeprecatedCore parser
    return n
  | [n@(.alias _)] =>
    return n
  | _::_::_ => throwErrorAt stx "ambiguous parser {stx}"
  | [] => return none

def elabParserName (stx : Syntax.Ident) : TermElabM Parser.ParserResolution := do
  match ← elabParserName? stx with
  | some n => return n
  | none => throwErrorAt stx "unknown parser {stx}"

open TSyntax.Compat in
/--
  Given a `stx` of category `syntax`, return a `(newStx, lhsPrec?)`,
  where `newStx` is of category `term`. After elaboration, `newStx` should have type
  `TrailingParserDescr` if `lhsPrec?.isSome`, and `ParserDescr` otherwise. -/
partial def toParserDescr (stx : Syntax) (catName : Name) :
    TermElabM (ToParserDescrResult × Option Nat) := do
  let env ← getEnv
  let behavior := Parser.leadingIdentBehavior env catName
  (process stx { catName := catName, first := true, leftRec := true, behavior := behavior }).run none
where
  process (stx : Syntax) : ToParserDescr := withRef stx do
    let kind := stx.getKind
    if kind == nullKind then
      processSeq stx
    else if kind == choiceKind then
      process stx[0]
    else if kind == ``Lean.Parser.Syntax.paren then
      process stx[1]
    else if kind == ``Lean.Parser.Syntax.cat then
      processNullaryOrCat stx
    else if kind == ``Lean.Parser.Syntax.unary then
      processAlias stx[0] #[stx[2]]
    else if kind == ``Lean.Parser.Syntax.binary then
      processAlias stx[0] #[stx[2], stx[4]]
    else if kind == ``Lean.Parser.Syntax.sepBy then
      processSepBy stx
    else if kind == ``Lean.Parser.Syntax.sepBy1 then
      processSepBy1 stx
    else if kind == ``Lean.Parser.Syntax.atom then
      processAtom stx
    else if kind == ``Lean.Parser.Syntax.nonReserved then
      processNonReserved stx
    else if kind == ``Lean.Parser.Syntax.unicodeAtom then
      processUnicode stx
    else
      match (← liftM (Term.expandMacroReportingDeprecated? stx : TermElabM _)) with
      | some (_, stxNew) => Term.withPushMacroExpansionStack stx stxNew <| process stxNew
      | none => throwErrorAt stx "unexpected syntax kind of category `syntax`: {kind}"

  /-- Sequence (aka NullNode) -/
  processSeq (stx : Syntax) := do
    let args := stx.getArgs
    if (← checkLeftRec stx[0]) then
      if args.size == 1 then throwErrorAt stx "invalid atomic left recursive syntax"
      let args := args.eraseIdxIfInBounds 0
      let args ← args.mapM fun arg => withNestedParser do process arg
      mkParserSeq args
    else
      let args ← args.mapIdxM fun i arg => withReader (fun ctx => { ctx with first := ctx.first && i == 0 }) do process arg
      mkParserSeq args

  ensureNoPrec (stx : Syntax) :=
    unless stx[1].isNone do
      throwErrorAt stx[1] "unexpected precedence"

  processParserCategory (stx : Syntax) := do
    let catName := stx[0].getId.eraseMacroScopes
    if (← read).first && catName == (← read).catName then
      throwErrorAt stx "invalid atomic left recursive syntax"
    let prec? ← liftMacroM <| expandOptPrecedence stx[1]
    let prec := prec?.getD 0
    return { stx := ← `(ParserDescr.cat $(quote catName) $(quote prec)), val? := some (.cat catName prec), stackSz := 1 }

  processAlias (id : Syntax) (args : Array Syntax) := do
    let aliasName := id.getId.eraseMacroScopes
    let info ← Parser.getParserAliasInfo aliasName
    addAliasInfo id info
    let args' ← args.mapM (withNestedParser ∘ process)
    -- wrap lone string literals in `<|>` in dedicated node (#1275)
    let args' ← if aliasName == `orelse then  -- TODO: generalize if necessary
      args.zipWithM (bs := args') fun arg arg' => do
        let mut #[arg] := arg.getArgs | return arg'
        let sym ← match arg with
          | `(stx| &$sym) => pure sym
          | `(stx| $sym:str) => pure sym
          | _ => return arg'
        let sym := sym.getString
        let kind := Name.str `token sym
        return {
          stx := ← `(ParserDescr.nodeWithAntiquot $(quote sym) $(quote kind) $(arg'.stx))
          val? := arg'.val?.map (.nodeWithAntiquot sym kind)
          stackSz := 1
        }
    else
      pure args'
    let (args', stackSz) := if let some stackSz := info.stackSz? then
      if !info.autoGroupArgs then
        (args', stackSz)
      else
        (args'.map ensureUnaryOutput, stackSz)
    else
      (args', args'.foldl (fun n (arg : ToParserDescrResult) => n + arg.stackSz) 0)
    match args' with
      | #[]       =>
        Parser.ensureConstantParserAlias aliasName
        return { stx := ← ``(ParserDescr.const $(quote aliasName)), val? := some (.const aliasName), stackSz }
      | #[p1]     =>
        Parser.ensureUnaryParserAlias aliasName
        return {
          stx := ← ``(ParserDescr.unary $(quote aliasName) $(p1.stx))
          val? := p1.val?.map (.unary aliasName)
          stackSz
        }
      | #[p1, p2] =>
        Parser.ensureBinaryParserAlias aliasName
        return {
          stx := ← ``(ParserDescr.binary $(quote aliasName) $(p1.stx) $(p2.stx))
          val? := return .binary aliasName (← p1.val?) (← p2.val?)
          stackSz
        }
      | _         => unreachable!

  processNullaryOrCat (stx : Syntax) := do
    let ident := stx[0]
    let id := ident.getId.eraseMacroScopes
    match (← elabParserName? ident) with
    | some (.parser c (isDescr := true)) =>
      ensureNoPrec stx
      -- `syntax _ :=` at least enforces this
      return { stx := mkIdentFrom stx c, val? := Parser.parserDescrExt.find? (← getEnv) c, stackSz := 1 }
    | some (.parser c (isDescr := false)) =>
      if (← Parser.getParserAliasInfo id).declName == c then
        -- prefer parser alias over base declaration because it has more metadata, #2249
        ensureNoPrec stx
        return (← processAlias ident #[])
      ensureNoPrec stx
      -- as usual, we assume that people using `Parser` know what they are doing
      return { stx := ← `(ParserDescr.parser $(quote c)), val? := some (.parser c), stackSz := 1 }
    | some (.category _) =>
      processParserCategory stx
    | some (.alias _) =>
      ensureNoPrec stx
      processAlias ident #[]
    | none => throwError "unknown parser declaration/category/alias `{id}`"

  processSepBy (stx : Syntax) := do
    let p ← ensureUnaryOutput <$> withNestedParser do process stx[1]
    let sep := stx[3]
    let sepVal? := sep.isStrLit?
    let psep ← if stx[4].isNone then
      pure { stx := ← `(ParserDescr.symbol $sep), val? := sepVal?.map .symbol, stackSz := 1 }
    else
      ensureUnaryOutput <$> withNestedParser do process stx[4][1]
    let allowTrailingSep := !stx[5].isNone
    return {
      stx := ← `((with_annotate_term $(stx[0]) @ParserDescr.sepBy) $(p.stx) $sep $(psep.stx) $(quote allowTrailingSep))
      val? := return .sepBy (← p.val?) (← sepVal?) (← psep.val?) allowTrailingSep
      stackSz := 1
    }

  processSepBy1 (stx : Syntax) := do
    let p ← ensureUnaryOutput <$> withNestedParser do process stx[1]
    let sep := stx[3]
    let sepVal? := sep.isStrLit?
    let psep ← if stx[4].isNone then
      pure { stx := ← `(ParserDescr.symbol $sep), val? := sepVal?.map .symbol, stackSz := 1 }
    else
      ensureUnaryOutput <$> withNestedParser do process stx[4][1]
    let allowTrailingSep := !stx[5].isNone
    return {
      stx := ← `((with_annotate_term $(stx[0]) @ParserDescr.sepBy1) $(p.stx) $sep $(psep.stx) $(quote allowTrailingSep))
      val? := return .sepBy1 (← p.val?) (← sepVal?) (← psep.val?) allowTrailingSep
      stackSz := 1
    }

  isValidAtom (s : String) : Bool :=
    -- Pretty-printing instructions shouldn't affect validity
    let s := s.trimAscii.copy
    !s.isEmpty &&
    (s.front != '\'' || "''".isPrefixOf s) &&
    s.front != '\"' &&
    !(isIdBeginEscape s.front) &&
    !(s.front == '`' && (s.rawEndPos == ⟨1⟩ || isIdFirst (String.Pos.Raw.get s ⟨1⟩) || isIdBeginEscape (String.Pos.Raw.get s ⟨1⟩))) &&
    !s.front.isDigit &&
    !(s.any Char.isWhitespace)

  validAtom (stx : Syntax) : ToParserDescrM String := do
    let some atom := stx.isStrLit? | throwUnsupportedSyntax
    unless isValidAtom atom do
      throwErrorAt stx "invalid atom"
    return atom

  processAtom (stx : Syntax) := do
    let atom ← validAtom stx[0]
    /- For syntax categories where initialized with `LeadingIdentBehavior` different from default (e.g., `tactic`), we automatically mark
       the first symbol as nonReserved. -/
    if (← read).behavior != Parser.LeadingIdentBehavior.default && (← read).first then
      return { stx := ← `(ParserDescr.nonReservedSymbol $(quote atom) false), val? := some (.nonReservedSymbol atom false), stackSz := 1 }
    else
      return { stx := ← `(ParserDescr.symbol $(quote atom)), val? := some (.symbol atom), stackSz := 1 }

  processNonReserved (stx : Syntax) := do
    let atom ← validAtom stx[1]
    return {
      stx := ← `((with_annotate_term $(stx[0]) @ParserDescr.nonReservedSymbol) $(quote atom) false)
      val? := some (.nonReservedSymbol atom false)
      stackSz := 1
    }

  processUnicode (stx : Syntax) := do
    let atom ← validAtom stx[1]
    let asciiAtom ← validAtom stx[3]
    let preserveForPP := !stx[4].isNone
    return {
      stx := ← `((with_annotate_term $(stx[0]) @ParserDescr.unicodeSymbol) $(quote atom) $(quote asciiAtom) $(quote preserveForPP))
      val? := some (.unicodeSymbol atom asciiAtom preserveForPP)
      stackSz := 1
    }

end Term

namespace Command
open Lean.Syntax
open Lean.Parser.Term hiding macroArg
open Lean.Parser.Command

private def declareSyntaxCatQuotParser (catName : Name) : CommandElabM Unit := do
  if let .str _ suffix := catName then
    let quotSymbol := "`(" ++ suffix ++ "| "
    let name := catName ++ `quot
    modifyEnv (Parser.parserDescrExt.insert · ((← getCurrNamespace) ++ name) <|
      .node `Lean.Parser.Term.quot Parser.maxPrec <| .node name Parser.maxPrec <|
        .binary `andthen (.symbol quotSymbol) <| .binary `andthen (.cat catName 0) (.symbol ")"))
    let cmd ← `(
      @[term_parser] public meta def $(mkIdent name) : Lean.ParserDescr :=
        Lean.ParserDescr.node `Lean.Parser.Term.quot $(quote Lean.Parser.maxPrec)
          (Lean.ParserDescr.node $(quote name) $(quote Lean.Parser.maxPrec)
            (Lean.ParserDescr.binary `andthen (Lean.ParserDescr.symbol $(quote quotSymbol))
              (Lean.ParserDescr.binary `andthen
                (Lean.ParserDescr.cat $(quote catName) 0)
                (Lean.ParserDescr.symbol ")")))))
    elabCommand cmd

@[builtin_command_elab syntaxCat] def elabDeclareSyntaxCat : CommandElab := fun stx => do
  let docString? := stx[0].getOptional?.map fun stx => ⟨stx⟩
  let catName    := stx[2].getId
  let catBehavior :=
    if stx[3].isNone then
      Parser.LeadingIdentBehavior.default
    else if stx[3][3].getKind == ``Parser.Command.catBehaviorBoth then
      Parser.LeadingIdentBehavior.both
    else
      Parser.LeadingIdentBehavior.symbol
  let attrName := catName.appendAfter "_parser"
  let catDeclName := ``Lean.Parser.Category ++ catName
  setEnv (← Parser.registerParserCategory (← getEnv) attrName catName catBehavior catDeclName)
  let cmd ← `($[$docString?]? public meta def $(mkIdentFrom stx[2] (`_root_ ++ catDeclName) (canonical := true)) : Lean.Parser.Category := {})
  declareSyntaxCatQuotParser catName
  elabCommand cmd

/--
  Auxiliary function for creating declaration names from parser descriptions.
  Example:
  Given
  ```
  syntax term "+" term : term
  syntax "[" sepBy(term, ", ") "]"  : term
  ```
  It generates the names `term_+_` and `term[_,]`
-/
private partial def mkNameFromParserSyntax (catName : Name) (stx : Syntax) : MacroM Name := do
  mkUnusedBaseName <| Name.mkSimple <| appendCatName <| visit stx ""
where
  visit (stx : Syntax) (acc : String) : String :=
    match stx.isStrLit? with
    | some val => acc ++ (val.trimAscii.copy.map fun c => if c.isWhitespace then '_' else c).capitalize
    | none =>
      match stx with
      | Syntax.node _ k args =>
        if k == ``Lean.Parser.Syntax.cat then
          acc ++ "_"
        else if k == ``Lean.Parser.Syntax.unicodeAtom && args.size > 1 then
          -- in `unicode(" ≥ ", " >= ")` only visit `" ≥ "`.
          visit args[1]! acc
        else
          args.foldl (init := acc) fun acc arg => visit arg acc
      | Syntax.ident ..    => acc
      | Syntax.atom ..     => acc
      | Syntax.missing     => acc

  appendCatName (str : String) :=
    match catName with
    | .str _ s => s ++ str
    | _ => str

/-- We assume a new syntax can be treated as an atom when it starts and ends with a token.
   Here are examples of atom-like syntax.
   ```
   syntax "(" term ")" : term
   syntax "[" (sepBy term ",") "]" : term
   syntax "foo" : term
   ```
 -/
private partial def isAtomLikeSyntax (stx : Syntax) : Bool :=
  let kind := stx.getKind
  if kind == nullKind then
    isAtomLikeSyntax stx[0] && isAtomLikeSyntax stx[stx.getNumArgs - 1]
  else if kind == choiceKind then
    isAtomLikeSyntax stx[0] -- see toParserDescr
  else if kind == ``Lean.Parser.Syntax.paren then
    isAtomLikeSyntax stx[1]
  else
    kind == ``Lean.Parser.Syntax.atom

def resolveSyntaxKind (k : Name) : CommandElabM Name := do
  checkSyntaxNodeKindAtNamespaces k (← getCurrNamespace)
  <|>
  throwError "invalid syntax node kind `{k}`"

/--
Like `adaptExpander`, for commands that define rules for a syntax kind, such as `macro_rules`: `exp`
also returns that kind, if known. If it is deprecated, the expansion does not report deprecated
constants and syntax: as with the body of a deprecated declaration, the references go away along
with the rules.
-/
def adaptRulesExpander (exp : Syntax → CommandElabM (Option SyntaxNodeKind × Syntax)) :
    CommandElab := fun stx => do
  let (k?, stx') ← exp stx
  let elabExpansion := withMacroExpansion stx stx' <| elabCommand stx'
  unless k?.any (isDeprecatedSyntax (← getEnv)) do
    return ← elabExpansion
  withoutCheckDeprecated elabExpansion

def isLocalAttrKind (attrKind : Syntax) : Bool :=
  match attrKind with
  | `(Parser.Term.attrKind| local) => true
  | _ => false

/--
Add macro scope to `name` if it does not already have them, and `attrKind` is `local`.
-/
private def addMacroScopeIfLocal [MonadQuotation m] [Monad m] (name : Name) (attrKind : Syntax) : m Name := do
  if isLocalAttrKind attrKind && !name.hasMacroScopes then
    MonadQuotation.addMacroScope name
  else
    return name

/--
Returns the deprecation message and `since` clause of the `@[deprecated]` attribute in `attrs`, if
any, which deprecates the syntax declared with these attributes.
-/
private def getSyntaxDeprecation? (attrs : Array (TSyntax ``attrInstance)) :
    CommandElabM (Option (Option String × Option String)) :=
  attrs.findSomeM? fun attr => do
    let `(attr| deprecated $[$id?]? $[$text?]? $[$_typeChanged?]? $[(since := $since?)]?) :=
      attr.raw[1] | return none
    if let some id := id? then
      throwErrorAt id "`[deprecated]` on syntax cannot specify a replacement declaration; \
        describe the replacement in the deprecation message instead"
    return some (text?.map (·.getString), since?.map (·.getString))

/-- Elaborates the given `syntax` command and returns the new node kind. -/
def elabSyntax (stx : Syntax) : CommandElabM Name := do
  let `($[$doc?:docComment]? $[ @[ $attrInstances:attrInstance,* ] ]? $attrKind:attrKind
      syntax%$tk $[: $prec? ]? $[(name := $name?)]? $[(priority := $prio?)]? $[$ps:stx]* : $catStx) := stx
    | throwUnsupportedSyntax
  let deprecation? ← getSyntaxDeprecation? (attrInstances.map (·.getElems) |>.getD #[])
  withExporting (isExporting := !isLocalAttrKind attrKind) do
  let catId := catStx.getId.eraseMacroScopes
  if let some cat := Parser.getParserCategory? (← getEnv) catId then
    if !(← hasConst cat.declName) && (← withoutExporting <| hasConst cat.declName) then
      throwErrorAt catStx "unknown category `{catId}`, must be imported publicly"
    -- The category must be imported but is not directly referenced afterwards.
    recordExtraModUseFromDecl (isMeta := true) cat.declName
  else
    throwErrorAt catStx "unknown category `{catId}`"
  liftTermElabM <| Term.addCategoryInfo catStx catId
  let syntaxParser := mkNullNode ps
  -- If the user did not provide an explicit precedence, we assign `maxPrec` to atom-like syntax and `leadPrec` otherwise.
  let precDefault  := if isAtomLikeSyntax syntaxParser then Parser.maxPrec else Parser.leadPrec
  let prec ← match prec? with
    | some prec => liftMacroM <| evalPrec prec
    | none      => pure precDefault
  let name ← match name? with
    | some name => pure name.getId
    | none =>
      let base ← liftMacroM <| mkNameFromParserSyntax catId syntaxParser
      let mut name := base
      let mut i := 1
      -- Avoid name conflicts, for which we have to check both public and private name
      while (← do
        let fullName := (← getCurrNamespace) ++ name
        hasConst fullName <||>
          (withoutExporting <| hasConst (mkPrivateName (← getEnv) fullName))) do
        name := base.appendIndexAfter i
        i := i + 1
      pure name
  let prio ← liftMacroM <| evalOptPrio prio?
  let idRef := (name?.map (·.raw)).getD tk
  let mut stxNodeKind := (← getCurrNamespace) ++ name
  if attrKind matches `(attrKind| local) then
    stxNodeKind := mkPrivateName (← getEnv) stxNodeKind
  let catParserId := mkIdentFrom idRef (catId.appendAfter "_parser")
  let (val, lhsPrec?) ← runTermElabM fun _ => Term.toParserDescr syntaxParser catId
  let declName := name?.getD (mkIdentFrom idRef name (canonical := true))
  let attrInstance ← `(attrInstance| $attrKind:attrKind $catParserId:ident $(quote prio):num)
  let attrInstances := attrInstances.getD { elemsAndSeps := #[] }
  let attrInstances := attrInstances.push attrInstance
  let vis := Parser.Command.visibility.ofAttrKind attrKind
  let d ← if let some lhsPrec := lhsPrec? then
    `($[$doc?:docComment]? @[$attrInstances,*] $vis:visibility meta def $declName:ident : Lean.TrailingParserDescr :=
        ParserDescr.trailingNode $(quote stxNodeKind) $(quote prec) $(quote lhsPrec) $(val.stx))
  else
    `($[$doc?:docComment]? @[$attrInstances,*] $vis:visibility meta def $declName:ident : Lean.ParserDescr :=
        ParserDescr.node $(quote stxNodeKind) $(quote prec) $(val.stx))
  -- Record the value before the parser attribute is applied so that it does not evaluate the
  -- declaration
  if let some val := val.val? then
    modifyEnv (Parser.parserDescrExt.insert · stxNodeKind <| match lhsPrec? with
      | some lhsPrec => .trailingNode stxNodeKind prec lhsPrec val
      | none         => .node stxNodeKind prec val)
  trace `Elab fun _ => d
  withMacroExpansion stx d <| elabCommand d
  if let some (text?, since?) := deprecation? then
    modifyEnv (deprecatedSyntaxExt.addEntry · { kind := stxNodeKind, text?, since? })
  return stxNodeKind

@[builtin_command_elab «syntax»] private def elabSyntaxAux : CommandElab := fun stx =>
  discard <| elabSyntax stx

@[builtin_command_elab «syntaxAbbrev»] def elabSyntaxAbbrev : CommandElab := fun stx => do
  let `($[$doc?:docComment]? $[$vis?:visibility]? syntax $declName:ident := $[$ps:stx]*) ← pure stx | throwUnsupportedSyntax
  let sc ← getScope
  withExporting (isExporting := match vis? with
    | none => sc.isPublic
    | some v => v matches `(Parser.Command.visibility| public)) do
  -- TODO: nonatomic names
  let (val, _) ← runTermElabM fun _ => Term.toParserDescr (mkNullNode ps) Name.anonymous
  let stxNodeKind := (← getCurrNamespace) ++ declName.getId
  let stx' ← `($[$doc?:docComment]? $[$vis?:visibility]? meta def $declName:ident : Lean.ParserDescr := ParserDescr.nodeWithAntiquot $(quote (toString declName.getId)) $(quote stxNodeKind) $(val.stx))
  withMacroExpansion stx stx' <| elabCommand stx'
  if let some val := val.val? then
    -- The declaration is private unless the command is public
    let env := (← getEnv).setExporting false
    let fullName? := #[stxNodeKind, mkPrivateName env stxNodeKind].find? env.contains
    if let some fullName := fullName? then
      modifyEnv (Parser.parserDescrExt.insert · fullName <|
        .nodeWithAntiquot (toString declName.getId) stxNodeKind val)

def checkRuleKind (actual expected : SyntaxNodeKind) : Bool :=
  actual == expected || actual == expected ++ `antiquot

def inferMacroRulesAltKind : TSyntax ``matchAlt → CommandElabM SyntaxNodeKind
  | `(matchAltExpr| | $pat:term => $_) => do
    if !pat.raw.isQuot then
      throwUnsupportedSyntax
    let quoted := getQuotContent pat
    pure quoted.getKind
  | _ => throwUnsupportedSyntax

/--
Checks that the quotation pattern of `alt` matches syntax of kind `k`, selecting the interpretation
of kind `k` if the pattern is ambiguous. `cmdName` is used in error messages.
-/
def checkRuleAltKind (cmdName : String) (k : SyntaxNodeKind) (alt : TSyntax ``matchAlt) :
    CommandElabM (TSyntax ``matchAlt) :=
  match alt with
  | `(matchAltExpr| | $pats,* => $rhs) => do
    let pat := pats.elemsAndSeps[0]!
    if !pat.isQuot then
      throwUnsupportedSyntax
    let quoted := getQuotContent pat
    let k' := quoted.getKind
    if checkRuleKind k' k then
      pure alt
    else if k' == choiceKind then
       match quoted.getArgs.find? fun quotAlt => checkRuleKind quotAlt.getKind k with
       | none        => throwErrorAt alt "invalid {cmdName} alternative, expected syntax node kind `{k}`"
       | some quoted =>
         let pat := pat.setArg 1 quoted
         let pats := pats.elemsAndSeps.set! 0 pat
         `(matchAltExpr| | $(⟨pats⟩),* => $rhs)
    else
      throwErrorAt alt "invalid {cmdName} alternative, unexpected syntax node kind `{k'}`"
  | _ => throwUnsupportedSyntax

/--
Infer syntax kind `k` from first pattern, put alternatives of same kind into new `macro/elab_rules (kind := k)` via `mkCmd (some k)`,
leave remaining alternatives (via `mkCmd none`) to be recursively expanded. -/
def expandNoKindMacroRulesAux (alts : Array (TSyntax ``matchAlt)) (cmdName : String) (mkCmd : Option Name → Array (TSyntax ``matchAlt) → CommandElabM Command) : CommandElabM Command := do
  let mut k ← inferMacroRulesAltKind alts[0]!
  if k.isStr && k.getString! == "antiquot" then
    k := k.getPrefix
  if k == choiceKind then
    throwErrorAt alts[0]!
      "invalid {cmdName} alternative, multiple interpretations for pattern (solution: specify node kind using `{cmdName} (kind := ...) ...`)"
  else
    let altsK    ← alts.filterM fun alt => return checkRuleKind (← inferMacroRulesAltKind alt) k
    let altsNotK ← alts.filterM fun alt => return !checkRuleKind (← inferMacroRulesAltKind alt) k
    if altsNotK.isEmpty then
      mkCmd k altsK
    else
      `($(← mkCmd k altsK):command $(← mkCmd none altsNotK))

def strLitToPattern (stx: Syntax) : MacroM Syntax :=
  match stx.isStrLit? with
  | some str => return mkAtomFrom stx str
  | none     => Macro.throwUnsupported

builtin_initialize
  registerTraceClass `Elab.defaultInstance

end Lean.Elab.Command
