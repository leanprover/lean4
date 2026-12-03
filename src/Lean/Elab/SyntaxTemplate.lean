/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Lean.EnvExtension
public import Lean.Syntax

namespace Lean.Elab

/--
Syntax tree with numbered holes that can be stored in `.olean` files. It serves as a syntax
quotation that is matched and instantiated without generating code: `matchSyntax?` follows the
semantics of quotation patterns and `instantiate` those of quotation terms.
-/
public inductive SyntaxTemplate where
  /-- Hole standing for the variable with the given index. -/
  | var (idx : Nat)
  | atom (val : String)
  /--
  Identifier. If `hygienic` is set, `instantiate` adds the current macro scope to `val`.
  `preresolved` holds the resolutions of `val` at the declaration of the template.
  -/
  | ident (rawVal : String) (val : Name) (preresolved : List Syntax.Preresolved) (hygienic : Bool)
  | node (kind : SyntaxNodeKind) (args : Array SyntaxTemplate)
  deriving Inhabited

namespace SyntaxTemplate

partial def matchCore (vars : Array Syntax) : SyntaxTemplate → Syntax → Option (Array Syntax)
  | .var idx, stx => some (vars.setIfInBounds idx stx)
  | .atom _, _ => some vars
  | .ident _ val .., stx => if stx.matchesIdent val then some vars else none
  | .node kind args, stx =>
    if kind == `patternIgnore then
      some vars
    else if isLitKind kind then
      match args.toList with
      | [.atom val] => if stx.matchesLit kind val then some vars else none
      | _ => none
    else if (if kind == nullKind then stx.matchesNull args.size else stx.isOfKind kind) then
      args.size.foldM (init := vars) fun i _ vars => matchCore vars args[i] (stx.getArg i)
    else
      none

/--
Matches `stx` against the template like a quotation pattern would and returns the syntax trees
matched by the variables `0, ..., numVars - 1`.
-/
public def matchSyntax? (t : SyntaxTemplate) (stx : Syntax) (numVars : Nat) : Option (Array Syntax) :=
  matchCore (.replicate numVars .missing) t stx

/--
Returns the syntax tree described by the template like a quotation term would, where `info` is the
source info of all new nodes and `mainModule` and `scp` make up the macro scope of hygienic
identifiers.
-/
public partial def instantiate (info : SourceInfo) (mainModule : Name) (scp : MacroScope)
    (vars : Array Syntax) : SyntaxTemplate → Syntax
  | .var idx => vars[idx]!
  | .atom val => .atom info val
  | .ident rawVal val preresolved hygienic =>
    .ident info rawVal.toRawSubstring' (if hygienic then addMacroScope mainModule val scp else val) preresolved
  | .node kind args => .node info kind (args.map (instantiate info mainModule scp vars))

end SyntaxTemplate

/-- The data of a `notation` command whose macro and unexpander need no generated code. -/
public structure NotationRule where
  /-- Number of variables of the notation. -/
  numVars : Nat
  /-- The syntax of the notation. -/
  pat : SyntaxTemplate
  /-- The expansion of the notation. -/
  rhs : SyntaxTemplate
  /--
  The arguments of the application of a constant that the expansion consists of, if it can be
  unexpanded into the notation.
  -/
  unexpandArgs? : Option (Array SyntaxTemplate)
  deriving Inhabited

/-- Maps the parser declaration of a `notation` command to its rule. -/
public builtin_initialize notationRuleExt : MapDeclarationExtension NotationRule ←
  mkMapDeclarationExtension

/-- The macro of a `notation` command. -/
public def NotationRule.expand (rule : NotationRule) : Macro := fun stx => do
  let some vars := rule.pat.matchSyntax? stx rule.numVars
    | Macro.throwUnsupported
  let info ← MonadRef.mkInfoFromRefPos
  let scp ← getCurrMacroScope
  let mainModule ← MonadQuotation.getContext
  return rule.rhs.instantiate info mainModule scp vars

/-- The app unexpander of a `notation` command with expansion `c args*`. -/
public def NotationRule.unexpand (rule : NotationRule) (args : Array SyntaxTemplate) :
    PrettyPrinter.Unexpander := fun stx => do
  let mut f := stx
  let mut vars := .replicate rule.numVars .missing
  unless args.isEmpty do
    unless stx.isOfKind `Lean.Parser.Term.app && stx[1].matchesNull args.size do
      throw ()
    f := stx[0]
    let some vars' := (SyntaxTemplate.node nullKind args).matchSyntax? stx[1] rule.numVars
      | throw ()
    vars := vars'
  unless f.isIdent do
    throw ()
  -- The reference is the function instead of the entire application
  return rule.pat.instantiate (.fromRef f) .anonymous 0 vars

end Lean.Elab
