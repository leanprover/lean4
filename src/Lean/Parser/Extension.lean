/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module

prelude
public import Lean.Parser.Basic
public import Lean.ScopedEnvExtension
import Lean.Util.Recognizers
import Lean.BuiltinDocAttr

public section

/-! Extensible parsing via attributes -/

namespace Lean
namespace Parser

builtin_initialize builtinTokenTable : IO.Ref TokenTable ← IO.mkRef {}

/- Global table with all SyntaxNodeKind's -/
builtin_initialize builtinSyntaxNodeKindSetRef : IO.Ref SyntaxNodeKindSet ← IO.mkRef {}

def registerBuiltinNodeKind (k : SyntaxNodeKind) : IO Unit :=
  builtinSyntaxNodeKindSetRef.modify fun s => s.insert k

builtin_initialize
  registerBuiltinNodeKind choiceKind
  registerBuiltinNodeKind identKind
  registerBuiltinNodeKind strLitKind
  registerBuiltinNodeKind numLitKind
  registerBuiltinNodeKind scientificLitKind
  registerBuiltinNodeKind charLitKind
  registerBuiltinNodeKind nameLitKind
  registerBuiltinNodeKind fieldIdxKind
  registerBuiltinNodeKind hexnumKind
  registerBuiltinNodeKind interpolatedStrKind

builtin_initialize builtinParserCategoriesRef : IO.Ref ParserCategories ← IO.mkRef {}

private def throwParserCategoryAlreadyDefined {α} (catName : Name) : ExceptT String Id α :=
  throw s!"parser category `{catName}` has already been defined"

private def addParserCategoryCore (categories : ParserCategories) (catName : Name) (initial : ParserCategory) : Except String ParserCategories :=
  if categories.contains catName then
    throwParserCategoryAlreadyDefined catName
  else
    pure $ categories.insert catName initial

/-- All builtin parser categories are Pratt's parsers -/

private def addBuiltinParserCategory (catName declName : Name) (behavior : LeadingIdentBehavior) : IO Unit := do
  let categories ← builtinParserCategoriesRef.get
  let categories ← IO.ofExcept $ addParserCategoryCore categories catName { declName, behavior }
  builtinParserCategoriesRef.set categories

/-- Parser aliases for making `ParserDescr` extensible -/
inductive AliasValue (α : Type) where
  | const  (p : α)
  | unary  (p : α → α)
  | binary (p : α → α → α)

abbrev AliasTable (α) := NameMap (AliasValue α)

namespace ParserExtension

inductive OLeanEntry where
  | token     (val : Token) : OLeanEntry
  | kind      (val : SyntaxNodeKind) : OLeanEntry
  | category  (catName : Name) (declName : Name) (behavior : LeadingIdentBehavior)
  /--
  Parser `declName` of category `catName`, with `leading` and `firstTokens` copied from the parser
  so that importing can add it to the parsing tables without evaluating it.
  -/
  | parser    (catName : Name) (declName : Name) (leading : Bool) (firstTokens : FirstTokens)
      (prio : Nat) : OLeanEntry
  deriving Inhabited

inductive Entry where
  | token     (val : Token) : Entry
  | kind      (val : SyntaxNodeKind) : Entry
  | category  (catName : Name) (declName : Name) (behavior : LeadingIdentBehavior)
  | parser    (catName : Name) (declName : Name) (leading : Bool) (p : Parser) (prio : Nat) : Entry
  deriving Inhabited

def Entry.toOLeanEntry : Entry → OLeanEntry
  | token v             => OLeanEntry.token v
  | kind v              => OLeanEntry.kind v
  | category c d b      => OLeanEntry.category c d b
  | parser c d leading p prio => OLeanEntry.parser c d leading p.info.firstTokens prio

structure State where
  tokens      : TokenTable := {}
  kinds       : SyntaxNodeKindSet := {}
  categories  : ParserCategories := {}
  /-- All parser aliases, including those registered by imported initializers. -/
  aliases     : AliasTable Parser := {}
  deriving Inhabited

end ParserExtension

open ParserExtension in
abbrev ParserExtension := ScopedEnvExtension OLeanEntry Entry State

private def addTokenConfig (tokens : TokenTable) (tk : Token) : Except String TokenTable := do
  if tk == "" then throw "invalid empty symbol"
  else match tokens.find? tk with
    | none   => pure $ tokens.insert tk tk
    | some _ => pure tokens

def throwUnknownParserCategory {α} (catName : Name) : ExceptT String Id α :=
  throw s!"unknown parser category `{catName}`"

abbrev getCategory (categories : ParserCategories) (catName : Name) : Option ParserCategory :=
  categories.find? catName

def addLeadingParser (categories : ParserCategories) (catName declName : Name) (p : Parser) (prio : Nat) : Except String ParserCategories :=
  match getCategory categories catName with
  | none     =>
    throwUnknownParserCategory catName
  | some cat =>
    let kinds := cat.kinds.insert declName
    let addTokens (tks : List Token) : Except String ParserCategories :=
      let tks    := tks.map Name.mkSimple
      let tables := tks.eraseDups.foldl (init := cat.tables) fun tables tk =>
        { tables with leadingTable := tables.leadingTable.insert tk (p, prio) }
      pure $ categories.insert catName { cat with kinds, tables }
    match p.info.firstTokens with
    | FirstTokens.tokens tks    => addTokens tks
    | FirstTokens.optTokens tks => addTokens tks
    | _ =>
      let tables := { cat.tables with leadingParsers := (p, prio) :: cat.tables.leadingParsers }
      pure $ categories.insert catName { cat with kinds, tables }

private def addTrailingParserAux (tables : PrattParsingTables) (p : TrailingParser) (prio : Nat) : PrattParsingTables :=
  let addTokens (tks : List Token) : PrattParsingTables :=
    let tks := tks.map fun tk => Name.mkSimple tk
    tks.eraseDups.foldl (init := tables) fun tables tk =>
      { tables with trailingTable := tables.trailingTable.insert tk (p, prio) }
  match p.info.firstTokens with
  | FirstTokens.tokens tks    => addTokens tks
  | FirstTokens.optTokens tks => addTokens tks
  | _                         => { tables with trailingParsers := (p, prio) :: tables.trailingParsers }

def addTrailingParser (categories : ParserCategories) (catName declName : Name) (p : TrailingParser) (prio : Nat) : Except String ParserCategories :=
  match getCategory categories catName with
  | none     => throwUnknownParserCategory catName
  | some cat =>
    let kinds := cat.kinds.insert declName
    let tables := addTrailingParserAux cat.tables p prio
    pure $ categories.insert catName { cat with kinds, tables }

def addParser (categories : ParserCategories) (catName declName : Name)
    (leading : Bool) (p : Parser) (prio : Nat) : Except String ParserCategories := do
  match leading, p with
  | true, p  => addLeadingParser categories catName declName p prio
  | false, p => addTrailingParser categories catName declName p prio

def addParserTokens (tokenTable : TokenTable) (info : ParserInfo) : Except String TokenTable :=
  let newTokens := info.collectTokens []
  newTokens.foldlM addTokenConfig tokenTable

private def updateBuiltinTokens (info : ParserInfo) (declName : Name) : IO Unit := do
  let tokenTable ← builtinTokenTable.swap {}
  match addParserTokens tokenTable info with
  | Except.ok tokenTable => builtinTokenTable.set tokenTable
  | Except.error msg     => throw (IO.userError s!"invalid builtin parser `{privateToUserName declName}`, {msg}")

def ParserExtension.addEntryImpl (s : State) (e : Entry) : State :=
  match e with
  | Entry.token tk =>
    match addTokenConfig s.tokens tk with
    | Except.ok tokens => { s with tokens }
    | Except.error e   => panic! s!"ParserExtension.addEntryImpl: {e}"
  | Entry.kind k =>
    { s with kinds := s.kinds.insert k }
  | Entry.category catName declName behavior =>
    if s.categories.contains catName then s
    else { s with
           categories := s.categories.insert catName { declName, behavior } }
  | Entry.parser catName declName leading parser prio =>
    match addParser s.categories catName declName leading parser prio with
    | Except.ok categories => { s with categories }
    | Except.error e       => panic! s!"ParserExtension.addEntryImpl: {e}"

def registerAliasCore {α} (mapRef : IO.Ref (AliasTable α)) (aliasName : Name) (value : AliasValue α) : IO Unit := do
  unless (← initializing) do throw ↑"aliases can only be registered during initialization"
  if (← mapRef.get).contains aliasName then
    throw ↑s!"alias `{aliasName}` has already been declared"
  mapRef.modify (·.insert aliasName value)

def getAlias {α} (mapRef : IO.Ref (AliasTable α)) (aliasName : Name) : IO (Option (AliasValue α)) := do
  return (← mapRef.get).find? aliasName

def AliasTable.getConst {α} (aliases : AliasTable α) (aliasName : Name) : Except String α :=
  match aliases.find? aliasName with
  | some (AliasValue.const v)  => pure v
  | some (AliasValue.unary _)  => throw s!"parser `{aliasName}` is not a constant, it takes one argument"
  | some (AliasValue.binary _) => throw s!"parser `{aliasName}` is not a constant, it takes two arguments"
  | none   => throw s!"parser `{aliasName}` was not found"

def AliasTable.getUnary {α} (aliases : AliasTable α) (aliasName : Name) : Except String (α → α) :=
  match aliases.find? aliasName with
  | some (AliasValue.unary v) => pure v
  | some _ => throw s!"parser `{aliasName}` does not take one argument"
  | none   => throw s!"parser `{aliasName}` was not found"

def AliasTable.getBinary {α} (aliases : AliasTable α) (aliasName : Name) : Except String (α → α → α) :=
  match aliases.find? aliasName with
  | some (AliasValue.binary v) => pure v
  | some _ => throw s!"parser `{aliasName}` does not take two arguments"
  | none   => throw s!"parser `{aliasName}` was not found"

def getConstAlias {α} (mapRef : IO.Ref (AliasTable α)) (aliasName : Name) : IO α := do
  IO.ofExcept <| (← mapRef.get).getConst aliasName

def getUnaryAlias {α} (mapRef : IO.Ref (AliasTable α)) (aliasName : Name) : IO (α → α) := do
  IO.ofExcept <| (← mapRef.get).getUnary aliasName

def getBinaryAlias {α} (mapRef : IO.Ref (AliasTable α)) (aliasName : Name) : IO (α → α → α) := do
  IO.ofExcept <| (← mapRef.get).getBinary aliasName

abbrev ParserAliasValue := AliasValue Parser

structure ParserAliasInfo where
  declName : Name := .anonymous
  /-- Number of syntax nodes produced by this parser. `none` means "sum of input sizes". -/
  stackSz? : Option Nat := some 1
  /-- Whether arguments should be wrapped in `group(·)` if they do not produce exactly one syntax node. -/
  autoGroupArgs : Bool := stackSz?.isSome

builtin_initialize parserAliasesRef : IO.Ref (NameMap ParserAliasValue) ← IO.mkRef {}
builtin_initialize parserAlias2kindRef : IO.Ref (NameMap SyntaxNodeKind) ← IO.mkRef {}
builtin_initialize parserAliases2infoRef : IO.Ref (NameMap ParserAliasInfo) ← IO.mkRef {}

def getParserAliasInfo (aliasName : Name) : IO ParserAliasInfo := do
  return (← parserAliases2infoRef.get).getD aliasName {}

-- Later, we define macro `register_parser_alias` which registers a parser, formatter and parenthesizer
def registerAlias (aliasName declName : Name) (p : ParserAliasValue) (kind? : Option SyntaxNodeKind := none) (info : ParserAliasInfo := {}) : IO Unit := do
  registerAliasCore parserAliasesRef aliasName p
  if let some kind := kind? then
    parserAlias2kindRef.modify (·.insert aliasName kind)
  parserAliases2infoRef.modify (·.insert aliasName { info with declName })

instance : Coe Parser ParserAliasValue := { coe := AliasValue.const }
instance : Coe (Parser → Parser) ParserAliasValue := { coe := AliasValue.unary }
instance : Coe (Parser → Parser → Parser) ParserAliasValue := { coe := AliasValue.binary }

def isParserAlias (aliasName : Name) : IO Bool := do
  match (← getAlias parserAliasesRef aliasName) with
  | some _ => pure true
  | _      => pure false

def getSyntaxKindOfParserAlias? (aliasName : Name) : IO (Option SyntaxNodeKind) :=
  return (← parserAlias2kindRef.get).find? aliasName

def ensureUnaryParserAlias (aliasName : Name) : IO Unit :=
  discard $ getUnaryAlias parserAliasesRef aliasName

def ensureBinaryParserAlias (aliasName : Name) : IO Unit :=
  discard $ getBinaryAlias parserAliasesRef aliasName

def ensureConstantParserAlias (aliasName : Name) : IO Unit :=
  discard $ getConstAlias parserAliasesRef aliasName

/--
The values of `ParserDescr` declarations that could be read off from their definitions. Such
declarations are not evaluated when they are used as parsers.
-/
builtin_initialize parserDescrExt : MapDeclarationExtension ParserDescr ← mkMapDeclarationExtension

/--
Like `Expr.name?`, but also accepts the `Name.mkStr` and `Name.mkNum` applications that `quote`
generates for names that are not name literals, such as private names.
-/
private partial def reifyName? (e : Expr) : Option Name := do
  let e := e.consumeMData
  if let some n := e.name? then
    return n
  let nat? (e : Expr) := e.rawNatLit? <|> e.nat?
  if e.isAppOfArity ``Name.mkStr 2 then
    let .lit (.strVal s) := e.appArg!.consumeMData | none
    return .str (← reifyName? e.appFn!.appArg!) s
  else if e.isAppOfArity ``Name.mkNum 2 then
    return .num (← reifyName? e.appFn!.appArg!) (← nat? e.appArg!.consumeMData)
  else
    none

private partial def reifyParserDescr? (env : Environment) (e : Expr) : Option ParserDescr := do
  let e := e.consumeMData
  let .const c _ := e.getAppFn.consumeMData | none
  let args := e.getAppArgs.map (·.consumeMData)
  let nat? (e : Expr) := e.rawNatLit? <|> e.nat?
  let str? : Expr → Option String
    | .lit (.strVal s) => some s
    | _ => none
  let bool? (e : Expr) :=
    if e.isConstOf ``Bool.true then some true
    else if e.isConstOf ``Bool.false then some false
    else none
  let descr? := reifyParserDescr? env
  match c, args with
  | ``ParserDescr.const, #[n] => return .const (← reifyName? n)
  | ``ParserDescr.unary, #[n, p] => return .unary (← reifyName? n) (← descr? p)
  | ``ParserDescr.binary, #[n, p₁, p₂] => return .binary (← reifyName? n) (← descr? p₁) (← descr? p₂)
  | ``ParserDescr.node, #[k, prec, p] => return .node (← reifyName? k) (← nat? prec) (← descr? p)
  | ``ParserDescr.trailingNode, #[k, prec, lhsPrec, p] =>
    return .trailingNode (← reifyName? k) (← nat? prec) (← nat? lhsPrec) (← descr? p)
  | ``ParserDescr.symbol, #[val] => return .symbol (← str? val)
  | ``ParserDescr.nonReservedSymbol, #[val, includeIdent] =>
    return .nonReservedSymbol (← str? val) (← bool? includeIdent)
  | ``ParserDescr.unicodeSymbol, #[val, asciiVal, preserveForPP] =>
    return .unicodeSymbol (← str? val) (← str? asciiVal) (← bool? preserveForPP)
  | ``ParserDescr.cat, #[catName, rbp] => return .cat (← reifyName? catName) (← nat? rbp)
  | ``ParserDescr.parser, #[declName] => return .parser (← reifyName? declName)
  | ``ParserDescr.nodeWithAntiquot, #[name, k, p] =>
    return .nodeWithAntiquot (← str? name) (← reifyName? k) (← descr? p)
  | ``ParserDescr.sepBy, #[p, sep, psep, allowTrailingSep] =>
    return .sepBy (← descr? p) (← str? sep) (← descr? psep) (← bool? allowTrailingSep)
  | ``ParserDescr.sepBy1, #[p, sep, psep, allowTrailingSep] =>
    return .sepBy1 (← descr? p) (← str? sep) (← descr? psep) (← bool? allowTrailingSep)
  | c, #[] =>
    -- Reference to another `ParserDescr` declaration
    parserDescrExt.find? env c <|> do
      let .defnInfo info ← (env.setExporting false).find? c | none
      descr? info.value
  | _, _ => none

/--
Records the value of the `ParserDescr` declaration `declName` of the current module in
`parserDescrExt` if it can be read off from its definition.
-/
def registerParserDescr (declName : Name) : CoreM Unit := do
  let env ← getEnv
  if (env.getModuleIdxFor? declName).isSome || parserDescrExt.contains env declName then
    return
  let some (.defnInfo info) := (env.setExporting false).find? declName | return
  unless info.type.isConstOf ``ParserDescr || info.type.isConstOf ``TrailingParserDescr do
    return
  if let some d := reifyParserDescr? env info.value then
    modifyEnv (parserDescrExt.insert · declName d)

private unsafe def evalParserDescrUnsafe (env : Environment) (opts : Options) (constName : Name) :
    Except String ParserDescr :=
  match parserDescrExt.find? env constName with
  | some d => pure d
  | none   => env.evalConst ParserDescr opts constName

/--
Returns the value of the declaration `constName` of type `ParserDescr` or `TrailingParserDescr`,
evaluating the declaration only if its value was not recorded by `registerParserDescr`.
-/
@[implemented_by evalParserDescrUnsafe]
opaque evalParserDescr (env : Environment) (opts : Options) (constName : Name) :
    Except String ParserDescr

unsafe def mkParserOfConstantUnsafe (env : Environment) (opts : Options) (constName : Name)
    (compileParserDescr : ParserDescr → Except String Parser) : Except String (Bool × Parser) := do
  match env.find? constName with
  | none      => throw s!"Unknown constant `{constName}`"
  | some info =>
    match info.type with
    | Expr.const `Lean.Parser.TrailingParser _ =>
      let p ← env.evalConst Parser opts constName
      pure ⟨false, p⟩
    | Expr.const `Lean.Parser.Parser _ =>
      let p ← env.evalConst Parser opts constName
      pure ⟨true, p⟩
    | Expr.const `Lean.ParserDescr _ =>
      let d ← evalParserDescr env opts constName
      let p ← compileParserDescr d
      pure ⟨true, p⟩
    | Expr.const `Lean.TrailingParserDescr _ =>
      let d ← evalParserDescr env opts constName
      let p ← compileParserDescr d
      pure ⟨false, p⟩
    | _ => throw s!"unexpected parser type at `{constName}` (`ParserDescr`, `TrailingParserDescr`, `Parser` or `TrailingParser` expected)"

@[implemented_by mkParserOfConstantUnsafe]
opaque mkParserOfConstantAux (env : Environment) (opts : Options) (constName : Name)
    (compileParserDescr : ParserDescr → Except String Parser) : Except String (Bool × Parser)

/--
Compiles `d`, evaluating the parser declarations it refers to in `env` and resolving parser aliases
in `aliases`.
-/
partial def compileParserDescrCore (env : Environment) (opts : Options) (aliases : AliasTable Parser)
    (categories : ParserCategories) (d : ParserDescr) : Except String Parser :=
  let rec visit : ParserDescr → Except String Parser
    | ParserDescr.const n                             => AliasTable.getConst aliases n
    | ParserDescr.unary n d                           => return (← AliasTable.getUnary aliases n) (← visit d)
    | ParserDescr.binary n d₁ d₂                      => return (← AliasTable.getBinary aliases n) (← visit d₁) (← visit d₂)
    | ParserDescr.node k prec d                       => return leadingNode k prec (← visit d)
    | ParserDescr.nodeWithAntiquot n k d              => return withCache k (nodeWithAntiquot n k (← visit d) (anonymous := true))
    | ParserDescr.sepBy p sep psep trail              => return sepBy (← visit p) sep (← visit psep) trail
    | ParserDescr.sepBy1 p sep psep trail             => return sepBy1 (← visit p) sep (← visit psep) trail
    | ParserDescr.trailingNode k prec lhsPrec d       => return trailingNode k prec lhsPrec (← visit d)
    | ParserDescr.symbol tk                           => return symbol tk
    | ParserDescr.nonReservedSymbol tk includeIdent   => return nonReservedSymbol tk includeIdent
    | ParserDescr.unicodeSymbol tk asciiTk preserve   => return unicodeSymbol tk asciiTk preserve
    | ParserDescr.parser constName                    => do
      let (_, p) ← mkParserOfConstantAux env opts constName visit
      pure p
    | ParserDescr.cat catName prec                    =>
      match getCategory categories catName with
      | some _ => pure $ categoryParser catName prec
      | none   => throwUnknownParserCategory catName
  visit d

def compileParserDescr (categories : ParserCategories) (d : ParserDescr) : ImportM Parser := do
  let { env, opts } ← read
  IO.ofExcept <| compileParserDescrCore env opts (← parserAliasesRef.get) categories d

/--
Evaluates the parser declaration `constName` in `env`, returning whether it is a leading parser.
-/
def mkParserOfConstantCore (env : Environment) (opts : Options) (aliases : AliasTable Parser)
    (categories : ParserCategories) (constName : Name) : Except String (Bool × Parser) :=
  mkParserOfConstantAux env opts constName (compileParserDescrCore env opts aliases categories)

def mkParserOfConstant (categories : ParserCategories) (constName : Name) : ImportM (Bool × Parser) := do
  let { env, opts } ← read
  IO.ofExcept <| mkParserOfConstantCore env opts (← parserAliasesRef.get) categories constName

structure ParserAttributeHook where
  /-- Called after a parser attribute is applied to a declaration. -/
  postAdd (catName : Name) (declName : Name) (builtin : Bool) : AttrM Unit

builtin_initialize parserAttributeHooks : IO.Ref (List ParserAttributeHook) ← IO.mkRef {}

def registerParserAttributeHook (hook : ParserAttributeHook) : IO Unit := do
  parserAttributeHooks.modify fun hooks => hook::hooks

def runParserAttributeHooks (catName : Name) (declName : Name) (builtin : Bool) : AttrM Unit := do
  let hooks ← parserAttributeHooks.get
  hooks.forM fun hook => hook.postAdd catName declName builtin

builtin_initialize
  registerBuiltinAttribute {
    name  := `run_builtin_parser_attribute_hooks
    descr := "explicitly run hooks normally activated by builtin parser attributes"
    add   := fun decl stx _ => do
      Attribute.Builtin.ensureNoArgs stx
      runParserAttributeHooks Name.anonymous decl (builtin := true)
  }

builtin_initialize
  registerBuiltinAttribute {
    name  := `run_parser_attribute_hooks
    descr := "explicitly run hooks normally activated by parser attributes"
    add   := fun decl stx _ => do
      Attribute.Builtin.ensureNoArgs stx
      runParserAttributeHooks Name.anonymous decl (builtin := false)
  }

/--
Returns a parser for the imported parser declaration `declName` that evaluates and compiles the
declaration on first use.
-/
private def mkLazyImportedParser (env : Environment) (opts : Options) (aliases : AliasTable Parser)
    (categories : ParserCategories) (declName : Name) (firstTokens : FirstTokens) : Parser :=
  let p : Thunk (Except String Parser) := .mk fun _ =>
    match mkParserOfConstantCore env opts aliases categories declName with
    | .ok (_, p) => .ok p
    | .error e   => .error s!"failed to load parser `{declName}`: {e}"
  {
    info := {
      firstTokens
      collectTokens := fun tks => match p.get with
        | .ok p    => p.info.collectTokens tks
        | .error _ => tks
      collectKinds := fun ks => match p.get with
        | .ok p    => p.info.collectKinds ks
        | .error _ => ks
    }
    fn := fun c s => match p.get with
      | .ok p    => p.fn c s
      | .error e => s.mkUnexpectedError e
  }

private def ParserExtension.OLeanEntry.toEntry (s : State) : OLeanEntry → ImportM Entry
  | token tk       => return Entry.token tk
  | kind k         => return Entry.kind k
  | category c d l => return Entry.category c d l
  | parser catName declName leading firstTokens prio => do
    let { env, opts } ← read
    let p := mkLazyImportedParser env opts s.aliases s.categories declName firstTokens
    return Entry.parser catName declName leading p prio

/-- On import, this runs after the imported modules' initializers, which may register aliases. -/
private def ParserExtension.mkInitial : IO ParserExtension.State := do
  let tokens     ← builtinTokenTable.get
  let kinds      ← builtinSyntaxNodeKindSetRef.get
  let categories ← builtinParserCategoriesRef.get
  let aliases    ← parserAliasesRef.get
  pure { tokens, kinds, categories, aliases }

builtin_initialize parserExtension : ParserExtension ←
  registerScopedEnvExtension {
    mkInitial       := ParserExtension.mkInitial
    addEntry        := ParserExtension.addEntryImpl
    toOLeanEntry    := ParserExtension.Entry.toOLeanEntry
    ofOLeanEntry    := ParserExtension.OLeanEntry.toEntry
  }

def getParserCategory? (env : Environment) (catName : Name) : Option ParserCategory :=
  (parserExtension.getState env).categories.find? catName

def isParserCategory (env : Environment) (catName : Name) : Bool :=
  getParserCategory? env catName |>.isSome

/-- Returns the names of the parser categories containing a parser for the syntax node kind `kind`. -/
def getSyntaxNodeKindCategories (env : Environment) (kind : SyntaxNodeKind) : Array Name := Id.run do
  let mut cats := #[]
  for (catName, cat) in (parserExtension.getState env).categories do
    if cat.kinds.contains kind then cats := cats.push catName
  return cats

def addParserCategory (env : Environment) (catName declName : Name) (behavior : LeadingIdentBehavior) : Except String Environment := do
  if isParserCategory env catName then
    throwParserCategoryAlreadyDefined catName
  else
    return parserExtension.addEntry env <| ParserExtension.Entry.category catName declName behavior

def leadingIdentBehavior (env : Environment) (catName : Name) : LeadingIdentBehavior :=
  match getCategory (parserExtension.getState env).categories catName with
  | none     => LeadingIdentBehavior.default
  | some cat => cat.behavior

def evalParserConst (declName : Name) (evalFallback? : Option ParserFn := none) : ParserFn := fun ctx s =>
  let { categories, aliases, .. } := parserExtension.getState ctx.env
  match mkParserOfConstantCore ctx.env ctx.options aliases categories declName with
  | .ok (_, p) =>
    -- We should manually register `p`'s tokens before invoking it as it might not be part of any syntax category (yet)
    adaptUncacheableContextFn (fun ctx => { ctx with tokens := p.info.collectTokens [] |>.foldl (fun tks tk => tks.insert tk tk) ctx.tokens }) p.fn ctx s
  | .error e   =>
    if let some evalFallback := evalFallback? then
      evalFallback ctx s
    else
      s.mkUnexpectedError e

register_builtin_option internal.parseQuotWithCurrentStage : Bool := {
  defValue := false
  descr    := "(Lean bootstrapping) use parsers from the current stage inside quotations"
}

/-- Interpret `declName` if possible and inside a quotation, or else run `p`. The `ParserInfo` will always be taken from `p`. -/
def evalInsideQuot (declName : Name) : Parser → Parser := withFn fun f c s =>
  if c.quotDepth > 0 && !c.suppressInsideQuot && internal.parseQuotWithCurrentStage.get c.options && c.env.contains declName then
    adaptUncacheableContextFn (fun ctx =>
      { ctx with options := ctx.options.set `interpreter.prefer_native false })
      -- HACK: silently fall back to running compiled `f` on eval error, otherwise parser imported
      -- but not meta imported can lead to silent backtracking and confusing errors such as
      -- "unexpected token `by`". Note that the above `contains` already sets a silent fallback for
      -- "not imported at all".
      (evalParserConst (evalFallback? := some f) declName) c s
  else
    f c s

def addBuiltinParser (catName : Name) (declName : Name) (leading : Bool) (p : Parser) (prio : Nat) : IO Unit := do
  let p := evalInsideQuot declName p
  let categories ← builtinParserCategoriesRef.get
  let categories ← IO.ofExcept $ addParser categories catName declName leading p prio
  builtinParserCategoriesRef.set categories
  builtinSyntaxNodeKindSetRef.modify p.info.collectKinds
  updateBuiltinTokens p.info declName

def addBuiltinLeadingParser (catName : Name) (declName : Name) (p : Parser) (prio : Nat) : IO Unit :=
  addBuiltinParser catName declName true p prio

def addBuiltinTrailingParser (catName : Name) (declName : Name) (p : TrailingParser) (prio : Nat) : IO Unit :=
  addBuiltinParser catName declName false p prio

def mkCategoryAntiquotParser (kind : Name) : Parser :=
  mkAntiquot kind.toString kind (isPseudoKind := true)

-- helper decl to work around inlining issue https://github.com/leanprover/lean4/commit/3f6de2af06dd9a25f62294129f64bc05a29ea912#r41340377
@[inline] private def mkCategoryAntiquotParserFn (kind : Name) : ParserFn :=
  (mkCategoryAntiquotParser kind).fn

def categoryParserFnImpl (catName : Name) : ParserFn := fun ctx s =>
  let catName := if catName == `syntax then `stx else catName -- temporary Hack
  let categories := (parserExtension.getState ctx.env).categories
  match getCategory categories catName with
  | some cat =>
    prattParser catName cat.tables cat.behavior (mkCategoryAntiquotParserFn catName) ctx s
  | none     => s.mkUnexpectedError ("unknown parser category '" ++ toString catName ++ "'")

builtin_initialize
  categoryParserFnRef.set categoryParserFnImpl

def addToken (tk : Token) (kind : AttributeKind) : AttrM Unit := do
  -- Recall that `ParserExtension.addEntry` is pure, and assumes `addTokenConfig` does not fail.
  -- So, we must run it here to handle exception.
  discard <| ofExcept <| addTokenConfig (parserExtension.getState (← getEnv)).tokens tk
  parserExtension.add (ParserExtension.Entry.token tk) kind

def addSyntaxNodeKind (env : Environment) (k : SyntaxNodeKind) : Environment :=
  parserExtension.addEntry env <| ParserExtension.Entry.kind k

def isValidSyntaxNodeKind (env : Environment) (k : SyntaxNodeKind) : Bool :=
  let kinds := (parserExtension.getState env).kinds
  -- accept any constant in stage 1 (i.e. when compiled by stage 0) so that
  -- we can add a built-in parser and its elaborator in the same stage
  kinds.contains k || (Internal.isStage0 () && env.contains k)

def getSyntaxNodeKinds (env : Environment) : List SyntaxNodeKind :=
  let kinds := (parserExtension.getState env).kinds
  kinds.foldl (fun ks k _ => k::ks) []

def getTokenTable (env : Environment) : TokenTable :=
  (parserExtension.getState env).tokens

set_option linter.unusedVariables.funArgs false in
-- Note: `crlfToLf` preserves logical line and column numbers for each character.
def mkInputContext (input : String) (fileName : String)
    (normalizeLineEndings := true)
    (endPos := input.rawEndPos)
    (endPos_valid : endPos ≤ input.rawEndPos := by simp) :
    InputContext :=
  let text := FileMap.ofString input
  let next := if normalizeLineEndings then
    -- Convert the stop position to a line/column position so crlf translation doesn't invalidate it
    let endPos' := text.toPosition endPos
    let text := FileMap.ofString text.source.crlfToLf
    (text, text.ofPosition endPos')
  else
    (text, endPos)
  let text := next.1
  let endPos' := next.2
  if h : endPos' ≤ text.source.rawEndPos then
    .mk text.source fileName (fileMap := text) (endPos := endPos') (endPos_valid := h)
  else
    .mk text.source fileName (fileMap := text)

def mkParserState (input : String) : ParserState :=
  { cache := initCacheForInput input }

/-- convenience function for testing -/
def runParserCategory (env : Environment) (catName : Name) (input : String) (fileName := "<input>") : Except String Syntax :=
  let p := andthenFn whitespace (categoryParserFnImpl catName)
  let ictx := mkInputContext input fileName
  let s := p.run ictx { env, options := {} } (getTokenTable env) (mkParserState input)
  if !s.allErrors.isEmpty  then
    Except.error (s.toErrorMsg ictx)
  else if ictx.atEnd s.pos then
    Except.ok s.stxStack.back
  else
    Except.error ((s.mkError "end of input").toErrorMsg ictx)

def declareBuiltinParser (addFnName : Name) (catName : Name) (declName : Name) (prio : Nat) : CoreM Unit :=
  let val := mkAppN (mkConst addFnName) #[toExpr catName, toExpr declName, mkConst declName, mkRawNatLit prio]
  declareBuiltin declName val

def declareLeadingBuiltinParser (catName : Name) (declName : Name) (prio : Nat) : CoreM Unit :=
  declareBuiltinParser `Lean.Parser.addBuiltinLeadingParser catName declName prio

def declareTrailingBuiltinParser (catName : Name) (declName : Name) (prio : Nat) : CoreM Unit :=
  declareBuiltinParser `Lean.Parser.addBuiltinTrailingParser catName declName prio

def getParserPriority (args : Syntax) : Except String Nat :=
  match args.getNumArgs with
  | 0 => pure 0
  | 1 => match (args.getArg 0).isNatLit? with
    | some prio => pure prio
    | none => throw s!"Invalid parser attribute: Numeral expected, but found `{args.getArg 0}`"
  | _ => throw "Invalid parser attribute: No argument or numeral expected"

private def BuiltinParserAttribute.add (attrName : Name) (catName : Name)
    (declName : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let prio ← Attribute.Builtin.getPrio stx
  unless kind == AttributeKind.global do throwAttrMustBeGlobal attrName kind
  let decl ← getConstInfo declName
  match decl.type with
  | Expr.const `Lean.Parser.TrailingParser _ =>
    declareTrailingBuiltinParser catName declName prio
  | Expr.const `Lean.Parser.Parser _ =>
    declareLeadingBuiltinParser catName declName prio
  | _ => throwError "Unexpected type for parser declaration: Parsers must have type `Parser` or \
    `TrailingParser`, but `{.ofConstName declName}` has type{indentExpr decl.type}"
  declareBuiltinDocStringAndRanges declName
  runParserAttributeHooks catName declName (builtin := true)

/--
The parsing tables for builtin parsers are "stored" in the extracted source code.
-/
def registerBuiltinParserAttribute (attrName declName : Name)
    (behavior := LeadingIdentBehavior.default) (ref : Name := by exact decl_name%) : IO Unit := do
  let .str ``Lean.Parser.Category s := declName
    | throw (IO.userError "`declName` should be in Lean.Parser.Category")
  let catName := Name.mkSimple s
  addBuiltinParserCategory catName declName behavior
  registerBuiltinAttribute {
    ref             := ref
    name            := attrName
    descr           := "Builtin parser"
    add             := fun declName stx kind => liftM $ BuiltinParserAttribute.add attrName catName declName stx kind
    applicationTime := AttributeApplicationTime.afterCompilation
  }

private def ParserAttribute.add (_attrName : Name) (catName : Name) (declName : Name) (stx : Syntax) (attrKind : AttributeKind) : AttrM Unit := do
  let prio ← Attribute.Builtin.getPrio stx
  let env ← getEnv
  let categories := (parserExtension.getState env).categories
  registerParserDescr declName
  let p ← mkParserOfConstant categories declName
  let leading    := p.1
  let parser     := p.2
  let tokens     := parser.info.collectTokens []
  tokens.forM fun token => do
    try
      addToken token attrKind
    catch
      | Exception.error _   msg => throwError "invalid parser `{.ofConstName declName}`, {msg}"
      | ex => throw ex
  let kinds := parser.info.collectKinds {}
  kinds.forM fun kind _ => modifyEnv fun env => addSyntaxNodeKind env kind
  let entry := ParserExtension.Entry.parser catName declName leading parser prio
  match addParser categories catName declName leading parser prio with
  | Except.error ex => throwError ex
  | Except.ok _     => parserExtension.add entry attrKind
  runParserAttributeHooks catName declName (builtin := false)

def mkParserAttributeImpl (attrName catName : Name) (ref : Name := by exact decl_name%) : AttributeImpl where
  ref                       := ref
  name                      := attrName
  descr                     := "parser"
  add declName stx attrKind := ParserAttribute.add attrName catName declName stx attrKind
  applicationTime           := AttributeApplicationTime.afterCompilation

/-- A builtin parser attribute that can be extended by users. -/
def registerBuiltinDynamicParserAttribute (attrName catName : Name) (ref : Name := by exact decl_name%) : IO Unit := do
  registerBuiltinAttribute (mkParserAttributeImpl attrName catName ref)

builtin_initialize
  registerAttributeImplBuilder `parserAttr fun ref args =>
    match args with
    | [DataValue.ofName attrName, DataValue.ofName catName] => pure $ mkParserAttributeImpl attrName catName ref
    | _ => throw "invalid parser attribute implementation builder arguments"

def registerParserCategory (env : Environment) (attrName catName : Name)
    (behavior := LeadingIdentBehavior.default) (ref : Name := by exact decl_name%) : IO Environment := do
  let env ← IO.ofExcept $ addParserCategory env catName ref behavior
  registerAttributeOfBuilder env `parserAttr ref [DataValue.ofName attrName, DataValue.ofName catName]

-- declare `term_parser` here since it is used everywhere via antiquotations

builtin_initialize registerBuiltinParserAttribute `builtin_term_parser ``Category.term

builtin_initialize registerBuiltinDynamicParserAttribute `term_parser `term

-- declare `command_parser` to break cyclic dependency
builtin_initialize registerBuiltinParserAttribute `builtin_command_parser ``Category.command

builtin_initialize registerBuiltinDynamicParserAttribute `command_parser `command

@[inline] def commandParser (rbp : Nat := 0) : Parser :=
  categoryParser `command rbp

private def withNamespaces (ids : Array Name) (addOpenSimple : Bool) : ParserFn → ParserFn := adaptUncacheableContextFn fun c =>
  let c := ids.foldl (init := c) fun c id =>
    let nss := ResolveName.resolveNamespace c.env c.currNamespace c.openDecls id
    let (env, openDecls) := nss.foldl (init := (c.env, c.openDecls)) fun (env, openDecls) ns =>
      let openDecls := if addOpenSimple then OpenDecl.simple ns [] :: openDecls else openDecls
      let env := parserExtension.activateScoped env ns
      (env, openDecls)
    { c with env, openDecls }
  let tokens := parserExtension.getState c.env |>.tokens
  { c with tokens }

def withOpenDeclFnCore (openDeclStx : Syntax) (p : ParserFn) : ParserFn := fun c s =>
  if openDeclStx.getKind == `Lean.Parser.Command.openSimple then
    withNamespaces (openDeclStx[0].getArgs.map fun stx => stx.getId) (addOpenSimple := true) p c s
  else if openDeclStx.getKind == `Lean.Parser.Command.openScoped then
    withNamespaces (openDeclStx[1].getArgs.map fun stx => stx.getId) (addOpenSimple := false) p c s
  else if openDeclStx.getKind == `Lean.Parser.Command.openOnly then
    -- It does not activate scoped attributes, nor affects namespace resolution
    p c s
  else if openDeclStx.getKind == `Lean.Parser.Command.openHiding then
    -- TODO: it does not activate scoped attributes, but it affects namespaces resolution of open decls parsed by `p`.
    p c s
  else
    p c s

/-- If the parsing stack is of the form `#[.., openCommand]`, we process the open command, and execute `p` -/
def withOpenFn (p : ParserFn) : ParserFn := fun c s =>
  if s.stxStack.size > 0 then
    let stx := s.stxStack.back
    if stx.getKind == `Lean.Parser.Command.open then
      withOpenDeclFnCore stx[1] p c s
    else
      p c s
  else
    p c s


@[inline] def withOpen : Parser → Parser := withFn withOpenFn

/-- If the parsing stack is of the form `#[.., openDecl]`, we process the open declaration, and execute `p` -/
def withOpenDeclFn (p : ParserFn) : ParserFn := fun c s =>
  if s.stxStack.size > 0 then
    let stx := s.stxStack.back
    withOpenDeclFnCore stx p c s
  else
    p c s

@[inline] def withOpenDecl : Parser → Parser := withFn withOpenDeclFn

/--
Converts the syntax of a value from a `set_option` to a `DataValue`, matching the forms accepted by
the `optionValue` parser. Returns `none` for an unrecognized value, in which case the option is left
unchanged during parsing and the error is reported during elaboration.
-/
private def optionValueToDataValue? (val : Syntax) : Option DataValue :=
  if let some s := val.isStrLit? then some (.ofString s)
  else if let some n := val.isNatLit? then some (.ofNat n)
  else if let .atom _ "true" := val then some (.ofBool true)
  else if let .atom _ "false" := val then some (.ofBool false)
  else none

/-- Sets the option named by `nameStx` to the value parsed from `valStx` in the parser context. -/
private def withSetOptionValueFnCore (nameStx valStx : Syntax) (p : ParserFn) : ParserFn :=
  match optionValueToDataValue? valStx with
  | some v =>
    adaptUncacheableContextFn (insertOption v) p
  | none => p
where
  insertOption v c := { c with
    options := c.options.insert nameStx.getId.eraseMacroScopes v
  }

/--
If the parsing stack's last element is a `set_option` command, then its value is set in the context
while parsing `p`.
-/
def withSetOptionFn (p : ParserFn) : ParserFn := fun c s =>
  if s.stxStack.size > 0 then
    let stx := s.stxStack.back
    if stx.getKind == `Lean.Parser.Command.set_option then
      withSetOptionValueFnCore stx[1] stx[3] p c s
    else
      p c s
  else
    p c s

@[inline] def withSetOption : Parser → Parser := withFn withSetOptionFn

/--
If the parsing stack ends with an the option name and value, then the option is set in the context
while parsing `p`. The value is the top of the stack and the name is the identifier two entries
below it.
-/
def withSetOptionValueFn (p : ParserFn) : ParserFn := fun c s =>
  let sz := s.stxStack.size
  if sz ≥ 3 then
    withSetOptionValueFnCore (s.stxStack.get! (sz - 3)) s.stxStack.back p c s
  else
    p c s

@[inline] def withSetOptionValue : Parser → Parser := withFn withSetOptionValueFn

/--
Helper environment extension that gives us access to built-in aliases in pure parser functions.
-/
builtin_initialize aliasExtension : EnvExtension (NameMap ParserAliasValue) ←
  registerEnvExtension parserAliasesRef.get

/-- Result of resolving a parser name. -/
inductive ParserResolution where
  /-- Reference to a category. -/
  | category (cat : Name)
  /--
  Reference to a parser declaration in the environment.  A `(Trailing)ParserDescr` if `isDescr` is
  true.
  -/
  | parser (decl : Name) (isDescr : Bool)
  /--
  Reference to a parser alias. Note that as aliases are built-in, a corresponding declaration may
  not be in the environment (yet).
  -/
  | alias (p : ParserAliasValue)

/-- Resolve the given parser name and return a list of candidates. -/
private def resolveParserNameCore (env : Environment) (opts : Options) (currNamespace : Name)
    (openDecls : List OpenDecl) (ident : Ident) : List ParserResolution := Id.run do
  let ⟨.ident (val := val) (preresolved := pre) ..⟩ := ident | return []

  let rec isParser (name : Name) : Option Bool :=
    (env.find? name).bind fun ci =>
      match ci.type with
      | .const ``Parser _ | .const ``TrailingParser _ => some false
      | .const ``ParserDescr _ | .const ``TrailingParserDescr _ => some true
      | _ => none

  for pre in pre do
    if let .decl n [] := pre then
      if let some isDescr := isParser n then
        return [.parser n isDescr]

  let erased := val.eraseMacroScopes

  if isParserCategory env erased then
    return [.category erased]

  let resolved ← ResolveName.resolveGlobalName env opts currNamespace openDecls val |>.filterMap fun
    | (name, []) => (isParser name).map fun isDescr => .parser name isDescr
    | _ => none
  unless resolved.isEmpty do
    return resolved

  -- Aliases are considered global declarations and so should be tried after scope-aware resolution
  if let some alias := aliasExtension.getState env |>.find? erased then
    return [.alias alias]

  return []

/-- Resolve the given parser name and return a list of candidates. -/
def ParserContext.resolveParserName (ctx : ParserContext) (id : Ident) (unsetExporting := false) : List ParserResolution :=
  let env := if unsetExporting then ctx.env.setExporting false else ctx.env
  Parser.resolveParserNameCore env ctx.options ctx.currNamespace ctx.openDecls id

/-- Resolve the given parser name and return a list of candidates. -/
def resolveParserName (id : Ident) : CoreM (List ParserResolution) :=
  return resolveParserNameCore (← getEnv) (← getOptions) (← getCurrNamespace) (← getOpenDecls) id

def parserOfStackFn (offset : Nat) : ParserFn := fun ctx s => Id.run do
  let stack := s.stxStack
  if stack.size < offset + 1 then
    return s.mkUnexpectedError ("failed to determine parser using syntax stack, stack is too small")
  let parserName@(.ident ..) := stack.get! (stack.size - offset - 1)
    | s.mkUnexpectedError ("failed to determine parser using syntax stack, the specified element on the stack is not an identifier")
  let iniSz := s.stackSize
  let s ← match ctx.resolveParserName ⟨parserName⟩ (unsetExporting := true) with
    | [.category cat] =>
      categoryParserFn cat ctx s
    | [.parser parserName _] =>
      adaptUncacheableContextFn (fun ctx =>
        -- static quotations such as `(e) do not use the interpreter unless the above option is set,
        -- so for consistency neither should dynamic quotations using this function
        { ctx with options := ctx.options.set `interpreter.prefer_native (!internal.parseQuotWithCurrentStage.get ctx.options) })
        (evalParserConst parserName) ctx s
    | [.alias alias] =>
      match alias with
      | .const p => p.fn ctx s
      | _ =>
        return s.mkUnexpectedError s!"parser alias {parserName}, must not take parameters"
    | _::_::_ => return s.mkUnexpectedError s!"ambiguous parser name {parserName}"
    | [] => return s.mkUnexpectedError s!"unknown parser {parserName}"
  if !s.hasError && s.stackSize != iniSz + 1 then
    return s.mkUnexpectedError "expected parser to return exactly one syntax object"
  s

def parserOfStack (offset : Nat) (prec : Nat := 0) : Parser where
  fn := adaptCacheableContextFn ({ · with prec }) (parserOfStackFn offset)

end Parser
end Lean
