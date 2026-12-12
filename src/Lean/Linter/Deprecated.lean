/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Basic
import Lean.Deprecation
import Lean.Linter.Init
import Lean.Elab.InfoTree.Main
import Lean.ExtraModUses
public import Lean.Meta.Hint
import Init.Data.List.MapIdx
import Init.Omega
import Std.Time.Format
import Std.Time.Zoned

public section

namespace Lean.Linter

open Meta

register_builtin_option linter.deprecated : Bool := {
  defValue := true
  descr := "if true, generate deprecation warnings"
}

register_builtin_option linter.deprecated.deprecatedTarget : Bool := {
  defValue := true
  descr := "if true, warn when a `@[deprecated]` attribute points at a declaration that is \
    itself deprecated"
}

register_builtin_option linter.deprecated.automationAttr : Bool := {
  defValue := true
  descr := "if true, warn when a deprecated declaration is tagged with an attribute such as `simp` \
    or `grind` that lets automation use it without a deprecation warning"
}

structure DeprecationEntry where
  newName? : Option Name := none
  text? : Option String := none
  since? : Option String := none
  deriving Inhabited

/-- The current date in the local time zone, falling back to UTC if the time zone is unavailable. -/
private def currentDate : IO Std.Time.PlainDate := do
  try Std.Time.PlainDate.now catch _ =>
    return (Std.Time.DateTime.ofTimestamp (← Std.Time.Timestamp.now) .UTC).toPlainDate

/--
Creates a hint for a missing `(since := "...")` clause that offers to append one with the current
date to the deprecation syntax `stx`. Returns the empty message if `stx` has no source position.
-/
def mkSinceHint (stx : Syntax) : CoreM MessageData := do
  let some insertPos := stx.getTailPos? (canonicalOnly := true) | return .nil
  let since := s!"(since := \"{(← currentDate).toLeanDateString}\")"
  MessageData.hint "Add the current date:" (ref? := stx) #[{
    suggestion := " " ++ since
    messageData? := some since
    span? := Syntax.ofRange ⟨insertPos, insertPos⟩
    diffGranularity := .none
    toCodeActionTitle? := some fun _ => s!"Try this: {since}"
  }]

/--
This is the predicate we use to decide whether the old and new type of a declaration differ for the
purpose of error reporting.
-/
private def areTypesReduciblyDefEq (decl₁ decl₂ : ConstantVal) : MetaM Bool := do
  if decl₁.levelParams.length != decl₂.levelParams.length then
    return false
  let levels := decl₁.levelParams.mapIdx fun i _ => mkLevelParam <| Name.num `_deprecated i
  let type₁ := decl₁.instantiateTypeLevelParams levels
  let type₂ := decl₂.instantiateTypeLevelParams levels
  withReducible <| isDefEqGuarded type₁ type₂

builtin_initialize deprecatedAttr : ParametricAttribute DeprecationEntry ←
  let ext ← registerParametricAttributeExt (α := DeprecationEntry) `Lean.Linter.deprecatedAttr
    (preserveOrder := false)
  registerParametricAttributeForExt (ext := ext) {
    name := `deprecated
    descr := "mark declaration as deprecated",
    getParam := fun declName stx => do
      let `(attr| deprecated $[$id?]? $[$text?]? $[$typeChanged?]? $[(since := $since?)]?) := stx
        | throwError "Invalid `[deprecated]` attribute syntax"
      let newName? ← id?.mapM Elab.realizeGlobalConstNoOverloadWithInfo
      if newName? == some declName then
        throwError "Invalid `[deprecated]` attribute: `{.ofConstName declName true}` cannot be deprecated in favor of itself"
      if let some newName := newName? then
        recordExtraModUseFromDecl (isMeta := false) newName
        if getLinterValue linter.deprecated (← getLinterOptions) then
          let env ← getEnv
          if linter.deprecated.deprecatedTarget.get (← getOptions) then
            let disableNote : MessageData := .note m!"This warning can be disabled with \
              `set_option {linter.deprecated.deprecatedTarget.name} false`"
            if let some entry := ParametricAttribute.getParamFromExt? ext (preserveOrder := false) env newName then
              match entry.newName? with
              | none =>
                logWarning <| m!"`{.ofConstName newName true}` is itself deprecated, but without an \
                  explicit replacement; `{.ofConstName declName true}` is being deprecated in favor \
                  of a deprecated declaration" ++ disableNote
              | some next =>
                if next != newName then
                  let mut msg := m!"`{.ofConstName newName true}` is itself deprecated in favor of \
                    `{.ofConstName next true}`; consider deprecating `{.ofConstName declName true}` \
                    in favor of `{.ofConstName next true}` instead" ++ disableNote
                  if let some id := id? then
                    if (id.raw.getRange? (canonicalOnly := true)).isSome then
                      if let some replacement ← MetaM.run' <| unresolveNameGlobalAvoidingLocals? next then
                        msg := msg ++ (← MessageData.hint
                          m!"Deprecate in favor of `{.ofConstName next true}` instead:"
                          #[replacement.toString] (ref? := some id.raw))
                  logWarning msg
          if let some oldDecl := env.findConstVal? declName then
            if let some newDecl := env.findConstVal? newName then
              if ← MetaM.run' <| areTypesReduciblyDefEq oldDecl newDecl then
                if typeChanged?.isSome then
                  logWarning "The `+typeChanged` marker is not needed because the updated constant has the same type."
              else if typeChanged?.isNone then
                let insertPos? := text?.bind (·.raw.getTailPos? (canonicalOnly := true)) <|>
                  id?.bind (·.raw.getTailPos? (canonicalOnly := true))
                let hint ← if let some insertPos := insertPos? then
                  MessageData.hint "Add `+typeChanged`:" #[{
                    suggestion := " +typeChanged"
                    messageData? := some "+typeChanged"
                    span? := Syntax.ofRange ⟨insertPos, insertPos⟩
                    diffGranularity := .none
                    toCodeActionTitle? := some fun _ => "Try this: +typeChanged"
                  }]
                else
                  pure <| MessageData.hint' "Add `+typeChanged` to silence this warning."
                logWarning <|
                  m!"The updated constant has a different type:\
                    {indentExpr newDecl.type}\ninstead of{indentExpr oldDecl.type}\n\n\
                    This suggests that addressing the deprecation might be more involved than \
                    simply replacing the old name with the new name. This is often expected, but \
                    sometimes it indicates that the deprecation is in favor of the wrong \
                    declaration, or that there is a mistake in one of the statements.\n\n\
                    If the type difference is intentional, use `+typeChanged` to silence this \
                    warning." ++ hint
      let text? := text?.map TSyntax.getString
      let since? := since?.map TSyntax.getString
      if id?.isNone && text?.isNone then
        logWarning "`[deprecated]` attribute should specify either a new name or a deprecation message"
      if since?.isNone then
        logWarning <| m!"`[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`" ++
          (← mkSinceHint stx)
      return { newName?, text?, since? }
  }

def setDeprecated {m} [Monad m] [MonadEnv m] [MonadError m] (declName : Name) (entry : DeprecationEntry) : m Unit := do
  let env ← getEnv
  match deprecatedAttr.setParam env declName entry with
  | Except.ok env   => setEnv env
  | Except.error ex => throwError ex

def isDeprecated (env : Environment) (declName : Name) : Bool :=
  Option.isSome <| deprecatedAttr.getParam? env declName

def _root_.Lean.MessageData.isDeprecationWarning (msg : MessageData) : Bool :=
  msg.hasTag (· == ``deprecatedAttr)

def getDeprecatedNewName (env : Environment) (declName : Name) : Option Name := do
  (← deprecatedAttr.getParam? env declName).newName?

/--
How a deprecation warning for a constant with a replacement suggests switching to the replacement.
Suggestions are only made when the replacement has the same type as the deprecated constant.
-/
inductive DeprecationHint where
  /-- No suggestion. -/
  | none
  /--
  If the current ref is an identifier that resolves to the deprecated constant, offers to replace it
  with the shortest name that resolves to the replacement.
  -/
  | ident
  /--
  Appends the message computed from the name of the replacement, such as a hint for syntax other
  than a plain identifier, or a note explaining why no hint is offered.
  -/
  | custom (mk : Name → MetaM MessageData)

/--
Creates a hint that offers to replace `ref` by `replacement`. Returns the empty message if `ref`
has no source position.
-/
def mkReplacementHint (ref : Syntax) (replacement : String) : MetaM MessageData := do
  unless (ref.getRange? (canonicalOnly := true)).isSome do return .nil
  m!"Replace the deprecated name:".hint #[replacement] (ref? := some ref)

/--
Creates the hint offered by `DeprecationHint.ident`: if the current ref is an identifier that
resolves to `declName`, offers to replace it with the shortest name that resolves to `newName`.
-/
def mkIdentHint (declName newName : Name) : MetaM MessageData := do
  let ref ← getRef
  let .ident _ _ writtenName _ := ref | return .nil
  if writtenName.hasMacroScopes then return .nil
  unless (← resolveGlobalName writtenName) == [(declName, [])] do return .nil
  let some replacement ← unresolveNameGlobalAvoidingLocals? newName | return .nil
  mkReplacementHint ref replacement.toString

/--
Reports a use of `declName` at the current ref if it is deprecated. Callers should usually use
`checkDeprecatedAt`, which respects `Core.Context.checkDeprecated`.
-/
def checkDeprecated (declName : Name) (hint : DeprecationHint) : MetaM Unit := do
  if getLinterValue linter.deprecated (← getLinterOptions) then
    let some attr := deprecatedAttr.getParam? (← getEnv) declName | pure ()
    unless Deprecation.shouldWarnForDecl (← getEnv) (← getOptions) declName attr.since? do
      return
    let extraMsg ← match attr.text?, attr.newName? with
      | some text, _ => pure m!": {text}"
      | none, none => pure m!""
      | none, some newName => do
        let mut msg := m!": Use `{.ofConstName newName true}` instead"
        let env ← getEnv
        let oldPfx := declName.getPrefix
        let newPfx := newName.getPrefix
        let some oldDecl := env.findConstVal? declName | pure msg
        let some newDecl := env.findConstVal? newName | pure msg
        let typesReduciblyDefEq ← areTypesReduciblyDefEq oldDecl newDecl
        if !typesReduciblyDefEq then
          msg := msg ++ .note m!"The updated constant has a different type:{indentExpr newDecl.type}\
            \ninstead of{indentExpr oldDecl.type}"
        unless oldPfx.isAnonymous do
          -- Check namespace, then visibility, exclusively and in this order, to avoid redundancy
          if oldPfx != newPfx then
            let changeEx := if let .str _ oldRoot := declName then
              m!" (e.g., from `x.{oldRoot}` to `{.ofConstName newName} x`)"
            else .nil
            msg := msg ++ .note m!"The updated constant is in a different namespace. \
              Dot notation may need to be changed{changeEx}."
          else if !(isProtected env declName) && isProtected env newName then
            let pfxCompStr := match newPfx.revIter.take 2 |>.toList with
              | [last, _] => m!"at least the last component `{last}` of "
              | _ => ""
            msg := msg ++ .note m!"`{.ofConstName newName true}` is protected. References to this \
              constant must include {pfxCompStr}its prefix `{newPfx}` even when inside its namespace."
        if typesReduciblyDefEq then
          match hint with
          | .none => pure ()
          | .ident => msg := msg ++ (← mkIdentHint declName newName)
          | .custom mk => msg := msg ++ (← mk newName)
        pure msg
    logWarning <| .tagged ``deprecatedAttr <|
      m!"`{.ofConstName declName true}` has been deprecated" ++ extraMsg

/--
Reports a use of `declName` at `ref` if it is deprecated, unless deprecation checks are disabled at
`ref` (see `Core.Context.checkDeprecated`).
-/
def checkDeprecatedAt (ref : Syntax) (declName : Name) (hint : DeprecationHint := .ident) :
    MetaM Unit :=
  withRef ref do
    if (← Core.shouldCheckDeprecated ref) then
      checkDeprecated declName hint

/--
Creates a suggestion that removes `elems[i]` from the list `elems` in the source of `whole`, together
with the separator after it, or before it if it is the last element. If it is the only element, the
suggestion removes `whole` instead. Returns `none` if any of the syntax
has no position in the current file.
-/
def mkListRemovalSuggestion (whole : Syntax) (elems : Array Syntax) (i : Nat) :
    CoreM (Option Hint.Suggestion) := do
  let source := (← getFileMap).source
  -- Syntax that a metaprogram parsed from a string has positions in that string, not in the file
  unless whole.getSubstring?.map (·.str) |>.isEqSome source do return none
  let some range := whole.getRange? (canonicalOnly := true) | return none
  let some ranges := elems.mapM (·.getRange? (canonicalOnly := true)) | return none
  let some elem := ranges[i]? | return none
  if ranges.size == 1 then
    return some { suggestion := "", span? := whole }
  let (cutStart, cutStop) := match ranges[i + 1]? with
    | some next => (elem.start, next.start)
    | none => (ranges[i - 1]!.stop, elem.stop)
  let text := range.start.extract source cutStart ++ cutStop.extract source range.stop
  return some { suggestion := text, span? := whole }

/--
Returns the inductive type that `declName` is a constructor, projection or parent projection of, if
any.
-/
private def ownerType? (env : Environment) (declName : Name) : Option Name := do
  let ctorName := env.getProjectionFnInfo? declName |>.map (·.ctorName) |>.getD declName
  -- `find?` would wait for the body of a definition that is still being elaborated
  if let some c := env.findAsync? ctorName then
    if c.kind == .ctor then
      if let .ctorInfo info := c.toConstantInfo then
        return info.induct
  let structName := declName.getPrefix
  let info ← getStructureInfo? env structName
  guard <| info.parentInfo.any (·.projFn == declName)
  return structName

/--
Reports that `declName` is deprecated but tagged with `attrName` at `ref`, where `attrName` adds
declarations to a set used by automation (see `isAutomationAttr`). Automation uses such declarations
without a deprecation warning, so the hint offers `removal?` to remove the attribute.
-/
def checkDeprecatedAutomationAttr (ref : Syntax) (declName attrName : Name)
    (removal? : Option Hint.Suggestion) : MetaM Unit :=
  withRef ref do
    unless getLinterValue linter.deprecated (← getLinterOptions) do return
    unless linter.deprecated.automationAttr.get (← getOptions) do return
    -- Not `Core.shouldCheckDeprecated`, which is disabled in the declaration being deprecated
    unless ref.getHeadInfo matches .original .. do return
    let env ← getEnv
    let some attr := deprecatedAttr.getParam? env declName | return
    unless Deprecation.shouldWarnForDecl env (← getOptions) declName attr.since? do return
    -- If automation only uses `declName` on terms that mention a deprecated declaration, those uses
    -- go away when that declaration is removed. This holds even for instances, whose use is not
    -- reported, and for the constructors and projections of a deprecated type.
    let p n := isDeprecated env n || (ownerType? env n).any (isDeprecated env)
    let isGuarded ← try isAutomationAttrGuardedBy attrName p declName ref
      catch _ => pure false
    if isGuarded then return
    let hint ← match removal? with
      | some removal => m!"Remove the attribute:".hint #[removal]
      | none => pure .nil
    logWarning <| m!"`{.ofConstName declName true}` is deprecated, but the `[{attrName}]` attribute \
      lets automation use it without a deprecation warning" ++ hint ++ .note m!"Removing the \
      attribute may break proofs that rely on it. If it needs to be kept for now, this warning can \
      be disabled with `set_option {linter.deprecated.automationAttr.name} false in`"

builtin_initialize Core.checkDeprecatedAtRef.set fun ref declName =>
  (checkDeprecatedAt ref declName).run'
