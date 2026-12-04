/-
Copyright (c) 2022 Joscha Mennicken. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joscha Mennicken
-/
module

prelude
public import Lean.Data.Lsp.Basic
public import Lean.Data.JsonRpc
public import Lean.Data.DeclarationRange
public import Init.Data.Array.GetLit
public import Init.Data.Range.Polymorphic

public section

set_option linter.missingDocs true -- keep it documented

/-! This file contains the types of the messages between the watchdog and the workers, which are
not visible externally to users of the LSP server, and the types of the reference data of a module.
-/

namespace Lean.Lsp

/-- Information about a single import statement. -/
structure ImportInfo where
  /-- Name of the module that is imported. -/
  module    : String
  /-- Whether the module is being imported via `private import`. -/
  isPrivate : Bool
  /-- Whether the module is being imported via `import all`. -/
  isAll     : Bool
  /-- Whether the module is being imported via `meta import`. -/
  isMeta    : Bool
  deriving Inhabited

/--
Identifier of a reference.
-/
-- Names are represented by strings to avoid having to parse them to `Name`,
-- which is relatively expensive. Most uses of these names only need equality, anyways.
inductive RefIdent where
  /-- Named identifier. These are used in all references that are globally available. -/
  | const (moduleName : String) (identName : String) : RefIdent
  /-- Unnamed identifier. These are used for all local references. -/
  | fvar (moduleName : String) (id : String) : RefIdent
  deriving BEq, Hashable, Inhabited, Ord

/-- Position information for a declaration. Inlined to reduce memory consumption. -/
structure DeclInfo where
  /-- Start line of range. -/
  rangeStartPosLine : Nat
  /-- Start character of range. -/
  rangeStartPosCharacter : Nat
  /-- End line of range. -/
  rangeEndPosLine : Nat
  /-- End character of range. -/
  rangeEndPosCharacter : Nat
  /-- Start line of selection range. -/
  selectionRangeStartPosLine : Nat
  /-- Start character of selection range. -/
  selectionRangeStartPosCharacter : Nat
  /-- End line of selection range. -/
  selectionRangeEndPosLine : Nat
  /-- End character of selection range. -/
  selectionRangeEndPosCharacter : Nat

/-- Converts a set of `DeclarationRanges` to a `DeclInfo`. -/
def DeclInfo.ofDeclarationRanges (r : DeclarationRanges) : DeclInfo where
  rangeStartPosLine := r.range.pos.line - 1
  rangeStartPosCharacter := r.range.charUtf16
  rangeEndPosLine := r.range.endPos.line - 1
  rangeEndPosCharacter := r.range.endCharUtf16
  selectionRangeStartPosLine := r.selectionRange.pos.line - 1
  selectionRangeStartPosCharacter := r.selectionRange.charUtf16
  selectionRangeEndPosLine := r.selectionRange.endPos.line - 1
  selectionRangeEndPosCharacter := r.selectionRange.endCharUtf16

/-- Range of this parent decl. -/
def DeclInfo.range (i : DeclInfo) : Lsp.Range :=
  ⟨⟨i.rangeStartPosLine, i.rangeStartPosCharacter⟩, ⟨i.rangeEndPosLine, i.rangeEndPosCharacter⟩⟩

/-- Selection range of this parent decl. -/
def DeclInfo.selectionRange (i : DeclInfo) : Lsp.Range :=
  ⟨⟨i.selectionRangeStartPosLine, i.selectionRangeStartPosCharacter⟩,
    ⟨i.selectionRangeEndPosLine, i.selectionRangeEndPosCharacter⟩⟩

/-- Declarations of a file with associated position information. -/
@[expose] def Decls := Std.TreeMap String DeclInfo
  deriving EmptyCollection, ForIn Id

/--
Denotes the range of a reference, as well as the parent declaration of the reference.
If the reference is itself a declaration, then it contains no parent declaration.
The position information is inlined to reduce memory consumption.
-/
structure RefInfo.Location where
  mk' ::
  /-- Start line of the range of this location. -/
  startPosLine : Nat
  /-- Start character of the range of this location. -/
  startPosCharacter : Nat
  /-- End line of the range of this location. -/
  endPosLine : Nat
  /-- End character of the range of this location. -/
  endPosCharacter : Nat
  /--
  Parent declaration of the reference. Empty string if the reference is itself a declaration.
  We do not use `Option` for memory consumption reasons.
  -/
  parentDecl : String
deriving Inhabited

/-- Creates a `RefInfo.Location`. -/
def RefInfo.Location.mk (range : Lsp.Range) (parentDecl? : Option String) : RefInfo.Location where
  startPosLine := range.start.line
  startPosCharacter := range.start.character
  endPosLine := range.end.line
  endPosCharacter := range.end.character
  parentDecl := parentDecl?.getD ""

/-- Range of this location. -/
def RefInfo.Location.range (l : RefInfo.Location) : Lsp.Range :=
  ⟨⟨l.startPosLine, l.startPosCharacter⟩, ⟨l.endPosLine, l.endPosCharacter⟩⟩

/-- Name of the parent declaration of this location. -/
def RefInfo.Location.parentDecl? (l : RefInfo.Location) : Option String :=
  if l.parentDecl.isEmpty then
    none
  else
    some l.parentDecl

/-- Definition site and usage sites of a reference. Obtained from `Lean.Server.RefInfo`. -/
structure RefInfo where
  /-- Definition site of the reference. May be `none` when we cannot find a definition site. -/
  definition? : Option RefInfo.Location
  /-- Usage sites of the reference. -/
  usages      : Array RefInfo.Location

/-- References from a single module/file -/
@[expose] def ModuleRefs := Std.TreeMap RefIdent RefInfo
  deriving EmptyCollection

instance [Monad m] : ForIn m ModuleRefs (RefIdent × RefInfo) :=
  inferInstanceAs (ForIn m (Std.TreeMap RefIdent RefInfo) _)

/--
Used in the `$/lean/importClosure` watchdog <- worker notification.
Contains the full import closure of the file managed by a worker.
-/
structure LeanImportClosureParams where
  /-- Full import closure of the file. -/
  importClosure : Array DocumentUri
  /--
  The names of the modules in the full import closure of the file that a file worker manages, also
  of the modules without a source file.
  -/
  modules : Array String
  deriving FromJson, ToJson

/--
Used in the `$/lean/importClosure` watchdog -> worker notification.
Informs the worker that one of its dependencies has gone stale and likely needs to be rebuilt.
-/
structure LeanStaleDependencyParams where
  /-- The dependency that is stale. -/
  staleDependency : DocumentUri
  deriving FromJson, ToJson

/-- LSP type for `Lean.OpenDecl`. -/
inductive OpenNamespace
  /-- All declarations in `«namespace»` are opened, except for `exceptions`. -/
  | allExcept («namespace» : Name) (exceptions : Array Name)
  /-- The declaration `«from»` is renamed to `to`. -/
  | renamed («from» : Name) (to : Name)

/-- An auto-import query for an unknown identifier. -/
structure LeanModuleQuery where
  /-- Identifier (potentially partial) to query. -/
  identifier : String
  /--
  Namespaces that are open at the position of `identifier`.
  Used for accurately matching declarations against `identifier` in context.
  -/
  openNamespaces : Array OpenNamespace

/-- Result entry of a module query. -/
structure LeanIdentifier where
  /-- Module that `decl` is defined in. -/
  module : Name
  /-- Full name of the declaration that matches the query. -/
  decl : Name
  /-- Whether this `decl` matched the query exactly. -/
  isExactMatch : Bool

/--
Result for a single module query: exact matches first, then other matches with the shortest names
first.
-/
abbrev LeanQueriedModule := Array LeanIdentifier

/-- Name of a declaration in a given module. -/
structure LeanDeclIdent where
  /-- Name of the module that this identifier is in. -/
  module : Name
  /-- Name of the declaration. -/
  decl   : Name

/--
`LocationLink` with additional meta-data that allows a file worker to resolve the range of this
`LocationLink` with the reference index. This is necessary because the position information from
the .olean may be stale (e.g. if the user has edited the file that the definition is from, but
neither saved or built it), while the live layer of the index holds the current positions.
-/
structure LeanLocationLink extends LocationLink where
  /-- Identifier that caused this location link. -/
  ident? : Option LeanDeclIdent
  /--
  Whether this location link was generated by a fallback handler.
  If a file worker cannot produce any non-fallback location links for a request, it tries again
  with the definitions that the reference index has for the identifiers at the position of this
  request.
  -/
  isDefault : Bool

end Lean.Lsp
