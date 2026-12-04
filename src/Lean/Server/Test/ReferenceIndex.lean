/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.Test.Basic
public import Lean.Server.ReferenceIndex
import Init.Data.String.TakeDrop
import Init.Data.ToString.Macro
import Init.While
import Lean.Util.Path

/-!
Helpers for the tests of the reference index: module data, layers and readers. Readers belong to
the temporary directory of a test (`TestDir`), which closes them at its end.
-/

namespace Lean.Server.Test
open Lean.Server.ReferenceIndex Lean.Server.Storage Lean.SQLite Lean.Lsp System

/-! ## Module data -/

/--
The library directory of the build, `$BUILD_DIR/lib/lean`, or the one of the running `lean` if
`BUILD_DIR` is not set.
-/
public def buildLibDir : IO FilePath := do
  if let some dir ← IO.getEnv "BUILD_DIR" then
    return FilePath.mk dir / "lib" / "lean"
  return (← IO.appDir) / ".." / "lib" / "lean"

/-- The module data of the artifact of the core module `module` in the build. -/
public def readBuildIlean (module : Name) : IO Ilean := do
  let path := modToFilePath (← buildLibDir) module "ilean"
  match ← Ilean.read path with
  | .ok decoded => return decoded.ilean
  | .error e => throw <| .userError s!"cannot read {path}: {e}"

/--
The core modules whose artifacts lie directly in the directory of `parent` in the build, sorted.
-/
public def readBuildModulesIn (parent : Name) : IO (Array Name) := do
  let mut dir ← buildLibDir
  for c in parent.components do
    dir := dir / c.toString
  let mut modules := #[]
  for entry in ← dir.readDir do
    if entry.path.extension == some "ilean" then
      if let some stem := entry.path.fileStem then
        modules := modules.push (Name.str parent stem)
  return modules.qsort Name.lt

/-- A reference to one character on line `line`, at `character`, in the declaration `parent?`. -/
public def loc (line character : Nat) (parent? : Option String := none) : RefInfo.Location :=
  .mk ⟨⟨line, character⟩, ⟨line, character + 1⟩⟩ parent?

/-- Module data of `module` with the references `refs`, without imports and declarations. -/
public def mkIlean (module : Name) (refs : Array (RefIdent × RefInfo)) : Ilean := {
  module
  directImports := #[]
  references := Std.TreeMap.ofArray refs compare
  decls := {}
}

/-- Module data of `module` with a definition of each of `names`, the `i`-th one on line `i`. -/
public def definitionsIlean (module : Name) (names : Array String) : Ilean :=
  mkIlean module <| names.zipIdx.map fun (name, line) =>
    (.const module.toString name, { definition? := some (loc line 0), usages := #[] })

/--
Module data of `module` with one definition, `<module>.d` on line `line`. Tests tell the versions of
a module apart by this line (`readDefinitionLine?`, `readDeltaModules`).
-/
public def definitionIlean (module : Name) (line : Nat) : Ilean :=
  mkIlean module
    #[(.const module.toString s!"{module}.d", { definition? := some (loc line 0), usages := #[] })]

/-! ## Layers -/

/--
Creates a layer of `kind` at `path` with its schema and returns its indexer. A base file gets the
journal mode of its producers, and a mutable layer the settings of its writers.
-/
public def createLayer (path : FilePath) (kind : LayerKind) : IO Indexer := do
  let db ← Connection.open path
  if kind == .base then
    db.exec "PRAGMA journal_mode = DELETE"
  else
    configureMutable db kind (cacheKiB := 512)
  createSchema db kind
  Indexer.new db kind

/-- Writes `ileans` in one batch of `ix`, each module with the content hash of its artifact. -/
public def writeModules (ix : Indexer) (ileans : Array Ilean) : IO Unit :=
  ix.withBatch do
    for i in ileans do
      ix.writeModule i (some (Ilean.encodeBody i).hash)

/--
Writes a base file with `ileans` to `path` as producers do: into a temporary file, which then
replaces `path`.
-/
public def writeBaseFile (path : FilePath) (ileans : Array Ilean) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  let tmp := path.addExtension "tmp"
  let ix ← createLayer tmp .base
  writeModules ix ileans
  ix.finishFirstBuild
  ix.db.close
  IO.FS.replaceFile tmp path

/-- The numbers of entries of the dictionaries of a layer that no row uses. -/
public structure UnusedEntries where
  /-- The number of entries of the dictionary `name` of a layer that no row of this layer uses. -/
  names : Nat
  /-- The number of entries of the dictionary `ident` of a layer that no row of this layer uses. -/
  idents : Nat
deriving BEq, Repr

/--
The queries that give the ids of the dictionaries `name` and `ident` that the rows of a layer use.
Each query gives the values of one column, in a result column `id`.
-/
structure DictionaryUses where
  /-- One query for each column that holds ids of the dictionary `name`. -/
  nameUses : Array String
  /-- One query for each column that holds ids of the dictionary `ident`. -/
  identUses : Array String

/--
Reads the columns of `db` that hold ids of the dictionaries `name` and `ident`: the columns named
`…name_id` and `ident_id` of all tables. So the result follows the schema of `db`, and not the
column list of the cleanup of the dictionaries.
-/
def readDictionaryUses (db : Connection) : IO DictionaryUses := do
  let tables ←
    collectRows (← db.prepare "SELECT name FROM sqlite_schema WHERE type = 'table'") #[]
      (·.columnText 0)
  let mut nameUses := #[]
  let mut identUses := #[]
  for table in tables do
    let columns ←
      collectRows (← db.prepare "SELECT name FROM pragma_table_info(?)") #[.text table]
        (·.columnText 0)
    for column in columns do
      let use := s!"SELECT {column} AS id FROM {table} WHERE {column} IS NOT NULL"
      if column.endsWith "name_id" then
        nameUses := nameUses.push use
      else if column == "ident_id" then
        identUses := identUses.push use
  return { nameUses, identUses }

/--
Counts the entries of the dictionaries `name` and `ident` of `db` that no row uses. Rows use them
through the columns named `…name_id` and `ident_id` of all tables, so the count follows the schema.
-/
public def readUnusedEntries (db : Connection) : IO UnusedEntries := do
  let uses ← readDictionaryUses db
  return {
    names := ← countUnused db "name" uses.nameUses
    idents := ← countUnused db "ident" uses.identUses
  }
where
  /-- The number of rows of `dictionary` in `db` whose id none of the queries `uses` gives. -/
  countUnused (db : Connection) (dictionary : String) (uses : Array String) : IO Nat := do
    let used := if uses.isEmpty then "SELECT NULL" else " UNION ".intercalate uses.toList
    let count? ← db.queryInt64? s!"SELECT count(*) FROM {dictionary} WHERE id NOT IN ({used})"
    return (count?.getD 0).toNatClampNeg

/--
Counts the ids of the dictionaries `name` and `ident` in the rows of `db` that have no entry in
their dictionary, over all columns named `…name_id` and `ident_id`. A cleanup of the dictionaries
that deletes an entry in use leaves such ids.
-/
public def readIdsWithoutEntry (db : Connection) : IO Nat := do
  let uses ← readDictionaryUses db
  let mut count := 0
  for use in uses.nameUses do
    count := count + (← countWithoutEntry db "name" use)
  for use in uses.identUses do
    count := count + (← countWithoutEntry db "ident" use)
  return count
where
  /-- The number of ids that the query `use` gives and that `dictionary` in `db` does not hold. -/
  countWithoutEntry (db : Connection) (dictionary use : String) : IO Nat := do
    let count? ←
      db.queryInt64?
        s!"SELECT count(*) FROM ({use}) WHERE id NOT IN (SELECT id FROM {dictionary})"
    return (count?.getD 0).toNatClampNeg

/-! ## Readers -/

/-- Ignores the errors of layers, for readers of layers that can be missing. -/
public def ignoreLayerErrors (_ : LayerSpec) (_ : IO.Error) : IO Unit := pure ()

/--
Throws the error `e` of the layer `spec`, with the path of this layer. As the `onError` of a reader,
it fails each request that gets an error of a layer.
-/
public def failOnLayerError (spec : LayerSpec) (e : IO.Error) : IO Unit :=
  throw <| .userError s!"{spec.path}: {e}"

/--
Opens a reader of `layers`, in order of precedence, which `d` closes at its end. `onError` gets the
errors of layers that cannot be used (`Reader.new`).
-/
public def TestDir.openReader
    (d : TestDir) (layers : Array LayerSpec) (onError : LayerSpec → IO.Error → IO Unit)
    : IO Reader := do
  let r ← Reader.new layers onError
  d.onRelease r.close
  return r

/-- Runs `act` in a request session of `r` that nobody cancels. -/
public def withSession {Result : Type} (r : Reader) (act : RequestSession → CancellableM Result)
    : IO Result :=
  uncancelled (r.withRequestSession act)

/--
The references of `ident` in the index of `r`, with its definition, each as
`<module>@<line>:<character>`, sorted.
-/
public def readReferences (r : Reader) (ident : RefIdent) : IO (Array String) :=
  withSession r fun s => do
    let found ←
      s.findReferences ident (isDefinitionIncluded := true) (limit := 100000)
        (keep := fun _ => pure true)
    let locations :=
      found.locations.map fun l => s!"{l.module}@{l.range.start.line}:{l.range.start.character}"
    return locations.qsort (· < ·)

end Lean.Server.Test
