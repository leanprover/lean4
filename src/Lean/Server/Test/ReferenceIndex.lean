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
Helpers for the tests of the reference index: module data and their artifacts, layers, readers,
workspaces with maintainers, and writers of the live layer. Readers and maintainers belong to the
temporary directory of a test (`TestDir`), which closes and stops them at its end.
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

/-- Writes the artifact of `i` below the library directory `dir`, as `lean -i` does. -/
public def writeArtifact (dir : FilePath) (i : Ilean) : IO Unit := do
  let path := modToFilePath dir i.module "ilean"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  i.write path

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

/-- The line of the definition `<module>.d` of `definitionIlean` in the index of `r`. -/
public def readDefinitionLine? (r : Reader) (module : Name) : IO (Option Nat) :=
  withSession r fun s => do
    let some l ← s.findDefinition? (.const module.toString s!"{module}.d")
      | return none
    return some l.range.start.line

/-! ## Workspaces and maintainers -/

/-- Creates the Lake workspace `name` in `d`: a directory with a `lakefile.toml`. -/
public def TestDir.createWorkspace (d : TestDir) (name : String) : IO FilePath := do
  let ws := d.path / name
  IO.FS.createDirAll ws
  IO.FS.writeFile (ws / "lakefile.toml") s!"name = \"{name}\"\n"
  return ws

/--
Sets up the index files of a watchdog in `workspace` with the toolchain `toolchain`, which `d` stops
at its end. The toolchain is the name of a directory in `d`; only the key of the delta depends on
it. A watchdog outside a Lake workspace gets its session directory below `d`.
-/
public def TestDir.startIndexFiles (d : TestDir) (workspace : FilePath) (toolchain := "toolchain")
    : IO IndexFiles := do
  let files ←
    IndexFiles.start workspace (d.path / toolchain) (sessionsRoot? := some (d.path / "sessions"))
  d.onRelease files.stop
  return files

/-- A maintainer of a test, with the messages that it logs and its progress reports. -/
public structure TestMaintainer where
  /-- The maintainer of the delta that a test started with `TestDir.startMaintainer`. -/
  maintainer : Maintainer
  /--
  The index files of the watchdog whose delta the maintainer of a test
  (`TestMaintainer.maintainer`) writes.
  -/
  files : IndexFiles
  /--
  The messages that the maintainer of a test (`TestMaintainer.maintainer`) logged with
  `Maintainer.Config.log`, in order.
  -/
  logs : Std.Mutex (Array String)
  /--
  The progress reports that the maintainer of a test (`TestMaintainer.maintainer`) made with
  `Maintainer.Config.onFirstBuildProgress`, in order: `<done>/<total>` while the first build of the
  delta runs, and `done` at the end of the first build.
  -/
  progress : Std.Mutex (Array String)

/--
Starts a maintainer of the delta of `files` for the library directories of `searchPath`, which `d`
stops at its end. It removes the data of deleted artifacts at once. `adjust` changes its settings.
-/
public def TestDir.startMaintainer
    (d : TestDir) (files : IndexFiles) (searchPath : Array FilePath)
    (adjust : Maintainer.Config → Maintainer.Config := id)
    : IO TestMaintainer := do
  -- `Maintainer.start` sets the temporary directory of SQLite for the whole process, to a directory
  -- that goes away with `d`. Only the first call has an effect, so this one sets it to the parent of
  -- `d`, which stays.
  if let some parent := d.path.parent then
    setTempDirectory parent.toString
  let logs ← Std.Mutex.new #[]
  let progress ← Std.Mutex.new #[]
  let config :=
    adjust {
      indexFiles := files
      removalDelayMs := 0
      log := fun msg => logs.atomically (modify (·.push msg))
      onFirstBuildProgress := fun progress? =>
        let report :=
          match progress? with
          | some p => s!"{p.done}/{p.total}"
          | none => "done"
        progress.atomically (modify (·.push report))
    }
  let maintainer ← Maintainer.start searchPath config
  d.onRelease do (← maintainer.stop).wait
  return { maintainer, files, logs, progress }

namespace TestMaintainer

/-- Waits until the maintainer is idle after all earlier commands. -/
public def waitIdle (m : TestMaintainer) : IO Unit := do (← m.maintainer.whenIdle).wait

/-- Sends `command` to the maintainer and waits until it is idle again. -/
public def sendAndWait (m : TestMaintainer) (command : Maintainer.Command) : IO Unit := do
  m.maintainer.send command
  m.waitIdle

/-- The messages that the maintainer logged so far. -/
public def readLogs (m : TestMaintainer) : IO (Array String) := m.logs.atomically get

/-- The progress reports of the maintainer so far. -/
public def readProgress (m : TestMaintainer) : IO (Array String) := m.progress.atomically get

end TestMaintainer

/--
The modules of the delta at `path`, sorted, each as `<module>:<line>` with the line of its first
reference, or as `<module>:none` for a module row without data.
-/
public def readDeltaModules (path : FilePath) : IO (Array String) := do
  let db ← Connection.open path (isReadOnly := true)
  try
    let st ←
      db.prepare "SELECT n.value, (SELECT min(line) FROM ref r WHERE r.module_id = m.id) \
        FROM module m JOIN name n ON n.id = m.name_id ORDER BY n.value"
    collectRows st #[] fun st => do
      let line? ← st.columnInt64? 1
      return s!"{← st.columnText 0}:{(line?.map toString).getD "none"}"
  finally
    db.close

/-- The modules that have a record of their artifact in the delta at `path`, sorted. -/
public def readRecordedModules (path : FilePath) : IO (Array Name) := do
  let db ← Connection.open path (isReadOnly := true)
  try
    let st ←
      db.prepare "SELECT n.value FROM artifact a JOIN name n ON n.id = a.module_name_id \
        ORDER BY n.value"
    collectRows st #[] fun st => return (← st.columnText 0).toName
  finally
    db.close

/-! ## Live layer -/

/--
Writes `ileans` into the live layer at `path` as the final rows of version 1 of the worker
`workerId`, with one writer for each module, as file workers do. Waits until the writes are done,
and throws the first error that a writer logs.
-/
public def writeLiveModules (path : FilePath) (workerId : WorkerId) (ileans : Array Ilean)
    : IO Unit := do
  let errors ← Std.Mutex.new (#[] : Array String)
  for i in ileans do
    let w ← LiveWriter.open path workerId i.module fun e => errors.atomically (modify (·.push e))
    w.writeFinal 1 i
    -- Its open connection would keep the files of the live layer on Windows.
    w.close
  if let some e := (← errors.atomically get)[0]? then
    throw <| .userError e

end Lean.Server.Test
