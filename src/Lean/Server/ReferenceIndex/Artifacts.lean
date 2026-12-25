/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Layout
public import Lean.Server.Storage.Basic
public import Lean.Server.ReferenceIndex.Statements
public import Lean.Data.Name
public import Std.Data.TreeMap.Basic
public import Std.Data.TreeSet.Basic
public import Std.Data.HashMap.Basic
import Init.System.Platform
import Std.Data.HashSet.Basic
import Lean.Util.Path
import Init.Data.ToString.Macro
import Init.Data.ToString.Name
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.String.Length
import Init.Data.String.Legacy
import Init.Data.Range
import Init.While

/-!
# Library directories and their artifacts

The module artifacts (`.ilean` files) of the library directories that the delta of the reference
index knows (`LibraryDirs`): the library directories of the search path, and those outside the
search path that still have artifact records in the delta. All rules that depend on the search path
are in this file:

- As in module resolution, only the first library directory of the search path that has an artifact
  for a module counts (`LibraryDirs.findArtifact?`).
- The delta has one artifact record for a module, for the artifact that counts.
  `LibraryDirs.resolve` compares the records of a module with the files.
- A library directory outside the search path keeps its records while its artifacts exist: the
  search path of another watchdog of the delta can have this directory.
- A file-watcher event can name an artifact through a link that the search path does not have, for
  example if the user opened the workspace through a link: Lake names the real path of the
  workspace. `LibraryDirs.findModulesOfArtifacts` then compares real paths.
- A full scan compares the records of each library directory with its artifacts
  (`LibraryDirs.scanSearchPathDir`, `LibraryDirs.findGoneArtifacts`). It reads the records in
  pages and holds no list of the artifacts, so its memory does not grow with the number of modules.

The maintainer finds a change of an artifact by its stat: its file id, modification time and size.
Lake deletes an artifact before it builds its module again, and `lean -i` writes the new one as a
new file, so a new version has a new file id or a new modification time. A rewrite in place with
the same size within one tick of the clock of the file system could go unnoticed.
-/

namespace Lean.Server.ReferenceIndex
open Lean.Server.Storage System

/-- A library directory that the delta of the reference index has a row for. -/
public structure LibraryDir where
  /-- The id of a library directory in the table `library_dir` of the delta. -/
  id : LibraryDirId
  /-- The path of the library directory with the id `LibraryDir.id` in the delta. -/
  path : FilePath

/--
The library directories that the delta of the reference index knows: those of the search path of
the maintainer of the delta, and those outside the search path that have artifact records in the
delta.
-/
public structure LibraryDirs where
  /--
  The library directories of the search path of the maintainer of the delta, each once, in
  search-path order.
  -/
  onSearchPath : Array LibraryDir
  /--
  The library directories that have artifact records in the delta but are not on the search path
  of the maintainer of the delta. The records of such a directory stay while its artifacts exist,
  for the watchdogs that have this directory on their search path.
  -/
  outsideSearchPath : Array LibraryDir

/--
The artifact that counts for a module: the one in the first library directory of the search path
that has an artifact for the module (`LibraryDirs.findArtifact?`).
-/
public structure ResolvedArtifact where
  /--
  The index on the search path of the library directory of the artifact that counts for a module:
  the first library directory of the search path that has an artifact for the module
  (`LibraryDirs.findArtifact?`).
  -/
  dirIndex : Nat
  /--
  The id in the delta of the library directory of the artifact that counts for a module
  (`LibraryDirs.findArtifact?`).
  -/
  dirId : LibraryDirId
  /-- The path of the artifact that counts for a module (`LibraryDirs.findArtifact?`). -/
  path : FilePath
  /--
  The stat of the artifact that counts for a module, at the time when `LibraryDirs.findArtifact?`
  looked for it.
  -/
  stat : FileStat

/--
How the search path and the artifact records of the delta place a module (`LibraryDirs.resolve`).
-/
public structure ModuleResolution where
  /--
  The artifact that counts for a module (`LibraryDirs.findArtifact?`). `none` if no library
  directory of the search path has an artifact for the module.
  -/
  artifact? : Option ResolvedArtifact
  /--
  The artifact record of the delta for the artifact that counts for a module
  (`ModuleResolution.artifact?`): the record of the module for the library directory of this
  artifact. `none` if the delta has no such record. The stat of the record can differ from the stat
  of the artifact.
  -/
  record? : Option ModuleRecord
  /--
  The artifact records of a module in the delta for library directories outside the search path
  whose artifact of the module still exists. Without an artifact that counts for the module
  (`ModuleResolution.artifact?`), these records and the data of the module stay in the delta, for
  the watchdogs that have these directories on their search path.
  -/
  outsideRecords : Array ModuleRecord
  /--
  The artifact records of a module in the delta that no artifact supports any more: the records
  for the library directories of the search path other than the directory of the artifact that
  counts (`ModuleResolution.artifact?`), and the records for library directories outside the search
  path whose artifact of the module is gone.
  -/
  staleRecords : Array ModuleRecord
  /--
  Whether the artifact that the reference index was up to date with for a module is gone: the
  delta has an artifact record of the module for a library directory of the search path, and
  neither this directory nor a directory before it on the search path has an artifact of the
  module now. Lake deletes each artifact before it builds its module again, so such an artifact
  usually comes back.
  -/
  isRecordedArtifactGone : Bool

namespace LibraryDirs

/--
The components of a path that `LibraryDirs.cleanPath` keeps, from all components `components` of
the path: not the `.` components, and not the empty ones, which come from repeated separators and
from a separator at the end. The first component stays: it is empty for an absolute path on Unix,
and a drive on Windows. With `isWindows`, the second component also stays if both are empty: such a
path is a UNC path (`\\server\share`), and with one separator at its start it would name another
place.
-/
public def cleanComponents (isWindows : Bool) (components : Array String) : Array String :=
  Id.run do
    let isUncPath := isWindows && components[0]? == some "" && components[1]? == some ""
    let mut kept := #[]
    for component in components, componentIndex in 0...components.size do
      let isUncPrefix := isUncPath && componentIndex == 1
      if componentIndex == 0 || isUncPrefix || (component != "" && component != ".") then
        kept := kept.push component
    return kept

/--
The path `path` in one spelling: without `.` components, without repeated separators and without a
separator at its end. Two spellings of a path then compare as equal text. Does not resolve links
or `..` components.
-/
public def cleanPath (path : FilePath) : FilePath :=
  let kept := cleanComponents System.Platform.isWindows path.normalize.components.toArray
  let cleaned := (String.singleton FilePath.pathSeparator).intercalate kept.toList
  -- A path of separators only is the root.
  if cleaned.isEmpty then path.normalize else ⟨cleaned⟩

/--
The library directories of `searchPath`, each once, in search-path order and as absolute paths in
one spelling (`LibraryDirs.cleanPath`). A search path can name a directory several times: Lake and
the sysroot both add the library directory of the toolchain, for example. As in module resolution,
the first occurrence counts.
-/
public def findSearchPathDirs (searchPath : Array FilePath) : IO (Array FilePath) := do
  let mut seen : Std.HashSet String := {}
  let mut dirs := #[]
  let cwd ← IO.currentDir
  for dir in searchPath do
    -- As given, apart from its spelling, because file-watcher events name files by the same paths.
    -- The real path only finds the same directory under other names.
    let dir := cleanPath (if dir.isAbsolute then dir else cwd / dir)
    let real ←
      try
        pure (← IO.FS.realPath dir).toString
      catch _ =>
        pure dir.toString
    if seen.contains real then
      continue
    seen := seen.insert real
    dirs := dirs.push dir
  return dirs

/--
Reads the library directories that the delta of `records` knows, for a maintainer with the library
directories `searchPathDirs` on its search path (`LibraryDirs.findSearchPathDirs`). Adds a row to
the delta for each directory of `searchPathDirs` that has none, so it must run in a write
transaction of the delta. `root?` is the workspace root, to which the keys of the library
directories in the delta are relative (`libDirKey`).
-/
public def read
    (records : RecordStatements) (root? : Option FilePath) (searchPathDirs : Array FilePath)
    : IO LibraryDirs := do
  let mut onSearchPath := #[]
  for path in searchPathDirs do
    let id ← records.readOrAddLibraryDir (← libDirKey root? path)
    onSearchPath := onSearchPath.push { id, path }
  let searchPathIds : Std.TreeSet LibraryDirId := .ofArray (onSearchPath.map (·.id))
  let mut outsideSearchPath := #[]
  for row in ← records.readLibraryDirs do
    if ! searchPathIds.contains row.id then
      outsideSearchPath :=
        outsideSearchPath.push { id := row.id, path := libDirOfKey root? row.key }
  return { onSearchPath, outsideSearchPath }

/-- The module of the artifact at `path`, if `path` is in the library directory `dir`. -/
def moduleIn? (dir path : FilePath) : Option Name := do
  guard (path.extension == some "ilean")
  let rel ← path.toString.dropPrefix? (dir.toString ++ String.singleton FilePath.pathSeparator)
  let mut module : Name := .anonymous
  for comp in (FilePath.mk rel.toString |>.withExtension "").components do
    module := module.str comp
  return module

/--
The module of the artifact at `path`, if `path` is in one of the library directories `dirs`: in a
library directory of the search path, or in one outside the search path that has artifact records
in the delta. File-watcher events name artifacts by such paths, in any spelling
(`LibraryDirs.cleanPath`).
-/
public def moduleOfArtifact? (dirs : LibraryDirs) (path : FilePath) : Option Name := Id.run do
  let path := cleanPath path
  for dir in dirs.onSearchPath ++ dirs.outsideSearchPath do
    if let some module := moduleIn? dir.path path then
      return some module
  return none

/--
The real path of `path` in one spelling (`LibraryDirs.cleanPath`): the path with all links
resolved. `none` if `path` does not exist or cannot be resolved.
-/
def readRealPath? (path : FilePath) : IO (Option FilePath) := do
  try
    pure (some (cleanPath (← IO.FS.realPath path)))
  catch _ =>
    pure none

/--
The modules of the artifacts at `paths`, the paths of file-watcher events. A path gives a module if
it is in one of the library directories `dirs`, on or outside the search path
(`LibraryDirs.moduleOfArtifact?`). The other paths give no module.

A path can name an artifact through a link that the paths of `dirs` do not have, or the other way
round. For example, the user opened the workspace through a link, and Lake names the real path of
the workspace. So for a path that is in no library directory by its text, this function resolves
the links in the directory of the path and in the paths of `dirs`, and compares again. It resolves
the directory and not the file, because the artifact of a "deleted" event is gone. A path whose
directory is gone too gives no module. The function reads the file system only for such paths, and
it never throws.
-/
public def findModulesOfArtifacts (dirs : LibraryDirs) (paths : Array FilePath)
    : IO (Array Name) := do
  let libDirs := (dirs.onSearchPath ++ dirs.outsideSearchPath).map (·.path)
  let mut modules := #[]
  -- The real paths of `libDirs`, read for the first path that needs them. A library directory
  -- that does not exist keeps its path.
  let mut realLibDirs? : Option (Array FilePath) := none
  -- The real paths of the directories of `paths`, so that each directory is resolved once.
  let mut realParents : Std.HashMap FilePath (Option FilePath) := {}
  for path in paths do
    let path := cleanPath path
    if let some module := dirs.moduleOfArtifact? path then
      modules := modules.push module
      continue
    let some parent := path.parent
      | continue
    let some fileName := path.fileName
      | continue
    let realParent? ←
      match realParents[parent]? with
      | some realParent? => pure realParent?
      | none => readRealPath? parent
    realParents := realParents.insert parent realParent?
    let some realParent := realParent?
      | continue
    let realLibDirs ←
      match realLibDirs? with
      | some realLibDirs => pure realLibDirs
      | none => libDirs.mapM fun libDir => do return (← readRealPath? libDir).getD libDir
    realLibDirs? := some realLibDirs
    if let some module := realLibDirs.findSome? (moduleIn? · (realParent / fileName)) then
      modules := modules.push module
  return modules

/-- The index on the search path of the library directory with the id `id` in the delta. -/
public def searchPathIndex? (dirs : LibraryDirs) (id : LibraryDirId) : Option Nat :=
  dirs.onSearchPath.findIdx? (·.id == id)

/--
The artifact of `module` that counts: the one in the first library directory of the search path of
`dirs` that has an artifact of `module`. Throws an error other than a missing file.
-/
public def findArtifact? (dirs : LibraryDirs) (module : Name) : IO (Option ResolvedArtifact) := do
  for dir in dirs.onSearchPath, dirIndex in 0...dirs.onSearchPath.size do
    let path := modToFilePath dir.path module "ilean"
    let some stat ← FileStat.read? path
      | continue
    return some { dirIndex, dirId := dir.id, path, stat }
  return none

/--
Compares `records`, the artifact records of `module` in the delta, with the artifacts of `module`
in the library directories `dirs`: finds the artifact that counts for `module`, its record, and the
records that no artifact supports any more.
-/
public def resolve (dirs : LibraryDirs) (module : Name) (records : Array ModuleRecord)
    : IO ModuleResolution := do
  let artifact? ← dirs.findArtifact? module
  let mut record? := none
  let mut outsideRecords := #[]
  let mut staleRecords := #[]
  let mut isRecordedArtifactGone := false
  for record in records do
    match dirs.searchPathIndex? record.dirId, artifact? with
    | some dirIndex, some artifact =>
      if dirIndex == artifact.dirIndex then
        record? := some record
      else
        staleRecords := staleRecords.push record
        -- An artifact in a directory before that of `record` shadows the recorded artifact, which
        -- can still exist.
        if dirIndex < artifact.dirIndex then
          isRecordedArtifactGone := true
    | some _, none =>
      staleRecords := staleRecords.push record
      isRecordedArtifactGone := true
    | none, _ =>
      if ← checkHasArtifactOutsideSearchPath dirs record.dirId module then
        outsideRecords := outsideRecords.push record
      else
        staleRecords := staleRecords.push record
  return { artifact?, record?, outsideRecords, staleRecords, isRecordedArtifactGone }
where
  /--
  Whether the library directory with the id `dirId`, a directory of `dirs` outside the search path,
  has an artifact of `module`.
  -/
  checkHasArtifactOutsideSearchPath (dirs : LibraryDirs) (dirId : LibraryDirId) (module : Name)
      : IO Bool := do
    let some dir := dirs.outsideSearchPath.find? (·.id == dirId)
      | return false
    (modToFilePath dir.path module "ilean").pathExists

/--
The modules whose artifact record of the delta for the library directory `dir` does not agree with
the artifact: the artifact is gone, or it has another stat than the record. An artifact with
another stat does not count if the maintainer skips it with its current stat (`skippedArtifacts`,
by path). Reads the records in pages of `pageSize`.
-/
def findChangedArtifacts
    (records : RecordStatements) (dir : LibraryDir)
    (skippedArtifacts : Std.HashMap FilePath FileStat) (pageSize : Nat)
    : IO (Array Name) := do
  let mut changed := #[]
  let mut position? := none
  repeat
    let page ← records.readRecordPage dir.id position? pageSize
    for record in page.records do
      let path := modToFilePath dir.path record.module "ilean"
      match ← FileStat.read? path with
      | none => changed := changed.push record.module
      | some stat =>
        if stat != record.stat && skippedArtifacts[path]? != some stat then
          changed := changed.push record.module
    let some position := page.next?
      | break
    position? := some position
  return changed

/--
Finds the added artifacts in `dir`, a library directory of the search path, and returns their
modules. An artifact is added if the delta has no record for it in `dir`. The function leaves out
two kinds of these artifacts:

- An artifact whose module has a record of the delta for a library directory of `earlierDirs`, the
  directories before `dir` on the search path. The artifact of that directory shadows this one. If
  it is gone, the scan of that directory reports the module.
- An artifact that the maintainer skips with its current stat (`skippedArtifacts`, by path).

The function reads all directories in `dir`, except for the `lean-index` directory, and asks the
delta once for each artifact. A file or directory that disappears meanwhile counts as missing.
Throws other errors.
-/
partial def findAddedArtifacts
    (records : RecordStatements) (dir : LibraryDir) (earlierDirs : Array LibraryDir)
    (skippedArtifacts : Std.HashMap FilePath FileStat)
    : IO (Array Name) :=
  let coveringDirIds := Std.HashSet.ofArray ((earlierDirs.push dir).map (·.id))
  go records coveringDirIds skippedArtifacts dir.path .anonymous #[]
where
  /--
  Adds the modules that `findAddedArtifacts` finds in the directory `below` of a library
  directory, and in the directories in `below`, to `found`. `belowName` is the module name for the
  path of `below` in the library directory: the anonymous name for the library directory itself,
  and `A.B` for its directory `A/B`. `coveringDirIds` are the ids of the library directory and of
  the library directories before it on the search path.
  -/
  go
      (records : RecordStatements) (coveringDirIds : Std.HashSet LibraryDirId)
      (skippedArtifacts : Std.HashMap FilePath FileStat) (below : FilePath) (belowName : Name)
      (found : Array Name)
      : IO (Array Name) := do
    let some entries ← ifExists? below.readDir
      | return found
    let mut found := found
    for entry in entries do
      if entry.fileName == indexDirName then
        continue
      let some metadata ← ifExists? entry.path.metadata
        | continue
      if metadata.type matches .dir then
        found ←
          go records coveringDirIds skippedArtifacts entry.path (belowName.str entry.fileName) found
        continue
      if entry.path.extension != some "ilean" then
        continue
      -- The module names of one directory share `belowName`, so a name needs memory for its last
      -- component only.
      let module := belowName.str ((FilePath.mk entry.fileName).withExtension "").toString
      if skippedArtifacts[entry.path]? == some (.ofMetadata metadata) then
        continue
      let moduleRecords ← records.readModuleRecords module
      if moduleRecords.any (coveringDirIds.contains ·.dirId) then
        continue
      found := found.push module
    return found

/--
The modules that a full scan finds changed in `dir`, a library directory of the search path. These
are the modules of:

- each artifact record of the delta for `dir` whose artifact is gone;
- each such record whose artifact has another stat, unless the maintainer skips this artifact with
  its current stat (`skippedArtifacts`, by path);
- each artifact of `dir` without such a record, unless the delta has a record of its module for a
  library directory before `dir` on the search path (`earlierDirs`), or the maintainer skips this
  artifact with its current stat.

The scan reads the records in pages of `pageSize` and holds no list of the artifacts of `dir`. It
reads each directory in `dir` and asks the delta once for each artifact. Throws if it cannot read
`dir`.
-/
public def scanSearchPathDir
    (records : RecordStatements) (dir : LibraryDir) (earlierDirs : Array LibraryDir)
    (skippedArtifacts : Std.HashMap FilePath FileStat) (pageSize : Nat)
    : IO (Array Name) := do
  let changed ← findChangedArtifacts records dir skippedArtifacts pageSize
  return changed ++ (← findAddedArtifacts records dir earlierDirs skippedArtifacts)

/--
The modules of the artifact records of the delta for the library directory `dir` whose artifact in
`dir` is gone. It is for a library directory outside the search path: the maintainer does not index
the other artifacts of such a directory. Reads the records in pages of `pageSize`.
-/
public def findGoneArtifacts (records : RecordStatements) (dir : LibraryDir) (pageSize : Nat)
    : IO (Array Name) := do
  let mut gone := #[]
  let mut position? := none
  repeat
    let page ← records.readRecordPage dir.id position? pageSize
    for record in page.records do
      if !(← (modToFilePath dir.path record.module "ilean").pathExists) then
        gone := gone.push record.module
    let some position := page.next?
      | break
    position? := some position
  return gone

end LibraryDirs

end Lean.Server.ReferenceIndex
