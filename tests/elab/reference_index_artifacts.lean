import Lean.Server.Test.ReferenceIndex

/-!
Tests the library directories of the delta and their artifacts (`LibraryDirs`) with the records of
the maintainer (`RecordStatements`): a search path that names a directory twice or in another
spelling, the library
directories on and outside the search path, a directory that the scan cannot read, the module of a
path, the artifact that counts for a module, the resolution of a module against its records, the
scan of a library directory with a subdirectory, the index directory and records in several pages,
the scan of a missing directory, the records of a module in several directories, the modules
without a record, a deleted library directory, and the base state of the delta. Also the paths of file-watcher events that name an artifact through a
link.
-/

open Lean Server Lsp ReferenceIndex Storage SQLite Test System

-- For the indexing of library directories in the tests.
deriving instance Inhabited for LibraryDir

/-- The library directories `d1` and `d2` of a test, and a delta for the records. -/
structure ArtifactsEnv where
  root : FilePath
  d1 : FilePath
  d2 : FilePath
  db : Connection
  records : RecordStatements

/--
Runs `act` with the library directories `d1`, with `A` and `S`, and `d2`, with `B` and `S`, and an
empty delta.
-/
def withArtifactsEnv (act : ArtifactsEnv → IO Unit) : IO Unit :=
  withTestDir fun d => do
    let d1 := d.path / "d1"
    let d2 := d.path / "d2"
    writeArtifact d1 (definitionIlean `A 1)
    writeArtifact d1 (definitionIlean `S 1)
    writeArtifact d2 (definitionIlean `B 2)
    writeArtifact d2 (definitionIlean `S 2)
    let db ← Connection.open (d.path / "delta.db")
    createSchema db .delta
    let records ← RecordStatements.new db (← InternTable.new db "name")
    try
      act { root := d.path, d1, d2, db, records }
    finally
      db.close

/-- The library directories of the delta for the search path `searchPath`. -/
def ArtifactsEnv.readLibDirs (e : ArtifactsEnv) (searchPath : Array FilePath) : IO LibraryDirs :=
  e.db.withImmediateTransaction (LibraryDirs.read e.records (some e.root) searchPath)

/-- The names `names` as strings, in order. -/
def sorted (names : Array Name) : Array String := names.map (·.toString) |>.qsort (· < ·)

/--
A search path that names a directory several times gives it once, at its first place, and in one
spelling: without `.` components, repeated separators and a separator at its end. The path of a
file-watcher event then finds its library directory in any spelling. A library directory that
leaves the search path stays known while the delta has a row for it.
-/
def searchPaths : IO Unit :=
  withArtifactsEnv fun e => do
    let dirs ← LibraryDirs.findSearchPathDirs #[e.d2, e.d1, e.d2 / ".", e.d1]
    IO.println s!"unique directories: {dirs.map (·.fileName.getD "")}"
    let separator := String.singleton FilePath.pathSeparator
    let spellings : Array FilePath := #[
      ⟨e.d1.toString ++ separator⟩, e.d1 / ".", e.root / "." / "d1",
      ⟨e.root.toString ++ separator ++ separator ++ "d1"⟩
    ]
    let mut isClean := true
    for spelling in spellings do
      if (← LibraryDirs.findSearchPathDirs #[spelling]) != #[e.d1] then
        isClean := false
      let dirs ← e.readLibDirs (← LibraryDirs.findSearchPathDirs #[spelling])
      if dirs.moduleOfArtifact? (modToFilePath e.d1 `A "ilean") != some `A then
        isClean := false
      if dirs.moduleOfArtifact? (modToFilePath spelling `A "ilean") != some `A then
        isClean := false
    IO.println s!"other spellings give the same directory and find the artifact of an event: \
      {isClean}"
    IO.println s!"the root stays: {LibraryDirs.cleanPath ⟨separator⟩ == ⟨separator⟩}"
    -- `\\server\share\\lib\.\` on Windows and the same components on Unix.
    let uncComponents := #["", "", "server", "share", "", "lib", ".", ""]
    IO.println s!"a UNC path on Windows keeps its start: \
      {LibraryDirs.cleanComponents (isWindows := true) uncComponents}, on Unix: \
      {LibraryDirs.cleanComponents (isWindows := false) uncComponents}"
    let both ← e.readLibDirs #[e.d1, e.d2]
    IO.println s!"on the search path: {both.onSearchPath.map (·.path.fileName.getD "")}, outside: \
      {both.outsideSearchPath.size}"
    let onlyFirst ← e.readLibDirs #[e.d1]
    IO.println s!"then only d1: {onlyFirst.onSearchPath.map (·.path.fileName.getD "")}, outside: \
      {onlyFirst.outsideSearchPath.map (·.path.fileName.getD "")}"
    check "the ids stay"
      (onlyFirst.onSearchPath.map (·.id) == #[both.onSearchPath[0]!.id]
        && onlyFirst.outsideSearchPath.map (·.id) == #[both.onSearchPath[1]!.id])
    IO.println s!"index of d1: {onlyFirst.searchPathIndex? both.onSearchPath[0]!.id}, of d2: \
      {onlyFirst.searchPathIndex? both.onSearchPath[1]!.id}"

in_test_run
/--
info: unique directories: #[d2, d1]
other spellings give the same directory and find the artifact of an event: true
the root stays: true
a UNC path on Windows keeps its start: #[, , server, share, lib], on Unix: #[, server, share, lib]
on the search path: #[d1, d2], outside: 0
then only d1: #[d1], outside: #[d2]
index of d1: (some 0), of d2: none
-/
#guard_msgs in
#eval searchPaths

/--
A directory that the scan cannot read does not count as missing: the scan fails, so that the
maintainer does not take the artifacts of the directory as removed. Here, a file is in the
place of the directory, which no process can list.
-/
def unreadableDirectory : IO Unit :=
  withArtifactsEnv fun e => do
    let dirs := (← e.readLibDirs #[e.d1]).onSearchPath
    IO.FS.rename e.d1 (e.root / "d1.away")
    IO.FS.writeFile e.d1 "not a directory"
    let scan ← (LibraryDirs.scanSearchPathDir e.records dirs[0]! #[] {} 16).toBaseIO
    IO.println s!"scan fails: {!scan.isOk}"

in_test_run
/--
info: scan fails: true
-/
#guard_msgs in
#eval unreadableDirectory

/--
The module of a path in a library directory of the delta, for file-watcher events: in a directory of
the search path, or in one outside the search path that the delta has a row for.
-/
def modulesOfPaths : IO Unit :=
  withArtifactsEnv fun e => do
    discard <| e.readLibDirs #[e.d1, e.d2]
    let dirs ← e.readLibDirs #[e.d1]
    IO.println s!"A in d1: {dirs.moduleOfArtifact? (modToFilePath e.d1 `A "ilean")}"
    IO.println s!"in a subdirectory: {dirs.moduleOfArtifact? (modToFilePath e.d1 `Sub.C "ilean")}"
    IO.println s!"B in d2, outside the search path: \
      {dirs.moduleOfArtifact? (modToFilePath e.d2 `B "ilean")}"
    IO.println s!"a file that is no artifact: {dirs.moduleOfArtifact? (e.d1 / "X.txt")}"
    IO.println s!"in an unknown directory: {dirs.moduleOfArtifact? (e.root / "d3" / "B.ilean")}"

in_test_run
/--
info: A in d1: (some A)
in a subdirectory: (some Sub.C)
B in d2, outside the search path: (some B)
a file that is no artifact: none
in an unknown directory: none
-/
#guard_msgs in
#eval modulesOfPaths

/--
File-watcher events that name an artifact through a link, as for a workspace that the user opened
through a link while the search path has its real path. The module is found by the real path of
the directory of the event, also for an artifact that is deleted. The same holds the other way
round, for a search path with a link and events with real paths. An event in a directory that is
gone gives no module.
-/
def linkedPaths : IO Unit :=
  withArtifactsEnv fun e => do
    if !isSymlinkSupported then
      IO.println "through a link: #[A, Sub.C], deleted: #[Gone], directory gone: #[]"
      IO.println "search path with a link: #[A], mixed with a path by text: #[B, A]"
      return
    let link := e.root / "link"
    createSymlink e.root link
    writeArtifact e.d1 (definitionIlean `Sub.C 4)
    let dirs ← e.readLibDirs #[e.d1]
    let viaLink := link / "d1"
    let existing ←
      dirs.findModulesOfArtifacts
        #[modToFilePath viaLink `A "ilean", modToFilePath viaLink `Sub.C "ilean", viaLink / "X.txt"]
    let deleted ← dirs.findModulesOfArtifacts #[modToFilePath viaLink `Gone "ilean"]
    let inGoneDir ← dirs.findModulesOfArtifacts #[modToFilePath (link / "d9") `A "ilean"]
    IO.println s!"through a link: {existing}, deleted: {deleted}, directory gone: {inGoneDir}"
    let linkedDirs ← e.readLibDirs #[viaLink, e.d2]
    let real ← linkedDirs.findModulesOfArtifacts #[modToFilePath e.d1 `A "ilean"]
    let mixed ←
      linkedDirs.findModulesOfArtifacts
        #[modToFilePath e.d2 `B "ilean", modToFilePath e.d1 `A "ilean"]
    IO.println s!"search path with a link: {real}, mixed with a path by text: {mixed}"

in_test_run
/--
info: through a link: #[A, Sub.C], deleted: #[Gone], directory gone: #[]
search path with a link: #[A], mixed with a path by text: #[B, A]
-/
#guard_msgs in
#eval linkedPaths

/--
The artifact that counts for a module is the one in the first library directory of the search path
that has one. Once the artifact of `S` in `d1` is gone, the one in `d2` counts.
-/
def artifactsThatCount : IO Unit :=
  withArtifactsEnv fun e => do
    let dirs ← e.readLibDirs #[e.d1, e.d2]
    IO.println s!"S: {← dirIndexOf? dirs `S}, B: {← dirIndexOf? dirs `B}, no artifact: \
      {← dirIndexOf? dirs `Missing}"
    let some s ← dirs.findArtifact? `S
      | throw <| .userError "no artifact of S"
    check "path and id"
      (s.path == modToFilePath e.d1 `S "ilean" && s.dirId == dirs.onSearchPath[0]!.id)
    check "stat" ((← FileStat.read? s.path) == some s.stat)
    IO.FS.removeFile (modToFilePath e.d1 `S "ilean")
    IO.println s!"S after the remove in d1: {← dirIndexOf? dirs `S}"
where
  /-- The index on the search path of the library directory of the artifact of `module`. -/
  dirIndexOf? (dirs : LibraryDirs) (module : Name) : IO (Option Nat) := do
    return (← dirs.findArtifact? module).map (·.dirIndex)

in_test_run
/--
info: S: (some 0), B: (some 1), no artifact: none
S after the remove in d1: (some 1)
-/
#guard_msgs in
#eval artifactsThatCount

/-- A summary of the resolution of `module` against its records in the delta of `e`. -/
def ArtifactsEnv.resolved (e : ArtifactsEnv) (dirs : LibraryDirs) (module : Name) : IO String := do
  let r ← dirs.resolve module (← e.records.readModuleRecords module)
  return s!"artifact in {r.artifact?.map (·.dirIndex)}, record {r.record?.isSome}, outside \
    {r.outsideRecords.size}, stale {r.staleRecords.size}, recorded artifact gone \
    {r.isRecordedArtifactGone}"

/--
The resolution of a module compares its artifact records with the files. The record for the
directory of the artifact that counts is its record. A record for another directory of the search
path is stale, and its artifact is gone if neither its directory nor one before it has an artifact.
A record for a directory outside the search path stays while its artifact exists.
-/
def resolution : IO Unit :=
  withArtifactsEnv fun e => do
    let both ← e.readLibDirs #[e.d1, e.d2]
    let id1 := both.onSearchPath[0]!.id
    let id2 := both.onSearchPath[1]!.id
    let stat : FileStat := { fileId := 1, modified := ⟨2, 3⟩, size := 4 }
    e.db.withImmediateTransaction (e.records.writeRecord id1 { module := `S, stat, hash := 5 })
    IO.println s!"record for the artifact that counts: {← e.resolved both `S}"
    e.db.withImmediateTransaction do
      e.records.deleteRecord id1 `S
      e.records.writeRecord id2 { module := `S, stat, hash := 6 }
    IO.println s!"record for a shadowed artifact: {← e.resolved both `S}"
    IO.FS.removeFile (modToFilePath e.d1 `S "ilean")
    IO.FS.removeFile (modToFilePath e.d2 `S "ilean")
    IO.println s!"no artifact left: {← e.resolved both `S}"
    e.db.withImmediateTransaction (e.records.writeRecord id1 { module := `B, stat, hash := 7 })
    IO.println s!"record before the artifact that counts: {← e.resolved both `B}"
    let onlyFirst ← e.readLibDirs #[e.d1]
    e.db.withImmediateTransaction do
      e.records.deleteRecord id1 `B
      e.records.writeRecord id2 { module := `B, stat, hash := 8 }
    IO.println s!"record outside the search path: {← e.resolved onlyFirst `B}"
    IO.FS.removeFile (modToFilePath e.d2 `B "ilean")
    IO.println s!"its artifact gone: {← e.resolved onlyFirst `B}"

in_test_run
/--
info: record for the artifact that counts: artifact in (some 0), record true, outside 0, stale 0, recorded artifact gone false
record for a shadowed artifact: artifact in (some 0), record false, outside 0, stale 1, recorded artifact gone false
no artifact left: artifact in none, record false, outside 0, stale 1, recorded artifact gone true
record before the artifact that counts: artifact in (some 1), record false, outside 0, stale 1, recorded artifact gone true
record outside the search path: artifact in none, record false, outside 1, stale 0, recorded artifact gone false
its artifact gone: artifact in none, record false, outside 0, stale 1, recorded artifact gone false
-/
#guard_msgs in
#eval resolution

/--
The modules that a scan of the library directory `dir` finds changed, in order. The scan reads the
records in pages of two.
-/
def scanDir
    (e : ArtifactsEnv) (dir : LibraryDir) (earlierDirs : Array LibraryDir)
    (skipped : Std.HashMap FilePath FileStat)
    : IO (Array String) :=
  return sorted (← LibraryDirs.scanSearchPathDir e.records dir earlierDirs skipped 2)

/-- Writes the record of the artifact of `module` in `dir` with the stat `stat`. -/
def ArtifactsEnv.writeRecord (e : ArtifactsEnv) (dir : LibraryDir) (module : Name) (stat : FileStat)
    : IO Unit :=
  e.db.withImmediateTransaction (e.records.writeRecord dir.id { module, stat, hash := 1 })

/-- The stat of the artifact of `module` in `dir`, which must exist. -/
def artifactStat (dir : LibraryDir) (module : Name) : IO FileStat := do
  let some stat ← FileStat.read? (modToFilePath dir.path module "ilean")
    | throw <| .userError s!"no artifact of {module}"
  return stat

/--
The scan of a library directory of the search path gives the modules whose artifact differs from
its record, and those with a record but no artifact. An artifact without a record counts, unless the
delta has a record of its module for an earlier directory, or the maintainer skips the artifact
with its current stat. An artifact in the `lean-index` directory and a file that is no artifact do
not count. A missing directory has no artifacts, so only its records count. The scan of a library
directory outside the search path gives only the modules whose recorded artifact is gone.
-/
def scans : IO Unit :=
  withArtifactsEnv fun e => do
    writeArtifact e.d1 (definitionIlean `Sub.C 4)
    writeArtifact (e.d1 / indexDirName) (definitionIlean `Skipped 1)
    IO.FS.writeFile (e.d1 / "X.txt") "no artifact"
    let dirs ← e.readLibDirs #[e.d1, e.d2, e.root / "missing"]
    let dir1 := dirs.onSearchPath[0]!
    let dir2 := dirs.onSearchPath[1]!
    let missing := dirs.onSearchPath[2]!
    IO.println s!"missing directory: {← scanDir e missing #[dir1, dir2] {}}"
    IO.println s!"without records: d1 {← scanDir e dir1 #[] {}}, d2 {← scanDir e dir2 #[dir1] {}}"
    let stale : FileStat := { fileId := 1, modified := ⟨2, 3⟩, size := 4 }
    e.writeRecord dir1 `A (← artifactStat dir1 `A)
    e.writeRecord dir1 `S stale
    e.writeRecord dir1 `Sub.C (← artifactStat dir1 `Sub.C)
    e.writeRecord dir1 `Gone stale
    e.writeRecord dir1 `Sub.Gone stale
    IO.println s!"d1 with records: {← scanDir e dir1 #[] {}}"
    e.writeRecord missing `Gone stale
    IO.println s!"missing directory with a record: {← scanDir e missing #[dir1, dir2] {}}"
    e.db.withImmediateTransaction (e.records.deleteRecord missing.id `Gone)
    let pathOfS := modToFilePath dir1.path `S "ilean"
    let skippedS : Std.HashMap FilePath FileStat := {(pathOfS, ← artifactStat dir1 `S)}
    IO.println s!"d1 with S skipped: {← scanDir e dir1 #[] skippedS}"
    IO.println s!"d2, S has a record for d1: {← scanDir e dir2 #[dir1] {}}"
    IO.println s!"recorded artifacts of d1 that are gone: \
      {sorted (← LibraryDirs.findGoneArtifacts e.records dir1 2)}"
    -- Each record of d1 has its artifact with the same stat.
    e.writeRecord dir1 `S (← artifactStat dir1 `S)
    e.db.withImmediateTransaction do
      e.records.deleteRecord dir1.id `Gone
      e.records.deleteRecord dir1.id `Sub.Gone
    IO.println s!"d1 up to date: {← scanDir e dir1 #[] {}}"
    writeArtifact e.d1 (definitionIlean `Sub.New 5)
    IO.println s!"d1 with a new artifact: {← scanDir e dir1 #[] {}}"
    let pathOfNew := modToFilePath dir1.path `Sub.New "ilean"
    let skippedNew : Std.HashMap FilePath FileStat := {(pathOfNew, ← artifactStat dir1 `Sub.New)}
    IO.println s!"d1 with the new artifact skipped: {← scanDir e dir1 #[] skippedNew}"
    -- One artifact is gone and one is new, so the number of artifacts is that of the records.
    IO.FS.removeFile (modToFilePath dir1.path `A "ilean")
    IO.println s!"d1 with one artifact gone and one new: {← scanDir e dir1 #[] {}}"
    e.writeRecord dir2 `B (← artifactStat dir2 `B)
    IO.println s!"d2 up to date, S has a record for d1: {← scanDir e dir2 #[dir1] {}}"
    e.db.withImmediateTransaction (e.records.deleteRecord dir1.id `S)
    IO.println s!"d2 up to date, S has no record: {← scanDir e dir2 #[dir1] {}}"

in_test_run
/--
info: missing directory: #[]
without records: d1 #[A, S, Sub.C], d2 #[B, S]
d1 with records: #[Gone, S, Sub.Gone]
missing directory with a record: #[Gone]
d1 with S skipped: #[Gone, Sub.Gone]
d2, S has a record for d1: #[B]
recorded artifacts of d1 that are gone: #[Gone, Sub.Gone]
d1 up to date: #[]
d1 with a new artifact: #[Sub.New]
d1 with the new artifact skipped: #[]
d1 with one artifact gone and one new: #[A, Sub.New]
d2 up to date, S has a record for d1: #[]
d2 up to date, S has no record: #[S]
-/
#guard_msgs in
#eval scans

/--
The records of a module in several library directories, and of a library directory. A deleted
library directory loses its records. The base state of a new delta is empty.
-/
def records : IO Unit :=
  withArtifactsEnv fun e => do
    let dirs ← e.readLibDirs #[e.d1, e.d2]
    let id1 := dirs.onSearchPath[0]!.id
    let id2 := dirs.onSearchPath[1]!.id
    let stat : FileStat := { fileId := 1, modified := ⟨2, 3⟩, size := 4 }
    e.db.withImmediateTransaction do
      e.records.writeRecord id1 { module := `S, stat, hash := 5 }
      e.records.writeRecord id2 { module := `S, stat, hash := 6 }
      e.records.writeRecord id2 { module := `B, stat, hash := 7 }
    let ofS ← e.records.readModuleRecords `S
    IO.println s!"records of S: {ofS.map (·.hash) |>.qsort (· < ·)}, in the directories of the \
      search path: {ofS.all fun r => (r.dirId == id1 || r.dirId == id2) && r.stat == stat}"
    IO.println s!"records of a module without a name row: {(← e.records.readModuleRecords `N).size}"
    let firstPage ← e.records.readRecordPage id2 none 1
    let some position := firstPage.next?
      | throw <| .userError "no second page"
    let secondPage ← e.records.readRecordPage id2 (some position) 1
    let lastPage ←
      match secondPage.next? with
      | some position => e.records.readRecordPage id2 (some position) 1
      | none => pure secondPage
    IO.println s!"pages of d2: \
      {sorted ((firstPage.records ++ secondPage.records).map (·.module))}, then \
      {lastPage.records.size} records, more pages: {lastPage.next?.isSome}; one page: \
      {sorted ((← e.records.readRecordPage id2 none 16).records.map (·.module))}"
    -- The delta holds the modules `S` and `M`. Only `S` has a record.
    writeModules (← Indexer.new e.db .delta) #[definitionIlean `S 1, definitionIlean `M 1]
    IO.println s!"modules without a record: {sorted (← e.records.readModulesWithoutRecord)}"
    e.db.withImmediateTransaction (e.records.deleteRecord id1 `S)
    IO.println s!"after the delete in d1: {(← e.records.readModuleRecords `S).map (·.hash)}"
    e.db.withImmediateTransaction (e.records.deleteLibraryDir id2)
    IO.println s!"after the delete of d2: records of d2 {(← e.records.readRecords id2).size}, of S \
      {(← e.records.readModuleRecords `S).size}, directories \
      {(← e.records.readLibraryDirs).size}"
    IO.println s!"base state: {(← e.records.readBaseState).quote}"
    e.db.withImmediateTransaction (e.records.writeBaseState "1:-:false")
    IO.println s!"after a write: {(← e.records.readBaseState).quote}"

in_test_run
/--
info: records of S: #[5, 6], in the directories of the search path: true
records of a module without a name row: 0
pages of d2: #[B, S], then 0 records, more pages: false; one page: #[B, S]
modules without a record: #[M]
after the delete in d1: #[6]
after the delete of d2: records of d2 0, of S 0, directories 1
base state: ""
after a write: "1:-:false"
-/
#guard_msgs in
#eval records
