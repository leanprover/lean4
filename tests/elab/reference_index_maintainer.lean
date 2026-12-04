import Lean.Server.Test.ReferenceIndex

/-!
Tests the maintenance of the delta of the reference index: the cleanup of the index directory at the
start, the first build over two library directories, one with a base file, file-watcher events for
changed, equal and missing artifacts, a replaced base file, shadowed modules, a failed batch, a
second session that waits for the indexer lock, duplicate directories, a damaged delta, a delta that
cannot be opened, other toolchains, stopped maintainers, unreadable directories, removed artifacts
with and without a quiet time, a workspace opened through a link, directories that leave the search path, events in earlier
directories and in a linked directory, periodic scans, artifacts that the maintainer skips, and
sessions outside a workspace.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/-- The messages of `logs` without the error that they report, which depends on the system. -/
def withoutErrors (logs : Array String) : Array String :=
  logs.map fun msg =>
    let msg := (msg.dropPrefix? "reference index: ").map (·.toString) |>.getD msg
    (msg.splitOn ": ")[0]!

/--
The messages of `logs` with `<d>` for the path of the directory of the test `d`, and with `/`
between the parts of a path on each system.
-/
def withShortPaths (d : TestDir) (logs : Array String) : Array String :=
  logs.map fun log => (log.replace d.path.toString "<d>").replace "\\" "/"

/-- The definition lines of `modules` in the index of `r`, as `<module>:<line>`. -/
def readLines (r : Reader) (modules : List Name) : IO String := do
  let parts ←
    modules.mapM fun m => do return s!"{m}:{((← readDefinitionLine? r m).map toString).getD "none"}"
  return ", ".intercalate parts

/--
Starts a maintainer for the library directories `searchPath` in the new Lake workspace `name`.
-/
def startInWorkspace
    (d : TestDir) (name : String) (searchPath : Array FilePath)
    (adjust : Maintainer.Config → Maintainer.Config := id)
    : IO TestMaintainer := do
  d.startMaintainer (← d.startIndexFiles (← d.createWorkspace name)) searchPath adjust

/-- The library directories of the main scenarios, with a maintainer after its first build. -/
structure TwoDirs where
  d : TestDir
  l1 : FilePath
  l2 : FilePath
  m : TestMaintainer
  r : Reader

/--
Runs `act` after the first build of a maintainer of two library directories. `L1` has `A` and `S`.
`L2` has `B`, which equals its base file, `C`, which differs from it, and `S`, which `L1` shadows. The
base file of `L2` also has `D`.
-/
def withTwoDirs (act : TwoDirs → IO Unit) (adjust : Maintainer.Config → Maintainer.Config := id)
    : IO Unit :=
  withTestDir fun d => do
    let l1 := d.path / "ws" / ".lake" / "build" / "lib" / "lean"
    let l2 := d.path / "pkg" / "lib"
    writeArtifact l1 (definitionIlean `A 1)
    writeArtifact l1 (definitionIlean `S 1)
    writeArtifact l2 (definitionIlean `B 2)
    writeArtifact l2 (definitionIlean `C 3)
    writeArtifact l2 (definitionIlean `S 2)
    writeBaseFile (baseFileOf l2)
      #[definitionIlean `B 2, definitionIlean `C 30, definitionIlean `D 40]
    let m ← startInWorkspace d "ws" #[l1, l2] adjust
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    m.waitIdle
    act { d, l1, l2, m, r }

/-! ## The index directory -/

/--
At its start, a watchdog creates its live layer, and it removes the private directories of crashed
sessions and the files of the toolchains that no session uses: their deltas, with their WAL files,
and their locks.
-/
def cleanupAtStart : IO Unit :=
  withTestDir fun d => do
    let ws ← d.createWorkspace "ws"
    let indexDir := ws / ".lake" / indexDirName
    IO.FS.createDirAll (indexDir / "private-0123456789abcdef")
    IO.FS.writeFile (Storage.ownerLockOf (indexDir / "private-0123456789abcdef")) ""
    IO.FS.writeFile (indexDir / "core-unused.db") ""
    IO.FS.writeFile (indexDir / "core-used.db") ""
    IO.FS.writeFile (indexDir / "indexer-used.lock") ""
    -- The remains of a key without a delta and without a users lock, as after an interrupted
    -- cleanup.
    IO.FS.writeFile (indexDir / "core-stray.db-wal") ""
    IO.FS.writeFile (indexDir / "core-stray.db-shm") ""
    IO.FS.writeFile (indexDir / "indexer-stray.lock") ""
    -- The users lock of the key `used`, as a running session holds it. The handle must stay alive:
    -- dropping it closes the file and releases the lock.
    let used ← IO.FS.Handle.mk (indexDir / "users-used.lock") .append
    used.lock (exclusive := false)
    let files ← d.startIndexFiles ws
    check "live layer" (← files.liveFile.pathExists)
    let names := (← readDirNames indexDir).map (·.replace files.key "<key>")
    IO.println s!"after the start: {names.qsort (· < ·)}"
    used.unlock

in_test_run
/--
info: after the start: #[core-used.db, indexer-used.lock, private-*, private-*.lock, state.lock, users-<key>.lock, users-used.lock]
-/
#guard_msgs in
#eval cleanupAtStart

/--
Sessions with other toolchains use other deltas. A delta of another toolchain goes away when a
session starts and no session uses it.
-/
def otherToolchains : IO Unit :=
  withTestDir fun d => do
    let ws ← d.createWorkspace "ws"
    let files ← d.startIndexFiles ws
    let other1 ← d.startIndexFiles ws (toolchain := "toolchain1")
    let other2 ← d.startIndexFiles ws (toolchain := "toolchain2")
    IO.FS.writeFile other1.deltaFile ""
    check "other toolchains have other deltas"
      (other1.deltaFile != files.deltaFile && other1.deltaFile != other2.deltaFile)
    other1.stop
    IO.println s!"while unused: {← other1.deltaFile.pathExists}"
    discard <| d.startIndexFiles ws (toolchain := "toolchain3")
    IO.println s!"after the next start: {← other1.deltaFile.pathExists}"

in_test_run
/--
info: while unused: true
after the next start: false
-/
#guard_msgs in
#eval otherToolchains

/-- A watchdog outside a Lake workspace uses a temporary delta in a session directory. -/
def sessionOutsideWorkspace : IO Unit :=
  withTestDir fun d => do
    let other := d.path / "other"
    IO.FS.createDirAll other
    let files ← d.startIndexFiles other
    check "session directory" files.workspaceSession.workspaceRoot?.isNone
    check "live layer" (← files.liveFile.pathExists)
    IO.println s!"sessions: {← readDirNames (d.path / "sessions")}"
    files.stop
    -- On Windows, the open handle keeps the lock file of the session.
    let names := (← readDirNames (d.path / "sessions")).filter (· != "session-*.lock")
    IO.println s!"after the stop: {names}"

in_test_run
/--
info: sessions: #[session-*, session-*.lock, state.lock]
after the stop: #[state.lock]
-/
#guard_msgs in
#eval sessionOutsideWorkspace

/-! ## The first build and later changes -/

/--
The first build handles the modules with an artifact in batches and reports its progress. The delta
takes those whose artifacts differ from the base file of their directory. A shadowed artifact does
not count.
-/
def firstBuild : IO Unit :=
  withTwoDirs (adjust := ({ · with batchSize := 2 })) fun t => do
    IO.println s!"progress: {← t.m.readProgress}"
    IO.println s!"delta: {← readDeltaModules t.m.files.deltaFile}"
    IO.println s!"index: {← readLines t.r [`A, `B, `C, `D, `S]}"

in_test_run
/--
info: progress: #[0/4, 2/4, 4/4, done]
delta: #[A:1, C:3, S:1]
index: A:1, B:2, C:3, D:40, S:1
-/
#guard_msgs in
#eval firstBuild

/--
Events for changed artifacts: `C` changes, `B` changes to differ from the base file, and `A` is
written again with the same content. Then `C` equals the base file again, so the delta drops it.
-/
def artifactEvents : IO Unit :=
  withTwoDirs fun t => do
    writeArtifact t.l2 (definitionIlean `C 31)
    writeArtifact t.l2 (definitionIlean `B 20)
    writeArtifact t.l1 (definitionIlean `A 1)
    t.m.sendAndWait (.artifactsChanged #[
      modToFilePath t.l2 `C "ilean", modToFilePath t.l2 `B "ilean", modToFilePath t.l1 `A "ilean"
    ])
    IO.println s!"after the changes: {← readDeltaModules t.m.files.deltaFile}"
    writeArtifact t.l2 (definitionIlean `C 30)
    t.m.sendAndWait (.artifactsChanged #[modToFilePath t.l2 `C "ilean"])
    IO.println s!"C equals the base file: {← readDeltaModules t.m.files.deltaFile}"

in_test_run
/--
info: after the changes: #[A:1, B:20, C:31, S:1]
C equals the base file: #[A:1, B:20, S:1]
-/
#guard_msgs in
#eval artifactEvents

/--
An event for a missing artifact removes its module from the delta. Readers then get a module that a
base file still holds from the base file, here `B`.
-/
def removedArtifacts : IO Unit :=
  withTwoDirs fun t => do
    writeArtifact t.l2 (definitionIlean `B 20)
    t.m.sendAndWait (.artifactsChanged #[modToFilePath t.l2 `B "ilean"])
    IO.println s!"before the removal: {← readDeltaModules t.m.files.deltaFile}"
    IO.FS.removeFile (modToFilePath t.l2 `B "ilean")
    IO.FS.removeFile (modToFilePath t.l1 `A "ilean")
    t.m.sendAndWait (.artifactsChanged
      #[modToFilePath t.l2 `B "ilean", modToFilePath t.l1 `A "ilean"])
    IO.println s!"after the events: {← readDeltaModules t.m.files.deltaFile}, records: \
      {← readRecordedModules t.m.files.deltaFile}"
    IO.println s!"index: {← readLines t.r [`A, `B, `C]}"

in_test_run
/--
info: before the removal: #[A:1, B:20, C:3, S:1]
after the events: #[C:3, S:1], records: #[C, S]
index: A:none, B:2, C:3
-/
#guard_msgs in
#eval removedArtifacts

/--
With a quiet time, an event for a missing artifact keeps the data of its module: Lake deletes each
artifact before it builds its module again. A full scan with a removal delay keeps the data too,
and a full scan without one removes the data at once. With a short quiet time, the data goes
without a scan, also the data of a module that only a full scan with a removal delay found, and a
module whose artifact comes back keeps its row.
-/
def removalAfterQuietTime : IO Unit := do
  withTwoDirs (adjust := ({ · with removalDelayMs := 3600000 })) fun t => do
    IO.FS.removeFile (modToFilePath t.l1 `A "ilean")
    t.m.sendAndWait (.artifactsChanged #[modToFilePath t.l1 `A "ilean"])
    IO.println s!"after the event: {← readDeltaModules t.m.files.deltaFile}"
    IO.FS.removeFile (modToFilePath t.l2 `C "ilean")
    t.m.sendAndWait (.fullScan (hasRemovalDelay := true))
    IO.println s!"after a full scan with a removal delay: \
      {← readDeltaModules t.m.files.deltaFile}"
    t.m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after a full scan: {← readDeltaModules t.m.files.deltaFile}"
  withTwoDirs (adjust := ({ · with removalDelayMs := 50 })) fun t => do
    IO.FS.removeFile (modToFilePath t.l1 `A "ilean")
    IO.FS.removeFile (modToFilePath t.l2 `C "ilean")
    t.m.sendAndWait (.fullScan (hasRemovalDelay := true))
    writeArtifact t.l2 (definitionIlean `C 31)
    t.m.sendAndWait (.artifactsChanged #[modToFilePath t.l2 `C "ilean"])
    waitUntil "the removal after the quiet time of a full scan" do
      return (← readDeltaModules t.m.files.deltaFile) == #["C:31", "S:1"]
  withTwoDirs (adjust := ({ · with removalDelayMs := 50 })) fun t => do
    IO.FS.removeFile (modToFilePath t.l1 `A "ilean")
    IO.FS.removeFile (modToFilePath t.l2 `C "ilean")
    t.m.sendAndWait (.artifactsChanged
      #[modToFilePath t.l1 `A "ilean", modToFilePath t.l2 `C "ilean"])
    writeArtifact t.l2 (definitionIlean `C 31)
    t.m.sendAndWait (.artifactsChanged #[modToFilePath t.l2 `C "ilean"])
    waitUntil "the removal after the quiet time" do
      return (← readDeltaModules t.m.files.deltaFile) == #["C:31", "S:1"]

in_test_run
/--
info: after the event: #[A:1, C:3, S:1]
after a full scan with a removal delay: #[A:1, C:3, S:1]
after a full scan: #[S:1]
-/
#guard_msgs in
#eval removalAfterQuietTime

/-- A new base file of `L2` that differs from all its artifacts: the delta takes `B` and `C`. -/
def newBaseFile : IO Unit :=
  withTwoDirs fun t => do
    writeBaseFile (baseFileOf t.l2)
      #[definitionIlean `B 200, definitionIlean `C 300, definitionIlean `D 400]
    t.m.sendAndWait (.baseFilesChanged #[baseFileOf t.l2])
    IO.println s!"delta: {← readDeltaModules t.m.files.deltaFile}"
    IO.println s!"index: {← readLines t.r [`B, `C, `D]}"

in_test_run
/--
info: delta: #[A:1, B:2, C:3, S:1]
index: B:2, C:3, D:400
-/
#guard_msgs in
#eval newBaseFile

/--
The full scan trusts an artifact whose stat equals its record. Here, the delta claims another hash
for `S`, which models a rewrite in place with the same stat. `lean -i` replaces an artifact with a
new file, so its stat changes also for the same content, and the scan reads its hash.
-/
def sameStat : IO Unit :=
  withTwoDirs fun t => do
    let db ← Connection.open t.m.files.deltaFile
    db.setBusyTimeout 10000
    db.exec "UPDATE artifact SET content_hash = 1 WHERE module_name_id = \
      (SELECT id FROM name WHERE value = 'S')"
    t.m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"same stat, hash read: {(← readHashOfS? db) != some 1}"
    writeArtifact t.l1 (definitionIlean `S 1)
    t.m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"replaced artifact, hash read: {(← readHashOfS? db) != some 1}"
    db.close
where
  /-- The content hash of the record of `S` in the delta of `db`. -/
  readHashOfS? (db : Connection) : IO (Option Int64) :=
    db.queryInt64? "SELECT a.content_hash FROM artifact a JOIN name n ON n.id = a.module_name_id \
      WHERE n.value = 'S'"

in_test_run
/--
info: same stat, hash read: false
replaced artifact, hash read: true
-/
#guard_msgs in
#eval sameStat

/--
An artifact that appears in an earlier directory: the scan of the later directory forgets the old
record, but keeps the queued artifact of the earlier one.
-/
def movedToEarlierDirectory : IO Unit :=
  withTwoDirs fun t => do
    writeArtifact t.l2 (definitionIlean `T 7)
    t.m.sendAndWait (.fullScan (hasRemovalDelay := false))
    writeArtifact t.l1 (definitionIlean `T 8)
    t.m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"index: {← readLines t.r [`T]}, logs: {← t.m.readLogs}"

in_test_run
/-- info: index: T:8, logs: #[] -/
#guard_msgs in
#eval movedToEarlierDirectory

/--
A batch that fails, for example on a full disk, is logged and comes back later. Here, batches fail
while the `ref` table, which only batches use, has another name.
-/
def failedBatch : IO Unit :=
  withTwoDirs fun t => do
    let db ← Connection.open t.m.files.deltaFile
    db.setBusyTimeout 10000
    db.exec "ALTER TABLE ref RENAME TO ref_away"
    writeArtifact t.l1 (definitionIlean `U 9)
    t.m.maintainer.send (.artifactsChanged #[modToFilePath t.l1 `U "ilean"])
    waitUntil "the failed batch" do return !(← t.m.readLogs).isEmpty
    db.exec "ALTER TABLE ref_away RENAME TO ref"
    db.close
    t.m.waitIdle
    check "the failed batch is logged" ((← t.m.readLogs).all (·.contains "no such table"))
    IO.println s!"index: {← readLines t.r [`U]}"

in_test_run
/-- info: index: U:9 -/
#guard_msgs in
#eval failedBatch

/--
A second session on the same workspace waits for the indexer lock, so its `whenIdle` finishes at
once. A base file that appears later in `L1`: the indexer drops `S` from the delta, and the readers
of both sessions find it in the base file.
-/
def secondSession : IO Unit :=
  withTwoDirs fun t => do
    let files2 ← t.d.startIndexFiles (t.d.path / "ws")
    let m2 ← t.d.startMaintainer files2 #[t.l1, t.l2]
    check "the second maintainer waits" !(← m2.maintainer.indexerLockTaken.isResolved)
    m2.waitIdle
    check "own live layer" (files2.liveFile != t.m.files.liveFile)
    check "the live layer of the first session stays" (← t.m.files.liveFile.pathExists)
    writeBaseFile (baseFileOf t.l1) #[definitionIlean `S 1]
    t.m.sendAndWait (.baseFilesChanged #[baseFileOf t.l1])
    IO.println s!"delta: {← readDeltaModules t.m.files.deltaFile}"
    let r2 ← t.d.openReader m2.maintainer.layers ignoreLayerErrors
    IO.println s!"index: {← readLines t.r [`S]}, in the second session: {← readLines r2 [`S]}"

in_test_run
/--
info: delta: #[A:1, C:3]
index: S:1, in the second session: S:1
-/
#guard_msgs in
#eval secondSession

/-! ## More library directories -/

/--
A directory that is on the search path several times counts once. Lake and the sysroot both add the
library directory of the toolchain, for example.
-/
def duplicateDirectories : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `E 5)
    writeArtifact l (definitionIlean `F 6)
    writeBaseFile (baseFileOf l) #[definitionIlean `E 5]
    let m ← startInWorkspace d "ws" #[l, l / ".", l]
    m.waitIdle
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    let db ← Connection.open m.files.deltaFile (isReadOnly := true)
    let dirs? ← db.queryInt64? "SELECT count(*) FROM library_dir"
    let artifacts? ← db.queryInt64? "SELECT count(*) FROM artifact"
    db.close
    IO.println s!"directories: {dirs?}, artifacts: {artifacts?}, layers: \
      {m.maintainer.layers.size}, delta: {← readDeltaModules m.files.deltaFile}"

in_test_run
/-- info: directories: (some 1), artifacts: (some 2), layers: 3, delta: #[F:6] -/
#guard_msgs in
#eval duplicateDirectories

/--
A library directory that the search path names with a separator at its end: a file-watcher event
names the artifact by its clean path and still finds the library directory.
-/
def searchPathSpelling : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    IO.FS.createDirAll l
    let spelling : FilePath := ⟨l.toString ++ String.singleton FilePath.pathSeparator⟩
    let m ← startInWorkspace d "ws" #[spelling]
    m.waitIdle
    writeArtifact l (definitionIlean `E 5)
    m.sendAndWait (.artifactsChanged #[modToFilePath l `E "ilean"])
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}"

in_test_run
/-- info: delta: #[E:5] -/
#guard_msgs in
#eval searchPathSpelling

/--
A library directory that the full scan cannot read does not stop it: the other directories get
their modules, and the first build ends. The next full scan reads the directory. Here, a file is in
the place of the directory at first.
-/
def unreadableDirectory : IO Unit :=
  withTestDir fun d => do
    let la := d.path / "pkga" / "lib"
    let lb := d.path / "pkgb" / "lib"
    writeArtifact la (definitionIlean `P 31)
    IO.FS.createDirAll (d.path / "pkgb")
    IO.FS.writeFile lb "not a directory"
    let m ← startInWorkspace d "ws" #[la, lb]
    m.waitIdle
    let db ← Connection.open m.files.deltaFile (isReadOnly := true)
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, first build ended: \
      {← checkHasLookupIndexes db}"
    let logs := withoutErrors (← m.readLogs)
    -- Windows reports the base file below `lb`, which is a file, as missing. Other systems report
    -- an error, which the maintainer logs.
    let baseFileLog := "cannot check the base file of a library directory"
    IO.println s!"log of the base file as the system gives it: \
      {logs.contains baseFileLog == !System.Platform.isWindows}"
    IO.println s!"other logs: {logs.filter (· != baseFileLog)}"
    db.close
    IO.FS.removeFile lb
    writeArtifact lb (definitionIlean `Q.R 32)
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after the next full scan: {← readDeltaModules m.files.deltaFile}"

in_test_run
/--
info: delta: #[P:31], first build ended: true
log of the base file as the system gives it: true
other logs: #[skipping a library directory in the full scan]
after the next full scan: #[P:31, Q.R:32]
-/
#guard_msgs in
#eval unreadableDirectory

/--
A record whose artifact is gone when a task starts: the first scan removes it. Readers get the
module from the base file of the second directory, which holds it.
-/
def recordWithoutArtifact : IO Unit :=
  withTestDir fun d => do
    let la := d.path / "pkga" / "lib"
    let lb := d.path / "pkgb" / "lib"
    IO.FS.createDirAll la
    writeBaseFile (baseFileOf lb) #[definitionIlean `M 41]
    let ws ← d.createWorkspace "ws"
    let files ← d.startIndexFiles ws
    let ix ← createLayer files.deltaFile .delta
    let records ← RecordStatements.new ix.db (← Storage.InternTable.new ix.db "name")
    ix.db.withImmediateTransaction do
      let dirId ← records.readOrAddLibraryDir (← libDirKey (some ws) la)
      records.writeRecord dirId {
        module := `M
        stat := { fileId := 0, modified := ⟨0, 0⟩, size := 0 }
        hash := 1
      }
    ix.db.close
    let m ← d.startMaintainer files #[la, lb]
    m.waitIdle
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    IO.println s!"delta: {← readDeltaModules files.deltaFile}, records: \
      {← readRecordedModules files.deltaFile}, index: {← readLines r [`M]}"

in_test_run
/-- info: delta: #[], records: #[], index: M:41 -/
#guard_msgs in
#eval recordWithoutArtifact

/--
A library directory that leaves the search path keeps its modules in the delta while its artifacts
exist: the search path of another watchdog of the delta can have it. An event for one of its
artifacts that is gone removes the module, and a full scan removes the modules of a directory that
is gone.
-/
def directoryOffSearchPath : IO Unit :=
  withTestDir fun d => do
    let la := d.path / "pkga" / "lib"
    let lb := d.path / "pkgb" / "lib"
    writeArtifact la (definitionIlean `A 1)
    writeArtifact lb (definitionIlean `B 2)
    writeArtifact lb (definitionIlean `C 3)
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[la, lb]
    m1.waitIdle
    (← m1.maintainer.stop).wait
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[la]
    m2.waitIdle
    IO.println s!"off the search path: {← readDeltaModules m2.files.deltaFile}"
    IO.FS.removeFile (modToFilePath lb `B "ilean")
    m2.sendAndWait (.artifactsChanged #[modToFilePath lb `B "ilean"])
    IO.println s!"after an event for B: {← readDeltaModules m2.files.deltaFile}"
    IO.FS.removeDirAll lb
    m2.sendAndWait (.fullScan (hasRemovalDelay := false))
    let db ← Connection.open m2.files.deltaFile (isReadOnly := true)
    let dirs? ← db.queryInt64? "SELECT count(*) FROM library_dir"
    db.close
    IO.println s!"directory gone: {← readDeltaModules m2.files.deltaFile}, directories: {dirs?}"

in_test_run
/--
info: off the search path: #[A:1, B:2, C:3]
after an event for B: #[A:1, C:3]
directory gone: #[A:1], directories: (some 1)
-/
#guard_msgs in
#eval directoryOffSearchPath

/--
A module that moves between two library directories while other search paths are in use. The
maintainers with the search paths `[X, Y]`, `[Y]` and `[X, Y]` again each give the module of the
first directory that has it.
-/
def changingSearchPaths : IO Unit :=
  withTestDir fun d => do
    let x := d.path / "pkgx" / "lib"
    let y := d.path / "pkgy" / "lib"
    writeArtifact x (definitionIlean `M 1)
    writeArtifact y (definitionIlean `M 2)
    let ws ← d.createWorkspace "ws"
    let mut results := #[]
    for searchPath in #[#[x, y], #[y], #[x, y]] do
      let m ← d.startMaintainer (← d.startIndexFiles ws) searchPath
      m.waitIdle
      results := results ++ (← readDeltaModules m.files.deltaFile)
      (← m.maintainer.stop).wait
    IO.println s!"delta: {results}"

in_test_run
/-- info: delta: #[M:1, M:2, M:1] -/
#guard_msgs in
#eval changingSearchPaths

/--
An artifact that an event finds in an earlier directory shadows the module of a later one, whose
record goes, as in a full scan. Once the earlier artifact is gone, the next full scan copies the
module of the later directory again.
-/
def eventInEarlierDirectory : IO Unit :=
  withTestDir fun d => do
    let la := d.path / "pkga" / "lib"
    let lb := d.path / "pkgb" / "lib"
    IO.FS.createDirAll la
    writeArtifact lb (definitionIlean `M 51)
    let m ← startInWorkspace d "ws" #[la, lb]
    m.waitIdle
    writeArtifact la (definitionIlean `M 52)
    m.sendAndWait (.artifactsChanged #[modToFilePath la `M "ilean"])
    IO.println s!"after the event: {← readDeltaModules m.files.deltaFile}"
    IO.FS.removeFile (modToFilePath la `M "ilean")
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after the next full scan: {← readDeltaModules m.files.deltaFile}"

in_test_run
/--
info: after the event: #[M:52]
after the next full scan: #[M:51]
-/
#guard_msgs in
#eval eventInEarlierDirectory

/--
A maintainer whose client reports no changes of files scans periodically, so it finds a change
without an event. Before each scan, it runs the action that the watchdog passes, which clears the
URI cache of the watchdog.
-/
def periodicScan : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `V 61)
    let m ← startInWorkspace d "ws" #[l] ({ · with minScanPeriodMs := 20 })
    let scans ← IO.mkRef 0
    m.maintainer.scanPeriodically (scans.modify (· + 1))
    m.waitIdle
    writeArtifact l (definitionIlean `V 62)
    waitUntil "a periodic scan finds the change" do
      return (← readDeltaModules m.files.deltaFile) == #["V:62"]
    -- The scan that finds the change can be the first one, so the second run of the action can
    -- come later.
    waitUntil "the action runs before each scan" do
      return (← scans.get) ≥ 2

in_test_run
#guard_msgs in
#eval periodicScan

/--
A library directory whose path on the search path contains a link, here `.lake/build`. File-watcher
events name the same path, so they find its artifacts and its base file without resolving the link.
-/
def linkedLibraryDirectory : IO Unit :=
  withTestDir fun d => do
    if !isSymlinkSupported then
      return
    let real := d.path / "real-build" / "lib" / "lean"
    IO.FS.createDirAll real
    let ws ← d.createWorkspace "ws"
    IO.FS.createDirAll (ws / ".lake")
    createSymlink (d.path / "real-build") (ws / ".lake" / "build")
    let linked := ws / ".lake" / "build" / "lib" / "lean"
    let m ← d.startMaintainer (← d.startIndexFiles ws) #[linked]
    m.waitIdle
    writeArtifact real (definitionIlean `W 71)
    m.sendAndWait (.artifactsChanged #[modToFilePath linked `W "ilean"])
    check "an artifact event" ((← readDeltaModules m.files.deltaFile) == #["W:71"])
    writeBaseFile (baseFileOf real) #[definitionIlean `W 71]
    m.sendAndWait (.baseFilesChanged #[baseFileOf linked])
    check "a base file event" (← readDeltaModules m.files.deltaFile).isEmpty

in_test_run
#guard_msgs in
#eval linkedLibraryDirectory

/--
A workspace that the client opened through a link: the search path has the real path of the library
directory, as Lake gives it, and file-watcher events name the artifacts through the link. The
maintainer finds their modules by the real path of their directory, also for a deleted artifact.
-/
def linkedWorkspace : IO Unit :=
  withTestDir fun d => do
    if !isSymlinkSupported then
      IO.println "after an event through the link: #[W:71], after a delete: #[]"
      return
    let ws ← d.createWorkspace "ws"
    let lib := ws / ".lake" / "build" / "lib" / "lean"
    IO.FS.createDirAll lib
    createSymlink ws (d.path / "link")
    let linkedLib := d.path / "link" / ".lake" / "build" / "lib" / "lean"
    let m ← d.startMaintainer (← d.startIndexFiles ws) #[lib]
    m.waitIdle
    writeArtifact lib (definitionIlean `W 71)
    m.sendAndWait (.artifactsChanged #[modToFilePath linkedLib `W "ilean"])
    let afterEvent ← readDeltaModules m.files.deltaFile
    IO.FS.removeFile (modToFilePath lib `W "ilean")
    m.sendAndWait (.artifactsChanged #[modToFilePath linkedLib `W "ilean"])
    IO.println s!"after an event through the link: {afterEvent}, after a delete: \
      {← readDeltaModules m.files.deltaFile}"

in_test_run
/-- info: after an event through the link: #[W:71], after a delete: #[] -/
#guard_msgs in
#eval linkedWorkspace

/-! ## Several base files -/

/--
A removed artifact whose module a base file holds: the delta drops the module, and readers get it
from the base file, also after a change of an earlier base file between two starts.
-/
def removedArtifactAndTwoBaseFiles : IO Unit :=
  withTestDir fun d => do
    let l1 := d.path / "pkg1" / "lib"
    let l2 := d.path / "pkg2" / "lib"
    writeArtifact l1 (definitionIlean `X 5)
    writeBaseFile (baseFileOf l1) #[definitionIlean `X 5]
    writeArtifact l2 (definitionIlean `M 42)
    writeBaseFile (baseFileOf l2) #[definitionIlean `M 41]
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[l1, l2]
    m1.waitIdle
    IO.println s!"with the artifact: {← readDeltaModules m1.files.deltaFile}"
    IO.FS.removeFile (modToFilePath l2 `M "ilean")
    m1.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after the removal: {← readDeltaModules m1.files.deltaFile}"
    (← m1.maintainer.stop).wait
    -- While no watchdog runs, the base file of `L1` changes.
    writeBaseFile (baseFileOf l1) #[definitionIlean `X 5, definitionIlean `Y 6]
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l1, l2]
    m2.waitIdle
    let r ← d.openReader m2.maintainer.layers ignoreLayerErrors
    IO.println s!"next start: {← readDeltaModules m2.files.deltaFile}, index: {← readLines r [`M]}"

in_test_run
/--
info: with the artifact: #[M:42]
after the removal: #[]
next start: #[], index: M:41
-/
#guard_msgs in
#eval removedArtifactAndTwoBaseFiles

/--
Readers find a stale copy of a module in the base file of an earlier directory first, so the delta
holds the module also if the base file of its own directory holds its content. First, `L1` has a
base file with `M` but no artifact of it; then `M` moves from `L1` to `L2`.
-/
def staleCopyInEarlierBaseFile : IO Unit := do
  withTestDir fun d => do
    let l1 := d.path / "pkg1" / "lib"
    let l2 := d.path / "pkg2" / "lib"
    IO.FS.createDirAll l1
    writeBaseFile (baseFileOf l1) #[definitionIlean `M 1]
    writeArtifact l2 (definitionIlean `M 2)
    writeBaseFile (baseFileOf l2) #[definitionIlean `M 2]
    let m ← startInWorkspace d "ws" #[l1, l2]
    m.waitIdle
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    IO.println
      s!"stale copy in L1: {← readDeltaModules m.files.deltaFile}, index: {← readLines r [`M]}"
  withTestDir fun d => do
    let l1 := d.path / "pkg1" / "lib"
    let l2 := d.path / "pkg2" / "lib"
    writeArtifact l1 (definitionIlean `M 1)
    writeBaseFile (baseFileOf l1) #[definitionIlean `M 1]
    writeArtifact l2 (definitionIlean `M 2)
    writeBaseFile (baseFileOf l2) #[definitionIlean `M 2]
    let m ← startInWorkspace d "ws" #[l1, l2]
    m.waitIdle
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    IO.println s!"in L1: {← readDeltaModules m.files.deltaFile}, index: {← readLines r [`M]}"
    IO.FS.removeFile (modToFilePath l1 `M "ilean")
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"moved to L2: {← readDeltaModules m.files.deltaFile}, index: {← readLines r [`M]}"

in_test_run
/--
info: stale copy in L1: #[M:2], index: M:2
in L1: #[], index: M:1
moved to L2: #[M:2], index: M:2
-/
#guard_msgs in
#eval staleCopyInEarlierBaseFile

/--
A change of a base file queues all modules. If this step fails, the maintainer does it again at its
next step, with its connection to the new base file. Here, the step fails while the table `artifact`
has another name.
-/
def failedBaseCheck : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `B 2)
    writeArtifact l (definitionIlean `C 3)
    writeBaseFile (baseFileOf l) #[definitionIlean `B 2, definitionIlean `C 30]
    let m ← startInWorkspace d "ws" #[l]
    m.waitIdle
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    let db ← Connection.open m.files.deltaFile
    db.setBusyTimeout 10000
    db.exec "ALTER TABLE artifact RENAME TO artifact_away"
    writeBaseFile (baseFileOf l) #[definitionIlean `B 200, definitionIlean `C 300]
    m.sendAndWait (.baseFilesChanged #[baseFileOf l])
    db.exec "ALTER TABLE artifact_away RENAME TO artifact"
    db.close
    IO.println s!"logs: {withoutErrors (← m.readLogs)}"
    -- The artifact of `B` gets a new stat, with the content of the old base file only.
    writeArtifact l (definitionIlean `B 2)
    m.sendAndWait (.artifactsChanged #[modToFilePath l `B "ilean"])
    IO.println
      s!"after an event: {← readDeltaModules m.files.deltaFile}, index: {← readLines r [`B]}"
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println
      s!"after a full scan: {← readDeltaModules m.files.deltaFile}, index: {← readLines r [`B, `C]}"

in_test_run
/--
info: logs: #[no such table]
after an event: #[B:2, C:3], index: B:2
after a full scan: #[B:2, C:3], index: B:2, C:3
-/
#guard_msgs in
#eval failedBaseCheck

/--
Overwrites the root page of the schema object `name` in the database at `path` with `0xFF`, after a
checkpoint of its write-ahead log.
-/
def damageObject (path : FilePath) (name : String) : IO Unit := do
  let db ← Connection.open path
  discard <| db.queryInt64? "PRAGMA wal_checkpoint(TRUNCATE)"
  let some root ← db.queryInt64? s!"SELECT rootpage FROM sqlite_schema WHERE name = '{name}'"
    | throw <| .userError s!"no {name}"
  let some pageSize ← db.queryInt64? "PRAGMA page_size"
    | throw <| .userError "no page size"
  db.close
  let bytes ← IO.FS.readBinFile path
  let start := ((root - 1) * pageSize).toNatClampNeg
  let mut damaged := bytes
  for i in [start:start + pageSize.toNatClampNeg] do
    damaged := damaged.set! i 0xFF
  IO.FS.writeBinFile path damaged

/--
A base file that turns out to be damaged counts as missing until it changes, as it does for readers:
the transactions of the maintainer go on, and the delta takes the modules of the directory that
change. Here, an index of `name` in the base file of `L2` is damaged.
-/
def damagedBaseFileInMaintainer : IO Unit :=
  withTestDir fun d => do
    let l1 := d.path / "pkg1" / "lib"
    let l2 := d.path / "pkg2" / "lib"
    writeArtifact l1 (definitionIlean `R 1)
    writeArtifact l2 (definitionIlean `Z 2)
    writeBaseFile (baseFileOf l2) #[definitionIlean `Z 20]
    let db ← Connection.open (baseFileOf l2) (isReadOnly := true)
    let indexes ←
      Storage.collectRows
        (← db.prepare "SELECT name FROM sqlite_schema WHERE type = 'index' AND tbl_name = 'name'")
        #[] (·.columnText 0)
    db.close
    let some index := indexes[0]?
      | throw <| .userError "no index of name"
    damageObject (baseFileOf l2) index
    let m ← startInWorkspace d "ws" #[l1, l2]
    m.waitIdle
    IO.println s!"first build: {← readDeltaModules m.files.deltaFile}"
    writeArtifact l1 (definitionIlean `X 3)
    writeArtifact l2 (definitionIlean `Z 4)
    m.sendAndWait (.artifactsChanged #[modToFilePath l1 `X "ilean", modToFilePath l2 `Z "ilean"])
    IO.println s!"after events: {← readDeltaModules m.files.deltaFile}"
    IO.FS.removeFile (modToFilePath l1 `R "ilean")
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after a removal: {← readDeltaModules m.files.deltaFile}"
    IO.println s!"logs: {withoutErrors (← m.readLogs)}"

in_test_run
/--
info: first build: #[R:1, Z:2]
after events: #[R:1, X:3, Z:4]
after a removal: #[X:3, Z:4]
logs: #[ignoring a damaged base file until it changes]
-/
#guard_msgs in
#eval damagedBaseFileInMaintainer

/--
A base file that cannot be opened is logged once: later scans skip it until its stat changes, and
the delta holds the modules of its directory. A valid base file then replaces it.
-/
def unusableBaseFile : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `U 1)
    IO.FS.createDirAll (baseFileOf l).parent.get!
    IO.FS.writeFile (baseFileOf l) "not a database"
    let m ← startInWorkspace d "ws" #[l]
    m.waitIdle
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    let logCount := fun (logs : Array String) =>
      (logs.filter (·.startsWith "ignoring the reference index")).size
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, logs: {logCount (← m.readLogs)}"
    writeBaseFile (baseFileOf l) #[definitionIlean `U 1]
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"after a valid base file: {← readDeltaModules m.files.deltaFile}, logs: \
      {logCount (← m.readLogs)}"

in_test_run
/--
info: delta: #[U:1], logs: 1
after a valid base file: #[], logs: 1
-/
#guard_msgs in
#eval unusableBaseFile

/-! ## Artifacts that a writer has not finished -/

/--
An artifact that changes after the scan queued it: the copy checks its content again, so the delta
does not repeat the base file. The scan sees a truncated artifact, whose copy waits for its writer.
-/
def changeAfterScan : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeBaseFile (baseFileOf l) #[definitionIlean `H 13]
    let artifact := modToFilePath l `H "ilean"
    IO.FS.createDirAll artifact.parent.get!
    IO.FS.writeBinFile artifact ((Ilean.encode (definitionIlean `H 13)).extract 0 20)
    let m ← startInWorkspace d "ws" #[l]
    waitUntil "the scan of the truncated artifact" do return (← m.readProgress).contains "0/1"
    writeArtifact l (definitionIlean `H 13)
    m.waitIdle
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, last progress report: \
      {(← m.readProgress).back?}"

in_test_run
/-- info: delta: #[], last progress report: (some done) -/
#guard_msgs in
#eval changeAfterScan

/--
After a change of a base file, the delta names no base state until the maintainer got to all
modules, so the next maintainer of the delta checks all of them again. Here, the transactions of
the first maintainer fail after the change, and the artifact of `K` keeps its stat: only the base
state tells the second maintainer that the record of `K` is stale.
-/
def baseChangeBeforeRestart : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `K 21)
    writeBaseFile (baseFileOf l) #[definitionIlean `K 21]
    let ws ← d.createWorkspace "ws"
    let isFailing ← IO.mkRef false
    let failWhileSet : IO Unit := do
      if ← isFailing.get then
        throw <| .userError "injected failure"
    let m1 ←
      d.startMaintainer (← d.startIndexFiles ws) #[l] ({ · with beforeCommit := failWhileSet })
    m1.waitIdle
    IO.println s!"delta: {← readDeltaModules m1.files.deltaFile}, records: \
      {← readRecordedModules m1.files.deltaFile}, base state stored: \
      {(← readBaseState m1.files.deltaFile) != ""}"
    isFailing.set true
    writeBaseFile (baseFileOf l) #[definitionIlean `K 22]
    m1.maintainer.send (.baseFilesChanged #[baseFileOf l])
    waitUntil "the failed transaction" do return !(← m1.readLogs).isEmpty
    (← m1.maintainer.stop).wait
    IO.println s!"after the failure: {← readDeltaModules m1.files.deltaFile}, base state stored: \
      {(← readBaseState m1.files.deltaFile) != ""}"
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m2.waitIdle
    let r ← d.openReader m2.maintainer.layers ignoreLayerErrors
    IO.println s!"after the next start: {← readDeltaModules m2.files.deltaFile}, index: \
      {← readLines r [`K]}, base state stored: {(← readBaseState m2.files.deltaFile) != ""}"
where
  /-- The base state that the delta at `path` stores. -/
  readBaseState (path : FilePath) : IO String := do
    let db ← Connection.open path (isReadOnly := true)
    try
      let st ← db.prepare "SELECT base_state FROM delta_state"
      return (← st.firstRow? #[] (·.columnText 0)).getD ""
    finally
      db.close

in_test_run
/--
info: delta: #[], records: #[K], base state stored: true
after the failure: #[], base state stored: false
after the next start: #[K:21], index: K:21, base state stored: true
-/
#guard_msgs in
#eval baseChangeBeforeRestart

/--
An artifact that counts for a module removes the queued copy of the module from a later directory.
Here, the artifact of `M` in `L2` waits for its writer when `M` appears in `L1` with the content of
the base file of `L1`.
-/
def queuedCopyOfShadowedModule : IO Unit :=
  withTestDir fun d => do
    let l1 := d.path / "pkg1" / "lib"
    let l2 := d.path / "pkg2" / "lib"
    IO.FS.createDirAll l1
    writeBaseFile (baseFileOf l1) #[definitionIlean `M 1]
    let artifact := modToFilePath l2 `M "ilean"
    IO.FS.createDirAll artifact.parent.get!
    IO.FS.writeBinFile artifact ((Ilean.encode (definitionIlean `M 2)).extract 0 20)
    let m ← startInWorkspace d "ws" #[l1, l2]
    waitUntil "the scan of the truncated artifact" do return (← m.readProgress).contains "0/1"
    writeArtifact l1 (definitionIlean `M 1)
    m.maintainer.send (.artifactsChanged #[modToFilePath l1 `M "ilean"])
    waitUntil "the record of M in L1" do return (← readRecordedModules m.files.deltaFile) == #[`M]
    writeArtifact l2 (definitionIlean `M 2)
    m.waitIdle
    let r ← d.openReader m.maintainer.layers ignoreLayerErrors
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, records: \
      {← readRecordedModules m.files.deltaFile}, index: {← readLines r [`M]}"

in_test_run
/-- info: delta: #[], records: #[M], index: M:1 -/
#guard_msgs in
#eval queuedCopyOfShadowedModule

/--
An artifact that stays unfinished: the maintainer drops it after its last attempt, logs it once, and
leaves it alone until its stat changes, so later scans do not wait for it again. The first build
ends without it.
-/
def unfinishedArtifact : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `G 1)
    let artifact := modToFilePath l `T "ilean"
    IO.FS.writeBinFile artifact ((Ilean.encode (definitionIlean `T 2)).extract 0 20)
    let m ← startInWorkspace d "ws" #[l] ({ · with retryDelayMs := 1 })
    m.waitIdle
    let progress ← m.readProgress
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, logs: \
      {withShortPaths d (← m.readLogs)}, progress: \
      {progress.back?}, no progress after the first build: {(← m.readProgress) == progress}"
    writeArtifact l (definitionIlean `T 2)
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"finished: {← readDeltaModules m.files.deltaFile}"

in_test_run
/--
info: delta: #[G:1], logs: #[skipping <d>/pkg/lib/T.ilean: not ready after 50 attempts], progress: (some done), no progress after the first build: true
finished: #[G:1, T:2]
-/
#guard_msgs in
#eval unfinishedArtifact

/--
An artifact that the maintainer cannot read, here because a directory has its path: the maintainer
drops it after its last attempt, logs it once with its path, and leaves it alone until its stat
changes, as for an artifact that stays unfinished. So a later event for it costs no attempts.
-/
def unreadableArtifact : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `G 1)
    let artifact := modToFilePath l `T "ilean"
    let m ← startInWorkspace d "ws" #[l] ({ · with retryDelayMs := 1 })
    m.waitIdle
    IO.FS.createDir artifact
    let statBefore? ← Storage.FileStat.read? artifact
    m.sendAndWait (.artifactsChanged #[artifact])
    m.sendAndWait (.artifactsChanged #[artifact])
    -- The maintainer logs the artifact once for each stat that it has.
    let isSameStat := (← Storage.FileStat.read? artifact) == statBefore?
    IO.println s!"the stat of the artifact stays the same: {isSameStat}"
    -- The text of the error depends on the system.
    let logs := (withShortPaths d (← m.readLogs)).map fun log => (log.splitOn " attempts").headD ""
    IO.println s!"delta: {← readDeltaModules m.files.deltaFile}, logs: {logs}"
    IO.FS.removeDir artifact
    writeArtifact l (definitionIlean `T 2)
    m.sendAndWait (.artifactsChanged #[artifact])
    IO.println s!"readable: {← readDeltaModules m.files.deltaFile}"

in_test_run
/--
info: the stat of the artifact stays the same: true
delta: #[G:1], logs: #[skipping <d>/pkg/lib/T.ilean: cannot read it after 50]
readable: #[G:1, T:2]
-/
#guard_msgs in
#eval unreadableArtifact

/--
Several artifacts that the maintainer skips for the same reason give one line of the log, here two
artifacts that hold the module of another file.
-/
def skippedArtifactsInOneLine : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    IO.FS.createDirAll l
    let content := Ilean.encode (definitionIlean `Other 1)
    IO.FS.writeBinFile (l / "P.ilean") content
    IO.FS.writeBinFile (l / "Q.ilean") content
    let m ← startInWorkspace d "ws" #[l]
    m.waitIdle
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"logs: {withShortPaths d (← m.readLogs)}, delta: \
      {← readDeltaModules m.files.deltaFile}"

in_test_run
/--
info: logs: #[skipping 2 modules, for example <d>/pkg/lib/P.ilean: it holds the module Other], delta: #[]
-/
#guard_msgs in
#eval skippedArtifactsInOneLine

/-- An artifact that the maintainer skips, here an old JSON artifact, is logged once. -/
def skippedArtifactLoggedOnce : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    IO.FS.createDirAll l
    IO.FS.writeFile (l / "Old.ilean") "{\"version\": 4, \"module\": \"Old\", \"references\": {}}"
    let m ← startInWorkspace d "ws" #[l]
    m.waitIdle
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    m.sendAndWait (.fullScan (hasRemovalDelay := false))
    IO.println s!"logs: {withShortPaths d (withoutErrors (← m.readLogs))}"

in_test_run
/-- info: logs: #[skipping <d>/pkg/lib/Old.ilean] -/
#guard_msgs in
#eval skippedArtifactLoggedOnce

/-! ## Failures and stops -/

/-- A damaged delta is deleted and built again. -/
def damagedDelta : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `G 11)
    let files ← d.startIndexFiles (← d.createWorkspace "ws")
    IO.FS.writeFile files.deltaFile (String.ofList (List.replicate 4096 'x'))
    let m ← d.startMaintainer files #[l]
    m.waitIdle
    IO.println s!"delta: {← readDeltaModules files.deltaFile}"

in_test_run
/-- info: delta: #[G:11] -/
#guard_msgs in
#eval damagedDelta

/--
A delta that the maintainer cannot open for another reason than damage stays. The maintainer logs
the error and stops without a progress report, which releases the indexer lock for another
maintainer of the delta. Here, a directory is in the place of the delta.
-/
def deltaThatCannotBeOpened : IO Unit :=
  withTestDir fun d => do
    let ws ← d.createWorkspace "ws"
    let files ← d.startIndexFiles ws
    IO.FS.createDirAll files.deltaFile
    let failed ← d.startMaintainer files #[]
    let takeover ← d.startMaintainer (← d.startIndexFiles ws) #[]
    waitUntil "the indexer lock after the failed maintainer"
      takeover.maintainer.indexerLockTaken.isResolved
    check "the failed maintainer took the indexer lock first"
      (← failed.maintainer.indexerLockTaken.isResolved)
    IO.println s!"logs: {withoutErrors (← failed.readLogs)}, progress: {← failed.readProgress}, \
      delta stays: {← files.deltaFile.isDir}"

in_test_run
/-- info: logs: #[the reference index maintainer stopped], progress: #[], delta stays: true -/
#guard_msgs in
#eval deltaThatCannotBeOpened

/--
A maintainer that stops while it waits for the indexer lock never starts its work: once it gets the
lock, it releases it. Here, the test holds the lock until after `stop`, and a directory in place of
the delta would make the task fail.
-/
def stopWhileWaiting : IO Unit :=
  withTestDir fun d => do
    let files ← d.startIndexFiles (← d.createWorkspace "ws")
    IO.FS.createDirAll files.deltaFile
    let lock ← IO.FS.Handle.mk (indexerLockOf files.workspaceSession.stateDir files.key) .append
    lock.lock
    let m ← d.startMaintainer files #[]
    (← m.maintainer.stop).wait
    lock.unlock
    waitUntil "the stopped maintainer releases the indexer lock" lock.tryLock
    lock.unlock
    IO.println s!"took the lock: {← m.maintainer.indexerLockTaken.isResolved}, logs: \
      {← m.readLogs}, progress: {← m.readProgress}"

in_test_run
/-- info: took the lock: false, logs: #[], progress: #[] -/
#guard_msgs in
#eval stopWhileWaiting

/--
`stop` ends the task of a maintainer that holds the indexer lock, which then goes to another
maintainer of the delta.
-/
def stopReleasesLock : IO Unit :=
  withTwoDirs fun t => do
    let m2 ← t.d.startMaintainer (← t.d.startIndexFiles (t.d.path / "ws")) #[t.l1, t.l2]
    (← t.m.maintainer.stop).wait
    waitUntil "the indexer lock after the stop" m2.maintainer.indexerLockTaken.isResolved
    m2.waitIdle
    IO.println s!"delta of the second maintainer: {← readDeltaModules m2.files.deltaFile}"

in_test_run
/-- info: delta of the second maintainer: #[A:1, C:3, S:1] -/
#guard_msgs in
#eval stopReleasesLock

/--
A delta whose damage the open does not find: the maintainer finds it when a write fails, stops and
deletes the delta, and the next start builds it again. Here, the root page of `ref` is damaged,
which the copy of a new artifact writes.
-/
def deltaDamagedLater : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `A 1)
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m1.waitIdle
    (← m1.maintainer.stop).wait
    damageObject m1.files.deltaFile "ref"
    writeArtifact l (definitionIlean `B 2)
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m2.waitIdle
    let logs ← m2.readLogs
    IO.println s!"damage found: {logs.any (·.contains "is damaged; it is deleted")}, delta exists: \
      {← m2.files.deltaFile.pathExists}"
    (← m2.maintainer.stop).wait
    let m3 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m3.waitIdle
    IO.println s!"next start: {← readDeltaModules m3.files.deltaFile}"

in_test_run
/--
info: damage found: true, delta exists: false
next start: #[A:1, B:2]
-/
#guard_msgs in
#eval deltaDamagedLater

/--
Damage that only readers find: the watchdog then sends `checkDelta`, and the maintainer checks the
whole delta, stops and deletes it. Here, the root page of `ref` is damaged, which a start without
new artifacts does not read. A check of a delta without damage changes nothing.
-/
def deltaDamageThatReadersFind : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `A 1)
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m1.waitIdle
    m1.sendAndWait .checkDelta
    IO.println s!"without damage: delta exists: {← m1.files.deltaFile.pathExists}, logs: \
      {← m1.readLogs}"
    (← m1.maintainer.stop).wait
    damageObject m1.files.deltaFile "ref"
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m2.waitIdle
    let isFound (logs : Array String) := logs.any (·.contains "is damaged; it is deleted")
    IO.println s!"after the start: damage found: {isFound (← m2.readLogs)}"
    m2.sendAndWait .checkDelta
    IO.println s!"after a check: damage found: {isFound (← m2.readLogs)}, delta exists: \
      {← m2.files.deltaFile.pathExists}"

in_test_run
/--
info: without damage: delta exists: true, logs: #[]
after the start: damage found: false
after a check: damage found: true, delta exists: false
-/
#guard_msgs in
#eval deltaDamageThatReadersFind

/--
A request for a check of the delta that comes while another watchdog writes the delta: the
maintainer runs the check when it gets the indexer lock. Here, the root page of `ref` is damaged
while the second maintainer waits.
-/
def checkBeforeIndexerLock : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    writeArtifact l (definitionIlean `A 1)
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m1.waitIdle
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m2.sendAndWait .checkDelta
    check "the second maintainer waits" !(← m2.maintainer.indexerLockTaken.isResolved)
    (← m1.maintainer.stop).wait
    damageObject m1.files.deltaFile "ref"
    waitUntil "the check of the second maintainer" do
      return (← m2.readLogs).any (·.contains "is damaged; it is deleted")
    IO.println s!"delta exists: {← m2.files.deltaFile.pathExists}"

in_test_run
/-- info: delta exists: false -/
#guard_msgs in
#eval checkBeforeIndexerLock

/--
A first build that ends because the delta is damaged reports its end, so that the progress in the
editor ends. Here, the first start leaves its first build open, because the copy of its only
artifact waits for the truncated file. Then the root page of `ref` is damaged, which the copy of the
next start writes.
-/
def progressEndsAtDamage : IO Unit :=
  withTestDir fun d => do
    let l := d.path / "pkg" / "lib"
    let artifact := modToFilePath l `A "ilean"
    IO.FS.createDirAll artifact.parent.get!
    IO.FS.writeBinFile artifact ((Ilean.encode (definitionIlean `A 1)).extract 0 20)
    let ws ← d.createWorkspace "ws"
    let m1 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    waitUntil "the scan of the truncated artifact" do return (← m1.readProgress).contains "0/1"
    (← m1.maintainer.stop).wait
    damageObject m1.files.deltaFile "ref"
    writeArtifact l (definitionIlean `A 1)
    let m2 ← d.startMaintainer (← d.startIndexFiles ws) #[l]
    m2.waitIdle
    -- The task of the maintainer reports the end of the progress at its end, after its idle point.
    waitUntil "the end of the progress" do return (← m2.readProgress).back? == some "done"
    IO.println s!"damage found: {(← m2.readLogs).any (·.contains "is damaged")}, progress: \
      {← m2.readProgress}"

in_test_run
/-- info: damage found: true, progress: #[0/1, done] -/
#guard_msgs in
#eval progressEndsAtDamage
