/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Lean.Server.ReferenceIndex.Reader
public import Lean.Server.ReferenceIndex.Layout
public import Lean.Server.Storage.WorkspaceState
public import Lean.Server.Storage.WorkLoop
public import Lean.Server.ReferenceIndex.Artifacts
import Lean.Util.Path
import Std.Data.Iterators.Producers.Range
import Std.Data.Iterators.Combinators.StepSize
import Init.Data.ToString.Macro
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.String.Length
import Init.Data.String.Legacy
import Init.Data.Range
import Init.While

/-!
# Maintenance of the delta

The watchdog of a language server owns an `IndexFiles`: its index directory, its delta, its live
layer and its locks, in the workspace state of `Lean.Server.Storage.WorkspaceSession`.
`IndexFiles.start` creates the live layer in the private directory of the watchdog, and the file
workers write it (`Lean.Server.ReferenceIndex.LiveLayer`).

- In a Lake workspace that the server can write, the index directory is `.lake/lean-index/` in the
  workspace. It holds one delta for each toolchain, and the private directory of each running server
  with its live layer.
- Otherwise, the server uses a temporary delta in a session directory below the cache directory of
  the user (`lean/lean-index/session-<id>/`), and deletes it at exit.

There is one delta for each toolchain (`deltaKey`). The core modules of each toolchain are in its
own library directory, with the same names as in other toolchains but other content. A delta holds
each module name once and has precedence over the base files, so it can only hold the core modules
of one toolchain. It holds them for a development build of Lean that has no base file for core:
the install of a toolchain writes one, and a development build gets one only from a run of its test
suite. The library directories of the workspace and of its dependencies need no key, because all
servers of the workspace use the same ones.

Also, the data of the delta depends on the code of the toolchain that writes it, not only on the
schema that the format version covers. A new delta after a toolchain update costs little, because
Lake then builds all artifacts of the workspace again.

Each watchdog holds the users lock of the delta of its toolchain. A watchdog deletes the delta of
another toolchain when no watchdog holds its users lock. The lock `indexer-<key>.lock` is held by
the one watchdog that writes the delta; the other watchdogs only read it and wait for the lock in a
dedicated thread.

The `Maintainer` is a work loop (`Lean.Server.Storage.WorkLoop`) over the modules of the search
path. Its queue holds the modules whose files changed, and one function brings the index up to date
with a module (`Maintainer.reconcile`). What the delta holds for a module depends only on the files
that exist:

- The artifact of a module that counts is the one in the first library directory of the search path
  that has one. This rule and the other rules that depend on the search path are in `LibraryDirs`
  (`Lean.Server.ReferenceIndex.Artifacts`).
- The delta holds the content of this artifact, unless readers get the same content from the base
  file of its library directory.
- The delta does not hold a module without an artifact. Readers get such a module from a base file
  that holds it.

The maintainer only decides which modules to queue. File-watcher events name the modules of
artifacts. A full stat scan, at the start and on request, compares all artifacts with their records
in the delta (`RecordStatements`) and queues the modules that differ. A change of the search path
or of a base file queues all modules, because it can change what the delta must hold for each of
them.

Lake deletes each artifact before it builds its module again. So after an event, the maintainer
removes the data of a module whose artifact is gone only once no artifact event came for some time
(`Maintainer.Config.removalDelayMs`). A full scan after the start waits in the same way, because a
build can run at its time. The full scan at the start removes the data at once.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Server.Storage System

/-- The files and locks of the reference index of one watchdog. -/
public structure IndexFiles where
  /--
  The state directories of the watchdog that owns these index files: `.lake/lean-index/` of its
  workspace, the directory of this workspace in the local root, or the session directory of a
  temporary delta, each with the private directory of the watchdog.
  -/
  workspaceSession : WorkspaceSession
  /--
  The key of the delta of the reference index for the toolchain of the watchdog that owns these
  index files (`deltaKey`).
  -/
  key : String
  /--
  The path of the delta of the reference index for the toolchain of the watchdog that owns these
  index files.
  -/
  deltaFile : FilePath
  /--
  The path of the live layer of the reference index of the watchdog that owns these index files, in
  the private directory of this watchdog.
  -/
  liveFile : FilePath

/--
Sets up the index files of a watchdog that runs in `cwd` with the toolchain at `sysroot`. Creates
the private directory of this watchdog with its live layer, and deletes the files of crashed
sessions and of the toolchains that no server uses. `sessionsRoot?` overrides the local root, in
which a session lives that cannot be in its workspace (`WorkspaceStateConfig.sessionsRoot?`), for
tests.
-/
public def IndexFiles.start (cwd sysroot : FilePath) (sessionsRoot? : Option FilePath)
    : IO IndexFiles := do
  let key := deltaKey sysroot
  let ws ← WorkspaceSession.start cwd { dirName := indexDirName, key, sessionsRoot? }
  if ws.workspaceRoot?.isSome then
    -- Deletes the files of the keys that no server uses: the deltas of other toolchains, with
    -- their locks. Best effort: a file that cannot be deleted, for example an open one on Windows,
    -- goes at a later start, and so does the whole cleanup without `state.lock`.
    discard <| ws.withStateLock? do
      for entry in ← ws.stateDir.readDir do
        let name := entry.fileName
        try
          if let some other := keyOfDeltaFile? name then
            -- Each file of a delta deletes all of it, because the database must go before its WAL
            -- (`removeDatabase`).
            if ← ws.checkIsUnusedKey other then
              removeDatabase (deltaFileOfKey ws.stateDir other)
          else if let some other := keyOfIndexerLock? name <|> keyOfUsersLock? name then
            if ← ws.checkIsUnusedKey other then
              removeFileIfExists entry.path
        catch _ =>
          pure ()
  let liveFile := liveFileIn ws.privateDir
  let db ← Connection.open liveFile
  configureMutable db .live (cacheKiB := 512)
  createSchema db .live
  db.close
  return { workspaceSession := ws, key, deltaFile := deltaFileOfKey ws.stateDir key, liveFile }

/--
Releases the locks of `s`, after which other servers can delete its delta when they start,
and deletes its private directory, and the session directory of a temporary delta.
-/
public def IndexFiles.stop (s : IndexFiles) : BaseIO Unit := s.workspaceSession.stop

/-- Progress of the first build of the delta. -/
public structure Maintainer.FirstBuildProgress where
  /--
  The number of modules that the first build of the delta of the reference index is done with.
  -/
  done : Nat
  /--
  The number of modules that the first build of the delta of the reference index handles in total,
  as far as the maintainer knows them so far.
  -/
  total : Nat

/-- Commands for the maintainer task. -/
public inductive Maintainer.Command where
  /--
  File-watcher events for the module artifacts (`.ilean` files) at `paths`. The maintainer of the
  delta then brings the reference index up to date with their modules. It ignores paths outside the
  library directories that it knows.
  -/
  | artifactsChanged (paths : Array FilePath)
  /--
  File-watcher events for the base files of the reference index at `paths`. The maintainer of the
  delta then checks the base files of all library directories of its search path.
  -/
  | baseFilesChanged (paths : Array FilePath)
  /--
  Lets the maintainer of the delta bring the reference index up to date with `modules` before the
  other modules in its work queue, for example with the modules of the open files.
  -/
  | prioritize (modules : Array Name)
  /--
  Runs a full scan: the maintainer of the delta compares all module artifacts of its search path
  with its records in the delta. The maintainer also runs a full scan when it starts. The watchdog
  sends this command once the file watchers of the client are active, because the scan at the start
  can miss the changes before that.

  With `hasRemovalDelay`, the maintainer removes the data of a module whose artifact is gone only
  after `Maintainer.Config.removalDelayMs` milliseconds without a
  `Maintainer.Command.artifactsChanged`, and only if the artifact is still gone then: a build can
  run at the time of the scan. Without it, the maintainer removes the data at once.
  -/
  | fullScan (hasRemovalDelay : Bool)
  /--
  Checks the whole delta of the reference index, in which a reader found damage. If the delta is
  damaged, the maintainer deletes it and stops (`Maintainer.stopIfDeltaDamaged`). Only the first
  check of a maintainer task runs, because a check reads the whole delta.
  -/
  | checkDelta
  /--
  Removes the data of the modules whose artifacts are gone from the delta of the reference index, if
  no `Maintainer.Command.artifactsChanged` came for `Maintainer.Config.removalDelayMs` milliseconds.
  The maintainer sends this command to itself.
  -/
  | removeGoneArtifacts
deriving Inhabited

/-- Configuration of the maintainer. -/
public structure Maintainer.Config where
  /-- The index files of the watchdog that runs the maintainer of the delta. -/
  indexFiles : IndexFiles
  /--
  Logs a message of the maintainer of the delta: artifacts or a base file that the maintainer skips,
  or an error.
  -/
  log : String → IO Unit
  /--
  Called by the maintainer when the first build of the delta progresses, and with `none` when the
  first build ends.
  -/
  onFirstBuildProgress : Option Maintainer.FirstBuildProgress → IO Unit
  /--
  The number of modules that the maintainer handles in one write transaction of the delta. Only
  tests change it.
  -/
  batchSize : Nat := 200
  /--
  The shortest time in milliseconds between two full scans of `Maintainer.scanPeriodically`. Only
  tests change it.
  -/
  minScanPeriodMs : Nat := 30000
  /--
  The time in milliseconds without file-watcher events for module artifacts after which the
  maintainer removes the data of a module from the delta if such an event reported its artifact as
  deleted, or if a full scan with a removal delay found it gone. Lake deletes each artifact before
  it builds its module again, so during a build, the data of a module stays until the new artifact
  replaces it. With 0, the maintainer removes the data at once.
  -/
  removalDelayMs : Nat := 30000
  /--
  The time in milliseconds before the maintainer tries again to bring the reference index up to date
  with a module, after an attempt that did not finish, for example because a writer has not finished
  the artifact of the module. Only tests change it.
  -/
  retryDelayMs : UInt32 := 200
  /--
  Runs at the end of each write transaction of the maintainer of the delta, before the commit of the
  transaction. Only tests change it, to make a transaction fail.
  -/
  beforeCommit : IO Unit := pure ()

/--
The maintainer of the delta. Its task writes the delta while the watchdog of this maintainer holds
the indexer lock.
-/
public structure Maintainer where
  /-- The configuration that the maintainer of the delta started with. -/
  config : Maintainer.Config
  /--
  The library directories of the search path of the maintainer of the delta, each once, in
  search-path order. The maintainer and the readers of its layers use only these directories.
  -/
  libDirs : Array FilePath
  /--
  The work loop of the maintainer task, which takes the commands for the maintainer of the delta.
  -/
  loop : WorkLoop Maintainer.Command
  /--
  The file of the indexer lock of the delta. The watchdog of the maintainer holds the lock from the
  time when `Maintainer.indexerLockTaken` resolves until the maintainer task ends.
  -/
  indexerLock : IO.FS.Handle
  /--
  Resolved once the watchdog of the maintainer holds the indexer lock of the delta and the work loop
  of the maintainer starts.
  -/
  indexerLockTaken : IO.Promise Unit
  /-- Resolved by `Maintainer.stop`, when the watchdog of the maintainer shuts down. -/
  stopRequested : IO.Promise Unit
  /--
  Resolved by the first `Maintainer.Command.checkDelta` that the maintainer gets. The maintainer
  task then checks the delta when it starts, also if its work loop dropped the command.
  -/
  deltaCheckRequested : IO.Promise Unit
  /-- Resolved when the maintainer task ended and released the indexer lock of the delta. -/
  taskEnded : IO.Promise Unit
  /-- Whether the task of `Maintainer.scanPeriodically` started. -/
  isScanningPeriodically : IO.Ref Bool

/-- Why an attempt of the maintainer to bring the index up to date with a module did not finish. -/
inductive Problem where
  /--
  The attempt of the maintainer to bring the index up to date with a module did not finish because
  the maintainer cannot read all of `artifact`, the artifact of this module: a writer has not
  finished the artifact, or the read failed with the error `readError?`.
  -/
  | notReady (artifact : ResolvedArtifact) (readError? : Option String)
  /--
  The attempt of the maintainer to bring the index up to date with a module failed with the error
  `message`, which is no error of a read of the artifact of this module.
  -/
  | error (message : String)

/-- A module in the work queue of the maintainer, which brings the index up to date with it. -/
structure ModuleItem where
  /--
  The module that the maintainer brings the index up to date with when it takes this item from its
  work queue.
  -/
  module : Name
  /--
  Whether the maintainer waits for a quiet time (`Maintainer.Config.removalDelayMs`) before it
  removes the data of the module of this queue item (`ModuleItem.module`) from the delta, in case
  the artifact of the module is gone. Without a delay, the maintainer removes the data in the same
  step in which it finds that the artifact is gone.
  -/
  hasRemovalDelay : Bool
  /--
  Why the last attempt of the maintainer to bring the index up to date with the module of this queue
  item (`ModuleItem.module`) did not finish. `none` before the first attempt.
  -/
  problem? : Option Problem := none

/-- A connection to a base file, for the content hashes of its modules. -/
structure BaseConn where
  /-- A read-only connection of the maintainer to a base file of the reference index. -/
  db : Connection
  /--
  The statements that read the content hashes of modules from a base file of the reference index, on
  the connection `BaseConn.db`.
  -/
  hashes : HashStatements

/-- The base file of a library directory, as the maintainer task last found it. -/
structure BaseFile where
  /--
  The stat of the base file of a library directory when the maintainer task opened this base file.
  `none` if the library directory had no base file.
  -/
  stat? : Option FileStat := none
  /--
  The connection of the maintainer task to the base file of a library directory. `none` if the
  library directory has no base file, or if the maintainer cannot use its base file, for example a
  damaged one.
  -/
  conn? : Option BaseConn := none
  /--
  Whether the maintainer task could not read the stat of the base file of a library directory. Such
  a base file counts as missing.
  -/
  isUnreadable : Bool := false

/--
The base files of the library directories of the search path, as the maintainer task last found
them.
-/
structure BaseFiles where
  /-- The base file of each library directory of the search path, in search-path order. -/
  files : Array BaseFile
  /--
  The number of changes of `BaseFiles.files` so far, that is, of the base files of the search path
  as the maintainer task sees them. What the delta must hold for a module depends on these base
  files. So the maintainer task compares this number with the one for which it last queued all
  modules (`LoopState.queuedGeneration?`), and queues all modules again when the two differ.
  -/
  generation : Nat := 0

/--
One line of the skip log of the maintainer: the modules and artifacts that the maintainer skipped
for the same reason, for example the artifacts with another format version.
-/
structure SkipLogEntry where
  /--
  The number of modules and artifacts that the maintainer skipped for one and the same reason, for
  example the artifacts with another format version. The log shows this number in its one line for
  them.
  -/
  count : Nat
  /--
  The first module or artifact that the maintainer skipped for one and the same reason: the path of
  an artifact, or a description of a module. The log shows it as an example in its one line for
  all modules and artifacts that the maintainer skipped for this reason.
  -/
  firstSubject : String

/--
What the maintainer task uses besides the state of its work loop: the delta with its indexer, and
what the task knows about the files around it. The work loop does not undo changes of these values
when a handler fails. Not for concurrent use: only this task uses it.
-/
structure LoopEnv where
  /-- The indexer of the delta, with which the maintainer task writes the modules of the delta. -/
  ix : Indexer
  /-- The statements that read the content hashes of the modules that the delta holds. -/
  deltaHashes : HashStatements
  /--
  The statements for the records of the maintainer in the delta: the library directories, the module
  artifacts in them, and the base state.
  -/
  records : RecordStatements
  /--
  Runs at the end of each write transaction of the maintainer of the delta, before the commit of the
  transaction (`Maintainer.Config.beforeCommit`).
  -/
  beforeCommit : IO Unit
  /--
  The base files of the library directories of the search path, as the maintainer task last found
  them.
  -/
  baseFiles : IO.Ref BaseFiles
  /--
  The module artifacts that the maintainer task cannot index (`Maintainer.skipArtifact`), by path,
  each with its stat at that time. The task leaves such an artifact alone until its stat changes.
  -/
  skippedArtifacts : IO.Ref (Std.HashMap FilePath FileStat)
  /--
  The skip log of the maintainer: the modules and artifacts that the maintainer skipped and that
  the log does not show yet (`Maintainer.addToSkipLog`), grouped by the reason why the maintainer
  skipped them. Each key is such a reason, as the log shows it.
  -/
  skipLog : IO.Ref (Std.TreeMap String SkipLogEntry)
  /--
  The errors of write transactions of the maintainer of the delta that the log shows since the last
  idle point of the work loop of the maintainer. The log shows each of these errors once.
  -/
  loggedErrors : IO.Ref (Std.HashSet String)
  /--
  Whether a task waits to send `Maintainer.Command.removeGoneArtifacts` to the maintainer of the
  delta.
  -/
  isRemovalTimerSet : IO.Ref Bool
  /--
  Whether a check of the whole delta for damage failed with an error that is no sign of damage, for
  example an I/O error (`Maintainer.stopIfDeltaDamaged`). The maintainer task then does not check
  the delta again, so that it logs this error once and does not read the whole delta after each
  further error.
  -/
  hasUndecidedDeltaCheck : IO.Ref Bool

/-- The state of the maintainer task, which its work loop passes on. -/
structure LoopState where
  /--
  The library directories that the delta knows, with their ids in the delta: those of the search
  path of the maintainer, and those outside the search path that have artifact records in the
  delta.
  -/
  libDirs : LibraryDirs
  /--
  The progress of the first build of the delta, while the first build runs. `none` once the delta
  has its lookup indexes.
  -/
  firstBuildProgress? : Option Maintainer.FirstBuildProgress
  /--
  Whether a full scan of the maintainer reached its end since the maintainer task started. Only then
  can the first build of the delta end: before the end of a full scan, the delta can lack whole
  library directories.
  -/
  hasFullScan : Bool := false
  /--
  Whether the maintainer task checked the whole delta for damage (`Maintainer.Command.checkDelta`).
  -/
  hasCheckedDelta : Bool := false
  /--
  The generation of the base files of the search path (`BaseFiles.generation`) for which the
  maintainer task queued all modules. `none` before the task compared the base files with the base
  state that the delta stores.
  -/
  queuedGeneration? : Option Nat := none
  /--
  Whether the delta stores the base state of the current base files of the search path
  (`RecordStatements.writeBaseState`). It does once the maintainer task got to all modules that the
  last change of these base files queued.
  -/
  isBaseStateStored : Bool := false
  /--
  Whether the maintainer task dropped a module after errors since it last queued all modules. The
  delta then does not store the base state, because a stored base state says that all artifact
  records of the delta are up to date.
  -/
  hasFailedModule : Bool := false
  /--
  The modules whose artifact is gone, and whose data the maintainer removes from the delta only
  after a quiet time (`Maintainer.Config.removalDelayMs`).
  -/
  pendingRemovedModules : Std.TreeSet Name Name.quickCmp := {}
  /--
  The time of the last `Maintainer.Command.artifactsChanged` that the maintainer got, as
  `IO.monoMsNow` gives it.
  -/
  lastArtifactEventMs : Nat := 0

/-- The monad of the maintainer task. -/
abbrev LoopM := WorkLoop.M ModuleItem LoopState

/-- The monad of the maintainer task in a write transaction of the delta. -/
abbrev BatchM := Indexer.BatchT LoopM

/-- Runs `act` in one write transaction of the delta. -/
def LoopEnv.withBatch {Result : Type} (env : LoopEnv) (act : BatchM Result) : LoopM Result :=
  env.ix.withBatch do
    let result ← act
    env.beforeCommit
    return result

namespace Maintainer

/--
The layers of the reference index for a reader, in order of precedence: the live layer, the delta,
and the base file of each library directory of the maintainer `m`. The list does not depend on the
files that exist: a reader skips base files that are missing or that it cannot use. The delta has
precedence over the base files, so a reader can use a new base file before the maintainer removes
the modules that this base file holds from the delta.
-/
public def layers (m : Maintainer) : Array LayerSpec :=
  #[
    { kind := .live, path := m.config.indexFiles.liveFile },
    { kind := .delta, path := m.config.indexFiles.deltaFile }
  ] ++ m.libDirs.map ({ kind := .base, path := baseFileOf · })

/--
A task that finishes when the maintainer is idle after all earlier commands: no scan, no queued
work and no first build. The removal of the data of deleted artifacts can still wait for its quiet
time (`Maintainer.Config.removalDelayMs`). If another watchdog writes the delta, the task finishes
at once.
-/
public def whenIdle (m : Maintainer) : BaseIO (ServerTask Unit) := m.loop.whenIdle

/--
Sends the command `c` to the maintainer task. While another watchdog writes the delta, the task
drops all commands except `Maintainer.Command.checkDelta`, which it handles when it starts.
-/
public def send (m : Maintainer) (c : Command) : BaseIO Unit := do
  if c matches .checkDelta then
    m.deltaCheckRequested.resolve ()
  m.loop.send c

/--
Tells the maintainer that the watchdog shuts down and deletes its files: from now on, the maintainer
logs nothing and reports no progress, and its task ends after the command or the batch that it
handles. Returns a task that finishes when the maintainer task has ended and released the indexer
lock.
-/
public def stop (m : Maintainer) : BaseIO (ServerTask Unit) := do
  m.stopRequested.resolve ()
  m.loop.stop
  return .mk (m.taskEnded.resultD ())

/-- The longest time in milliseconds between two full scans of `Maintainer.scanPeriodically`. -/
def maxScanPeriodMs : Nat := 600000

/--
Starts a task that sends `Maintainer.Command.fullScan` to the maintainer again and again, for a
client that reports no changes of files: without file-watcher events, only a full scan finds them.
After each scan, the task waits 20 times as long as the scan took, at least
`Maintainer.Config.minScanPeriodMs` and at most 10 minutes. The duration of a scan includes the
indexing that it starts. Before each scan, the task runs `beforeScan`, for example to clear caches
that file-watcher events clear otherwise. Only the first call starts the task. The task ends after
`Maintainer.stop`, and when the maintainer task ends.
-/
public def scanPeriodically (m : Maintainer) (beforeScan : BaseIO Unit) : BaseIO Unit := do
  if ← m.isScanningPeriodically.swap true then
    return
  discard <| ServerTask.BaseIO.asTask do
    while !(← hasEnded m) do
      let start ← IO.monoMsNow
      beforeScan
      m.send (.fullScan (hasRemovalDelay := true))
      -- Finishes after the scan, or at once while another watchdog writes the delta.
      (← m.whenIdle).wait
      let durationMs := (← IO.monoMsNow) - start
      IO.sleep (min maxScanPeriodMs (max m.config.minScanPeriodMs (20 * durationMs))).toUInt32
where
  hasEnded (m : Maintainer) : BaseIO Bool := do
    if ← m.stopRequested.isResolved then
      return true
    m.taskEnded.isResolved

/-! ## Delta -/

/--
Opens the delta at `path`, and creates it if it is missing. A damaged delta (`isCorruptionError`)
or one of another format is deleted and created again. Other errors, for example an I/O error or a
lack of file handles, are thrown.
-/
def openDelta (path : FilePath) : IO Connection := do
  let db? ←
    try
      openIfCurrentFormat? path
    catch e =>
      if ! isCorruptionError e then
        throw e
      pure none
  if let some db := db? then
    return db
  removeDatabase path
  let some db ← openIfCurrentFormat? path
    | throw <| .userError s!"cannot create the delta {path}"
  return db
where
  /--
  Opens the delta at `path`, and creates it if it is missing. `none` for a delta of another format.
  -/
  openIfCurrentFormat? (path : FilePath) : IO (Option Connection) := do
    let db ← Connection.open path
    configureMutable db .delta (cacheKiB := 512)
    if !(← checkHasSchema db) then
      createSchema db .delta
      return some db
    if ← checkHasCurrentFormat db then
      return some db
    db.close
    return none

/-- Opens the delta of the maintainer task. -/
def openEnv (m : Maintainer) : IO LoopEnv := do
  let db ← openDelta m.config.indexFiles.deltaFile
  let ix ← Indexer.new db .delta
  return {
    ix
    deltaHashes := ← HashStatements.new db
    records := ← RecordStatements.new db ix.statements.names
    beforeCommit := m.config.beforeCommit
    baseFiles := ← IO.mkRef { files := .replicate m.libDirs.size {} }
    skippedArtifacts := ← IO.mkRef {}
    skipLog := ← IO.mkRef {}
    loggedErrors := ← IO.mkRef {}
    isRemovalTimerSet := ← IO.mkRef false
    hasUndecidedDeltaCheck := ← IO.mkRef false
  }

/--
The initial state of the maintainer task: the library directories that the delta of `env` knows,
with a new `library_dir` row for each library directory of the search path of `m` that has none
yet. If the delta has no lookup indexes, its first build is not finished, and the state counts its
progress.
-/
def initialState (m : Maintainer) (env : LoopEnv) : IO LoopState := do
  let root? := m.config.indexFiles.workspaceSession.workspaceRoot?
  return {
    libDirs := ← env.ix.db.withImmediateTransaction (LibraryDirs.read env.records root? m.libDirs)
    firstBuildProgress? :=
      if ← checkHasLookupIndexes env.ix.db then none else some { done := 0, total := 0 }
  }

/--
Checks the whole delta with `PRAGMA quick_check`. If it is damaged, deletes it and stops the
maintainer: the next start of a watchdog builds the delta again. Returns whether it is damaged. The
check itself can fail with an error that is no sign of damage, for example an I/O error. The
maintainer then logs this error once and keeps the delta, and its task does not check the delta
again.
-/
def stopIfDeltaDamaged (m : Maintainer) (env : LoopEnv) : IO Bool := do
  if ← env.hasUndecidedDeltaCheck.get then
    return false
  if !(← checkIsDamaged m env) then
    return false
  let delta := m.config.indexFiles.deltaFile
  try
    removeDatabase delta
    m.config.log s!"reference index: the delta {delta} is damaged; it is deleted, and the next \
      start of the server builds it again"
  catch e =>
    m.config.log s!"reference index: the delta {delta} is damaged, and it cannot be deleted: {e}"
  m.loop.stop
  return true
where
  /--
  Reads the whole delta of the maintainer `m` with `PRAGMA quick_check`. Returns whether the delta
  is damaged. If the check fails with an error that is no corruption error, for example an I/O
  error, it logs this error, sets `LoopEnv.hasUndecidedDeltaCheck` and returns `false`: such an
  error can pass, and a delete of the delta costs a new build of the delta.
  -/
  checkIsDamaged (m : Maintainer) (env : LoopEnv) : IO Bool := do
    try
      let st ← env.ix.db.prepare "PRAGMA quick_check"
      pure ((← st.firstRow? #[] (·.columnText 0)) != some "ok")
    catch e =>
      if isCorruptionError e then
        pure true
      else
        env.hasUndecidedDeltaCheck.set true
        m.config.log s!"reference index: cannot check the delta \
          {m.config.indexFiles.deltaFile} for damage, so it stays, and this server does not \
          check it again: {e}"
        pure false

/--
Logs the error `e` of the maintainer task with `msg`, and stops the maintainer if the error comes
from a damaged delta (`Maintainer.stopIfDeltaDamaged`). Only a corruption error makes the
maintainer check the whole delta. After other errors, the maintainer goes on.
-/
def logAndStopIfDeltaDamaged (m : Maintainer) (env : LoopEnv) (msg : String) (e : IO.Error)
    : IO Unit := do
  m.config.log s!"{msg}: {e}"
  if isCorruptionError e then
    discard <| stopIfDeltaDamaged m env

/--
Runs `act` and logs its error (`Maintainer.logAndStopIfDeltaDamaged`), so that a failed scan or
cleanup ends the task of the maintainer only if the delta is damaged. An `act` that fails changes
neither the state of the maintainer task nor the work queue.
-/
def withLoggedErrors (m : Maintainer) (env : LoopEnv) (act : LoopM Unit) : LoopM Unit := do
  try
    act
  catch e =>
    logAndStopIfDeltaDamaged m env "reference index" e

/-! ## Skip log -/

/--
Adds to the skip log of the maintainer that the maintainer skips `subject`, for example the path of
an artifact, for `reason`. The log shows the skip log at the next idle point of the work loop of
the maintainer (`Maintainer.writeSkipLog`).
-/
def addToSkipLog (env : LoopEnv) (subject reason : String) : BaseIO Unit :=
  env.skipLog.modify fun entries =>
    entries.alter reason fun
      | some entry => some { entry with count := entry.count + 1 }
      | none => some { count := 1, firstSubject := subject }

/--
Logs the skip log of the maintainer (`Maintainer.addToSkipLog`) and empties it. All modules and
artifacts that the maintainer skipped for the same reason give one line.
-/
def writeSkipLog (m : Maintainer) (env : LoopEnv) : IO Unit := do
  for (reason, entry) in ← env.skipLog.swap {} do
    if entry.count == 1 then
      m.config.log s!"skipping {entry.firstSubject}: {reason}"
    else
      m.config.log s!"skipping {entry.count} modules, for example {entry.firstSubject}: {reason}"

/-! ## Skipped artifacts -/

/--
Skips `artifact`, which the maintainer cannot index for `reason`: the maintainer leaves `artifact`
alone until the stat of `artifact` changes. Adds `artifact` to the skip log of the maintainer
(`Maintainer.addToSkipLog`), unless the maintainer already skipped it with the same stat.
-/
def skipArtifact (env : LoopEnv) (artifact : ResolvedArtifact) (reason : String) : BaseIO Unit := do
  if (← env.skippedArtifacts.get)[artifact.path]? == some artifact.stat then
    return
  env.skippedArtifacts.modify (·.insert artifact.path artifact.stat)
  addToSkipLog env artifact.path.toString reason

/-! ## Work queue -/

def reportFirstBuildProgress (m : Maintainer) : LoopM Unit := do
  if let some progress := (← get).firstBuildProgress? then
    m.config.onFirstBuildProgress (some progress)

/--
Counts `n` more modules of the first build of the delta as done, and reports the progress of the
first build if it changed.
-/
def countDone (m : Maintainer) (n : Nat) : LoopM Unit := do
  if n == 0 then
    return
  modify fun st => {
    st with
    firstBuildProgress? := st.firstBuildProgress?.map fun p => { p with done := p.done + n }
  }
  reportFirstBuildProgress m

/--
Adds `module` to the work queue of the maintainer. With `hasRemovalDelay`, the maintainer waits for
a quiet time before it removes the data of `module` from the delta, in case the artifact of
`module` is gone (`ModuleItem.hasRemovalDelay`). If the work queue has an item of `module` without
this delay, the new item has none either.
-/
def enqueue (module : Name) (hasRemovalDelay : Bool) : LoopM Unit := do
  let key := module.toString
  let queue ← getThe (WorkQueue ModuleItem)
  let hasRemovalDelay :=
    match queue.ready[key]? <|> queue.retries[key]? with
    | some queued => hasRemovalDelay && queued.item.hasRemovalDelay
    | none => hasRemovalDelay
  if !(← WorkLoop.addItem key { module, hasRemovalDelay }) then
    return
  modify fun st => {
    st with
    firstBuildProgress? := st.firstBuildProgress?.map fun p => { p with total := p.total + 1 }
  }

/-! ## Base files -/

/-- The number of attempts of the maintainer to open a base file (`Maintainer.openBaseConn?`). -/
def baseOpenAttempts : Nat := 5

/--
Opens the base file `base` if it is valid. For a base file that is damaged or has another format,
it logs the error and returns `none`. An open can also fail for a reason outside the base file, for
example a lack of file handles. The maintainer then tries again, up to `baseOpenAttempts` times and
200 milliseconds apart, before it logs the error and returns `none`. A base file without a
connection counts as missing until its stat changes, so all its modules go into the delta.
-/
def openBaseConn? (m : Maintainer) (base : FilePath) : IO (Option BaseConn) := do
  for attempt in 0...baseOpenAttempts do
    match ← (openOnce base).toBaseIO with
    | .ok conn => return some conn
    | .error e =>
      if isLastingDamageError e || attempt + 1 == baseOpenAttempts then
        m.config.log s!"ignoring the reference index {base}: {e}"
        return none
    IO.sleep 200
  return none
where
  openOnce (base : FilePath) : IO BaseConn := do
    let db ← openBase base
    return { db, hashes := ← HashStatements.new db }

/--
Opens the base files of the search path that changed since the maintainer task last opened them.
Each change gives `env.baseFiles` a new generation. A base file whose stat the task cannot read
counts as missing, and the task logs this once.
-/
def refreshBaseFiles (m : Maintainer) (env : LoopEnv) : IO Unit := do
  for dir in m.libDirs, dirIndex in 0...m.libDirs.size do
    let base := baseFileOf dir
    let baseFiles ← env.baseFiles.get
    let old := baseFiles.files[dirIndex]?.getD {}
    let read ← (FileStat.read? base).toBaseIO
    let stat? := read.toOption.join
    let isUnreadable := !read.isOk
    if let .error e := read then
      if !old.isUnreadable then
        m.config.log s!"reference index: cannot check the base file of a library directory: {e}"
    if old.stat? == stat? && old.isUnreadable == isUnreadable then
      continue
    if let some conn := old.conn? then
      conn.db.close
    let conn? ← if stat?.isSome then openBaseConn? m base else pure none
    env.baseFiles.set {
      files := baseFiles.files.setIfInBounds dirIndex { stat?, conn?, isUnreadable }
      generation := baseFiles.generation + 1
    }

/--
The base state of `baseFiles`, as the delta stores it: the library directories of the search path
in order, each with the stat of its base file and whether the maintainer can use it.
-/
def baseStateOf (libDirs : LibraryDirs) (baseFiles : BaseFiles) : String := Id.run do
  let mut parts := #[]
  for dir in libDirs.onSearchPath, file in baseFiles.files do
    let stat :=
      match file.stat? with
      | some s => s!"{s.fileId}.{s.modified.sec}.{s.modified.nsec}.{s.size}"
      | none => "-"
    parts := parts.push s!"{dir.id.value}:{stat}:{file.conn?.isSome}"
  return ";".intercalate parts.toList

/-- The modules that the delta holds or has a record for. -/
def readKnownModules (env : LoopEnv) : IO (Array Name) := do
  let mut modules : Std.TreeSet Name Name.quickCmp := {}
  modules := modules.insertMany (← env.deltaHashes.readModuleNames)
  for dir in ← env.records.readLibraryDirs do
    modules := modules.insertMany ((← env.records.readRecords dir.id).map (·.module))
  return modules.toArray

/--
Queues all modules if the base files of the search path changed since the maintainer task last
queued all of them, or if the delta is up to date with another base state. What the delta must hold
for a module depends on the search path and on its base files, so each of their changes can make
any record of the delta stale.
-/
def queueAllAfterBaseFileChange (env : LoopEnv) : LoopM Unit := do
  let baseFiles ← env.baseFiles.get
  let st ← get
  if st.queuedGeneration? == some baseFiles.generation then
    return
  if st.queuedGeneration?.isNone then
    if (← env.records.readBaseState) == baseStateOf st.libDirs baseFiles then
      modify fun st => {
        st with
        queuedGeneration? := some baseFiles.generation
        isBaseStateStored := true
      }
      return
  -- First, so that the delta never names a base state that its records are not up to date with,
  -- also not if this task ends before it gets to all modules.
  env.ix.db.withImmediateTransaction (env.records.writeBaseState "")
  for module in ← readKnownModules env do
    enqueue module (hasRemovalDelay := true)
  modify fun st => {
    st with
    queuedGeneration? := some baseFiles.generation
    isBaseStateStored := false
    hasFailedModule := false
  }

/--
Opens the base files of the search path that changed, and queues all modules after a change of
these base files.
-/
def syncBaseFiles (m : Maintainer) (env : LoopEnv) : LoopM Unit := do
  refreshBaseFiles m env
  queueAllAfterBaseFileChange env

/--
Stores the base state of the base files of the search path in the delta once the maintainer task
got to all modules that a change of these base files queued. The next maintainer task of the delta
then trusts the records of the delta.
-/
def storeBaseState (env : LoopEnv) : LoopM Unit := do
  let st ← get
  if st.isBaseStateStored || st.hasFailedModule then
    return
  let baseFiles ← env.baseFiles.get
  if st.queuedGeneration? != some baseFiles.generation then
    return
  env.ix.db.withImmediateTransaction do
    env.records.writeBaseState (baseStateOf st.libDirs baseFiles)
  modify fun st => { st with isBaseStateStored := true }

/-- What a base file of the search path stores for a module. -/
structure BaseFileContent where
  /-- The index on the search path of a library directory whose base file holds a module. -/
  dirIndex : Nat
  /--
  What the base file of the library directory `BaseFileContent.dirIndex` stores for a module that it
  holds.
  -/
  stored : StoredHash

/--
What the first base file on the search path that holds `module` stores for it. Readers take a
module that the delta does not hold from this base file. A base file that turns out to be damaged
counts as missing until its stat changes, as it does for readers.
-/
def readFirstBaseFileContaining? (m : Maintainer) (env : LoopEnv) (module : Name)
    : IO (Option BaseFileContent) := do
  let files := (← env.baseFiles.get).files
  for file in files, dirIndex in 0...files.size do
    let some conn := file.conn?
      | continue
    let stored ←
      try
        conn.hashes.readHash module
      catch e =>
        -- An I/O error can pass, so the attempt for the module fails and comes again.
        if ! isLastingDamageError e then
          throw e
        m.config.log s!"reference index: ignoring a damaged base file until it changes: {e}"
        conn.db.close
        -- The new generation queues all modules again: some of them used the base file.
        env.baseFiles.modify fun baseFiles => {
          files := baseFiles.files.modify dirIndex ({ · with conn? := none })
          generation := baseFiles.generation + 1
        }
        pure .absent
    if stored != .absent then
      return some { dirIndex, stored }
  return none

/-! ## Modules -/

/--
The longest time in milliseconds that the task of `scheduleRemoval` sleeps before it tests again
whether the maintainer got a stop request (`Maintainer.stop`).
-/
def removalTimerStepMs : Nat := 200

/--
Sends `Maintainer.Command.removeGoneArtifacts` to the maintainer after `delayMs` milliseconds,
unless a task already waits to send it. The task ends earlier and sends nothing when the maintainer
gets a stop request (`Maintainer.stop`).
-/
def scheduleRemoval (m : Maintainer) (env : LoopEnv) (delayMs : Nat) : BaseIO Unit := do
  if ← env.isRemovalTimerSet.swap true then
    return
  discard <| ServerTask.BaseIO.asTask do
    -- In steps: a process that waits for its tasks at exit must not wait for the whole delay.
    let mut remainingMs := delayMs
    while remainingMs > 0 do
      if ← m.stopRequested.isResolved then
        return
      let stepMs := min remainingMs removalTimerStepMs
      IO.sleep stepMs.toUInt32
      remainingMs := remainingMs - stepMs
    m.loop.send .removeGoneArtifacts

/--
Removes `module` from the index of the search path: `module` has no artifact that the maintainer
can index. Deletes the artifact records of `module` that `resolution` does not keep. The data of
`module` stays in the delta while a library directory outside the search path has an artifact of
`module` (`ModuleResolution.outsideRecords`): the search path of another watchdog of the delta can
have this directory.
-/
def removeModule (env : LoopEnv) (module : Name) (resolution : ModuleResolution) : BatchM Unit := do
  for record in resolution.staleRecords do
    env.records.deleteRecord record.dirId module
  if let some record := resolution.record? then
    env.records.deleteRecord record.dirId module
  if resolution.outsideRecords.isEmpty then
    discard <| env.ix.deleteModule module

/-- The result of an attempt of the maintainer to bring the index up to date with a module. -/
inductive Outcome where
  /--
  The attempt of the maintainer finished: the index is up to date with the module of the attempt.
  -/
  | done
  /--
  The attempt of the maintainer to bring the index up to date with a module did not finish, because
  the maintainer cannot read all of `artifact`, the artifact of this module: a writer has not
  finished the artifact, or the read failed with the error `readError?`. The maintainer tries the
  module again later.
  -/
  | notReady (artifact : ResolvedArtifact) (readError? : Option String)

/--
The result of `read`, which reads the file of `artifact`. If the read fails, the result is the
outcome of the attempt of the maintainer for the module of `artifact`: the artifact is not ready. A
file that is gone is no error, because the next attempt finds the artifact that counts then. Each
other error is kept in the outcome, for example a lack of access rights.
-/
def readArtifact {Result : Type} (artifact : ResolvedArtifact) (read : IO Result)
    : BaseIO (Except Outcome Result) := do
  match ← read.toBaseIO with
  | .ok result => return .ok result
  | .error (.noFileOrDirectory ..) => return .error (.notReady artifact none)
  | .error e => return .error (.notReady artifact (some (toString e)))

/--
Brings the index up to date with the module of `item`, in the current write transaction of the
delta. All changes of the delta come from here, and they depend only on the files that exist:

- The artifact of the module that counts is the one in the first library directory of the search
  path that has one (`LibraryDirs.findArtifact?`).
- The delta holds the content of this artifact, unless readers get the same content from the base
  files of the search path: the first base file on the search path that holds the module is the
  one of the library directory of this artifact, and it has the same content hash.
- Without an artifact, the delta does not hold the module, so readers get it from a base file that
  holds it, as for a toolchain without artifacts.
- The module has one record in the delta, for the artifact that counts. A record with the stat of
  this artifact says that the index is up to date with it.
-/
def reconcile (m : Maintainer) (env : LoopEnv) (item : ModuleItem) : BatchM Outcome := do
  let module := item.module
  let libDirs := (← getThe LoopState).libDirs
  let resolution ← libDirs.resolve module (← env.records.readModuleRecords module)
  if item.hasRemovalDelay && m.config.removalDelayMs > 0 then
    if resolution.isRecordedArtifactGone then
      modifyThe LoopState fun st => {
        st with
        pendingRemovedModules := st.pendingRemovedModules.insert module
      }
      scheduleRemoval m env m.config.removalDelayMs
      return .done
  modifyThe LoopState fun st => {
    st with
    pendingRemovedModules := st.pendingRemovedModules.erase module
  }
  let some artifact := resolution.artifact?
    | removeModule env module resolution
      return .done
  -- A record with the stat of the artifact knows the content hash of the artifact.
  let recordedHash? :=
    match resolution.record? with
    | some record => if record.stat == artifact.stat then some record.hash else none
    | none => none
  let hash ←
    match recordedHash? with
    | some hash => pure hash
    | none =>
      let header ←
        match ← readArtifact artifact (Ilean.readHeader artifact.path) with
        | .ok header => pure header
        | .error outcome => return outcome
      match header with
      | .ok header => pure header.contentHash
      | .error .truncated => return .notReady artifact none
      | .error e =>
        skip artifact resolution (toString e)
        return .done
  let firstBaseFile? ← readFirstBaseFileContaining? m env module
  let isInBaseFile :=
    match firstBaseFile? with
    | some baseFile =>
      baseFile.dirIndex == artifact.dirIndex && baseFile.stored == StoredHash.hash hash
    | none => false
  if isInBaseFile then
    -- `deleteModule` does nothing if the delta does not hold the module.
    discard <| env.ix.deleteModule module
  else if (← env.deltaHashes.readHash module) != .hash hash then
    let content ←
      match ← readArtifact artifact (IO.FS.readBinFileShared artifact.path) with
      | .ok content => pure content
      | .error outcome => return outcome
    match Ilean.decode content with
    | .ok { header, ilean } =>
      if ilean.module != module then
        skip artifact resolution s!"it holds the module {ilean.module}"
        return .done
      if header.contentHash != hash then
        -- The artifact changed after the read of its header, or under its record. Without the
        -- record, the next attempt reads the header again.
        env.records.deleteRecord artifact.dirId module
        return .notReady artifact none
      env.ix.writeModule ilean (some hash)
    | .error .truncated | .error .hashMismatch =>
      return .notReady artifact none
    | .error e =>
      skip artifact resolution (toString e)
      return .done
  -- The module keeps one record, for the artifact that counts.
  for record in resolution.staleRecords ++ resolution.outsideRecords do
    env.records.deleteRecord record.dirId module
  if recordedHash?.isNone then
    -- The stat is from before the reads of the artifact, so a change during them gives the
    -- artifact another stat than its record, and the next scan reads it again.
    env.records.writeRecord artifact.dirId { module, stat := artifact.stat, hash }
  return .done
where
  /--
  Removes the module that `Maintainer.reconcile` handles from the index. The maintainer cannot
  index `artifact`, the artifact that counts for this module in `resolution`, for the reason
  `reason`.
  -/
  skip (artifact : ResolvedArtifact) (resolution : ModuleResolution) (reason : String)
      : BatchM Unit := do
    skipArtifact env artifact reason
    removeModule env item.module resolution

/--
Runs `Maintainer.reconcile` for the items `ws` in one write transaction of the delta. Returns the
items of `ws` whose artifact is not ready, or the error of this transaction, which then changed
neither the delta nor the state of the maintainer task.
-/
def reconcileItems (m : Maintainer) (env : LoopEnv) (ws : Array (Storage.WorkItem ModuleItem))
    : LoopM (Except IO.Error (Array (Storage.WorkItem ModuleItem))) := do
  try
    let notReady ←
      env.withBatch do
        let mut notReady := #[]
        for w in ws do
          if let .notReady artifact readError? ← reconcile m env w.item then
            notReady :=
              notReady.push { w with item.problem? := some (.notReady artifact readError?) }
        pure notReady
    pure (.ok notReady)
  catch e =>
    pure (.error e)

/--
Logs the error `e` of a batch of the maintainer, unless the log shows the same error since the last
idle point of the work loop of the maintainer: each attempt of a queue item can fail in the same
way.
-/
def logBatchError (m : Maintainer) (env : LoopEnv) (e : IO.Error) : IO Unit := do
  let message := toString e
  if (← env.loggedErrors.get).contains message then
    return
  env.loggedErrors.modify (·.insert message)
  m.config.log s!"reference index: {message}"

/--
Brings the index up to date with the modules of the items `ws`, and returns the items of `ws` that
need another attempt. The maintainer first uses one write transaction of the delta for all of `ws`.
If this transaction fails, each item gets a transaction of its own, so that one module that fails
does not take the others with it.
-/
def processBatch (m : Maintainer) (env : LoopEnv) (ws : Array (Storage.WorkItem ModuleItem))
    : LoopM (Array (Storage.WorkItem ModuleItem)) := do
  syncBaseFiles m env
  let mut again := #[]
  match ← reconcileItems m env ws with
  | .ok notReady => again := notReady
  | .error e =>
    logBatchError m env e
    if isCorruptionError e then
      if ← stopIfDeltaDamaged m env then
        return ws
    if ws.size == 1 then
      again := ws.map (withError e)
    else
      for w in ws do
        match ← reconcileItems m env #[w] with
        | .ok notReady => again := again ++ notReady
        | .error e => again := again.push (withError e w)
  -- A base file that turned out to be damaged queues all modules again.
  queueAllAfterBaseFileChange env
  -- An item that needs another attempt counts when it is done or dropped. The work loop drops
  -- such an item without a report if its module is in the queue again, so it counts here.
  let queue ← getThe (WorkQueue ModuleItem)
  let waiting := again.filter fun w => ! queue.ready.contains w.key
  countDone m (ws.size - waiting.size)
  return again
where
  withError (e : IO.Error) (w : Storage.WorkItem ModuleItem) : Storage.WorkItem ModuleItem := {
    w with
    item.problem? := some (.error (toString e))
  }

/--
Handles `w`, the queue item of a module that the work loop of the maintainer drops after the last
attempt for this module.
-/
def handleDroppedItem (m : Maintainer) (env : LoopEnv) (w : Storage.WorkItem ModuleItem)
    : LoopM Unit := do
  let attempts := w.attempts + 1
  match w.item.problem? with
  | some (.notReady artifact none) =>
    skipArtifact env artifact s!"not ready after {attempts} attempts"
  | some (.notReady artifact (some readError)) =>
    skipArtifact env artifact s!"cannot read it after {attempts} attempts: {readError}"
  | some (.error message) =>
    addToSkipLog env s!"the module {w.item.module}" s!"error after {attempts} attempts: {message}"
    modify fun st => { st with hasFailedModule := true }
  | none =>
    -- A batch that failed outside the attempts for its modules.
    addToSkipLog env s!"the module {w.item.module}" s!"dropped after {attempts} attempts"
    modify fun st => { st with hasFailedModule := true }
  countDone m 1

/-! ## Commands -/

/--
The number of artifact records that the full scan of the maintainer reads from the delta at once.
-/
def scanPageSize : Nat := 4096

/--
The full stat scan of the maintainer: queues each module whose files do not agree with its records
in the delta. The scan finds the changes of files that happened while no server ran, and those that
no file-watcher event reported. Its memory does not grow with the number of modules, only with the
number of modules that it queues. A library directory that fails, for example because the scan
cannot read it (`LibraryDirs.scanSearchPathDir`), keeps its records, and the scan goes on. With
`hasRemovalDelay`, the removal of the data of a module whose artifact is gone waits for a quiet
time (`ModuleItem.hasRemovalDelay`).
-/
def fullScan (m : Maintainer) (env : LoopEnv) (hasRemovalDelay : Bool) : LoopM Unit := do
  syncBaseFiles m env
  let st ← get
  -- A library directory outside the search path that is gone loses its records. Its modules are
  -- then among the modules without a record.
  let mut outsideSearchPath := #[]
  for dir in st.libDirs.outsideSearchPath do
    if ← dir.path.isDir then
      outsideSearchPath := outsideSearchPath.push dir
    else
      env.withBatch (env.records.deleteLibraryDir dir.id)
  let libDirs := { st.libDirs with outsideSearchPath }
  modify fun st => { st with libDirs }
  let skippedArtifacts ← env.skippedArtifacts.get
  for dir in libDirs.onSearchPath, dirIndex in 0...libDirs.onSearchPath.size do
    let earlierDirs := libDirs.onSearchPath.extract 0 dirIndex
    let changed ←
      try
        LibraryDirs.scanSearchPathDir env.records dir earlierDirs skippedArtifacts scanPageSize
      catch e =>
        logAndStopIfDeltaDamaged m env
          "reference index: skipping a library directory in the full scan" e
        -- The modules of this directory keep their data and their records.
        pure #[]
    for module in changed do
      enqueue module hasRemovalDelay
  for dir in libDirs.outsideSearchPath do
    for module in ← LibraryDirs.findGoneArtifacts env.records dir scanPageSize do
      enqueue module hasRemovalDelay
  for module in ← env.records.readModulesWithoutRecord do
    enqueue module (hasRemovalDelay := false)
  modify fun st => { st with hasFullScan := true }

/--
Queues the modules whose removal from the delta waited (`LoopState.pendingRemovedModules`) if no
file-watcher event for module artifacts came for `Maintainer.Config.removalDelayMs` milliseconds.
Otherwise, the maintainer gets `Maintainer.Command.removeGoneArtifacts` again after the rest of
this time.
-/
def removeGoneArtifacts (m : Maintainer) (env : LoopEnv) : LoopM Unit := do
  env.isRemovalTimerSet.set false
  let st ← get
  if st.pendingRemovedModules.isEmpty then
    return
  let quietMs := (← IO.monoMsNow) - st.lastArtifactEventMs
  if quietMs < m.config.removalDelayMs then
    scheduleRemoval m env (m.config.removalDelayMs - quietMs)
    return
  for module in st.pendingRemovedModules do
    enqueue module (hasRemovalDelay := false)
  modify fun st => { st with pendingRemovedModules := {} }

def handleCommand (m : Maintainer) (env : LoopEnv) : Command → LoopM Unit
  | .artifactsChanged paths => do
    -- Only queues the modules, so an event is never lost to an error. The work loop tries a module
    -- that fails again.
    let libDirs := (← get).libDirs
    for module in ← libDirs.findModulesOfArtifacts paths do
      enqueue module (hasRemovalDelay := true)
    let now ← IO.monoMsNow
    modify fun st => { st with lastArtifactEventMs := now }
  | .baseFilesChanged _ =>
    syncBaseFiles m env
  | .prioritize modules =>
    WorkLoop.prioritize (modules.map (·.toString))
  | .fullScan hasRemovalDelay =>
    fullScan m env hasRemovalDelay
  | .checkDelta => do
    if (← get).hasCheckedDelta then
      return
    modify fun st => { st with hasCheckedDelta := true }
    discard <| stopIfDeltaDamaged m env
  | .removeGoneArtifacts => removeGoneArtifacts m env

/-- What the work loop of the maintainer does with commands and modules. -/
def handlers (m : Maintainer) (env : LoopEnv) : WorkLoop.Handlers Command ModuleItem LoopState where
  atStart :=
    withLoggedErrors m env do
      -- The loop dropped the commands that came while another watchdog wrote the delta. The full
      -- scan covers their file-watcher events, but not a request for a check of the delta.
      if ← m.deltaCheckRequested.isResolved then
        modify fun st => { st with hasCheckedDelta := true }
        if ← stopIfDeltaDamaged m env then
          return
      -- No build is known at the start, and the data of artifacts that went while no server ran
      -- is old.
      fullScan m env (hasRemovalDelay := false)
      reportFirstBuildProgress m
  handleCommand := handleCommand m env
  processBatch := processBatch m env
  handleDroppedItem := handleDroppedItem m env
  beforeIdle :=
    withLoggedErrors m env do
      storeBaseState env
      let st ← get
      if st.firstBuildProgress?.isSome && st.hasFullScan then
        env.ix.finishFirstBuild
        modify fun st => { st with firstBuildProgress? := none }
        m.config.onFirstBuildProgress none
      -- The sweep needs the lookup indexes that the first build creates at its end.
      if (← get).firstBuildProgress?.isNone then
        env.ix.sweepIfDue
      writeSkipLog m env
      env.loggedErrors.set {}
  logError e := discard <| (logAndStopIfDeltaDamaged m env "reference index" e).toBaseIO

/--
Sets up the work loop of the maintainer `m` once the watchdog holds the indexer lock: opens the
delta. The work loop then starts with a full scan: the work queue and the file-watcher events of
the previous owner of the indexer lock are gone, so the full scan finds the changes of files that
they named.
-/
def setup (m : Maintainer) : IO (WorkLoop.Setup Command ModuleItem LoopState) := do
  try
    setupOnce m
  catch e =>
    if ! isCorruptionError e then
      throw e
    -- `openDelta` finds damage only in the pages that it reads.
    m.config.log
      s!"reference index: the delta {m.config.indexFiles.deltaFile} is damaged, so it is \
        built again: {e}"
    removeDatabase m.config.indexFiles.deltaFile
    setupOnce m
where
  setupOnce (m : Maintainer) : IO (WorkLoop.Setup Command ModuleItem LoopState) := do
    let env ← openEnv m
    return {
      state := ← initialState m env
      handlers := handlers m env
      -- With the default delay, a writer of an artifact gets about 10 seconds to finish it.
      config := {
        batchSize := m.config.batchSize
        retryDelayMs := m.config.retryDelayMs
        maxAttempts := 50
      }
    }

/--
Starts the maintainer task for `config` and the library directories of `searchPath`. The maintainer
task writes the delta as soon as the watchdog gets the indexer lock. Uses each library directory of
`searchPath` once. Sets the temporary directory of SQLite for the whole process, unless an earlier
call in this process already set it (`setTempDirectory`).
-/
public def start (searchPath : Array FilePath) (config : Maintainer.Config) : IO Maintainer := do
  -- The sorter of the first build writes large temporary files, which must not go to a tmpfs.
  setTempDirectory config.indexFiles.workspaceSession.stateDir.toString
  let libDirs ← LibraryDirs.findSearchPathDirs searchPath
  let stopRequested ← IO.Promise.new
  let config := endProgressOnce (silenceAfterStop config stopRequested) (← IO.mkRef false)
  let m : Maintainer := {
    config
    libDirs
    loop := ← WorkLoop.new
    indexerLock :=
      ← openLockFile (indexerLockOf config.indexFiles.workspaceSession.stateDir
        config.indexFiles.key)
    indexerLockTaken := ← IO.Promise.new
    stopRequested
    deltaCheckRequested := ← IO.Promise.new
    taskEnded := ← IO.Promise.new
    isScanningPeriodically := ← IO.mkRef false
  }
  -- The loop starts its work once this watchdog holds the indexer lock. Taking the lock here makes
  -- `whenIdle` wait for the first build if no other watchdog indexes.
  if ← m.indexerLock.tryLock then
    m.loop.start
    m.indexerLockTaken.resolve ()
  else
    discard <| ServerTask.IO.asTask do
      try
        -- A loop with `tryLock`: a stop of the maintainer ends it between two attempts.
        while !(← m.indexerLock.tryLock) do
          if ← m.stopRequested.isResolved then
            return
          IO.sleep 500
        -- The task of a maintainer that stopped meanwhile may have ended, so it cannot release the
        -- lock any more.
        if ← m.stopRequested.isResolved then
          m.indexerLock.unlock
          return
        m.loop.start
        m.indexerLockTaken.resolve ()
      catch e =>
        config.log s!"cannot take the lock of the reference index: {e}"
  discard <| ServerTask.IO.asTask do
    try
      m.loop.run (setup m)
    catch e =>
      config.log s!"the reference index maintainer stopped: {e}"
    finally
      -- Also after a stop because of a damaged delta, which throws nothing.
      config.onFirstBuildProgress none
      -- Another watchdog of the delta can then write it.
      m.indexerLock.unlock
      m.taskEnded.resolve ()
  return m
where
  /--
  `config` with a log and a progress report that do nothing once `stopRequested` is resolved: the
  errors of the maintainer then come from the files that the shutdown of the watchdog deletes.
  -/
  silenceAfterStop (config : Maintainer.Config) (stopRequested : IO.Promise Unit)
      : Maintainer.Config := {
    config with
    log := fun msg => do
      if !(← stopRequested.isResolved) then
        config.log msg
    onFirstBuildProgress := fun progress? => do
      if !(← stopRequested.isResolved) then
        config.onFirstBuildProgress progress?
  }

  /--
  `config` with a progress report that passes `none` on only once after a progress, so that the end
  of the maintainer task can always report the end of the first build of the delta.
  -/
  endProgressOnce (config : Maintainer.Config) (isReported : IO.Ref Bool) : Maintainer.Config := {
    config with
    onFirstBuildProgress := fun progress? => do
      match progress? with
      | some _ =>
        isReported.set true
        config.onFirstBuildProgress progress?
      | none =>
        if ← isReported.swap false then
          config.onFirstBuildProgress none
  }

end Maintainer

end Lean.Server.ReferenceIndex
