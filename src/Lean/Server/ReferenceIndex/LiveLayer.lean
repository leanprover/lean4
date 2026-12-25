/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Lean.Server.ReferenceIndex.Fence
public import Std.Sync.Mutex
public import Lean.Server.ServerTask
import Init.Data.ToString.Macro
import Init.While

/-!
# Live layer

Each file worker writes the current data of its open file into the live layer of its watchdog,
which `IndexFiles.start` creates. After each exit of a worker, the watchdog deletes the rows of all
workers that stopped (`deleteRowsOfStoppedWorkers`), so that the next exit repairs a delete that
failed. It keeps the rows and final records of a crashed worker until the file closes or gets a new
worker, and it reads `worker_final` to know which versions a worker finalized
(`readFinalizedVersion?`).
The `module` row of the file holds the ID of the worker that wrote the rows and their document
version. The table `worker_final` holds the last version that the worker finalized, also when its
header setup failed and it wrote no rows.
`Fence` decides which writes may replace, extend or delete the rows of a module.

- A new document version deletes nothing. The rows of the version before it, or of an older worker,
  stay visible until its first batch replaces them, and a module without a row gets one only then,
  so that the data of the last build stays visible during the header setup.
- A version without rows of its own, for example of a header that does not parse, deletes the rows
  of the worker, so that readers use the data of the last build.
- Each reported batch of info trees appends rows. A write from an outdated reporting task or from
  an older worker is dropped.
- The final write of a version replaces all rows of the module and records the version in
  `worker_final`.
- Local variables get numbers in the order in which the worker first reports them in a version,
  so all batches of the version use the same `ident` rows. Each elaboration gives local variables
  new ids, so `ident` rows by id would be new in each version, with new `name` rows, until a sweep
  deletes them. With numbers, the next version reuses the `ident` rows of the one before. In a
  simulation with the largest module of core, a version wrote 36 MB instead of 429 MB.
- The writers sweep the entries of `ident` and `name` that no row uses like the delta: once the
  rewrites since the last sweep reach the number of modules (`Indexer.sweepIfDue`). Each reset of
  the rows of a module counts as a rewrite.
- After a failed header setup, the worker writes no rows, and its final writes only record the
  version in `worker_final`.

A `LiveWriter` keeps its writes for a task that owns the connection and the state of the writer.
The task handles them one after another, in their order, and logs failed writes. A new write removes
the waiting writes that it makes useless (`LiveWriter.addMessage`): for example, a final write
removes the waiting batches of its version, whose rows it replaces. The waiting writes thus hold
about the data of one version, and a reporting task never waits for the writer.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/-- The state of a `LiveWriter`, which its task passes on from one message to the next. -/
structure LiveWriter.State where
  /--
  Whether the header setup of the open file of a `LiveWriter` failed. This `LiveWriter` then writes
  no rows into the live layer.
  -/
  hasSetupFailed : Bool := false
  /--
  The text of the error of the last write of a `LiveWriter`, if this write failed. The task of the
  `LiveWriter` logs a failed write only if its error has another text, so an error that stays, for
  example a full disk, gives one log line and not one for each batch.
  -/
  lastWriteError? : Option String := none
  /--
  The current document version of a `LiveWriter`, which drops the writes of older versions.
  `LiveWriter.State.locals` numbers the local variables of this version.
  -/
  version : Nat := 0
  /--
  The numbers of the local variables of the current document version of a `LiveWriter`
  (`LiveWriter.State.version`), by the ids of these local variables. The rows of this version in the
  live layer name a local variable by its number.
  -/
  locals : Std.TreeMap String Nat := {}

/-- A message to the task of a `LiveWriter`. -/
public inductive LiveWriter.Message where
  /--
  Starts the document version `version` of the module of a `LiveWriter` (`LiveWriter.startVersion`).
  -/
  | startVersion (version : Nat)
  /--
  Appends `ilean`, the rows of a reported batch of the document version `version`, to the rows of
  the module of a `LiveWriter` in the live layer (`LiveWriter.appendBatch`).
  -/
  | appendBatch (version : Nat) (ilean : Ilean)
  /--
  The final write of the document version `version` of the module of a `LiveWriter`. With
  `some ilean`, it replaces all rows of this module in the live layer with `ilean`
  (`LiveWriter.writeFinal`). With `none`, `version` has no rows of its own
  (`LiveWriter.writeFinalWithoutRows`).
  -/
  | writeFinal (version : Nat) (ilean? : Option Ilean)
  /--
  Records that the header setup of the open file of a `LiveWriter` failed, and deletes the module of
  this `LiveWriter` from the live layer (`LiveWriter.failSetup`).
  -/
  | failSetup
  /-- Resolves `done` after the task of a `LiveWriter` handled all earlier messages. -/
  | flush (done : IO.Promise Unit)
  /--
  Resolves `done` after the task of a `LiveWriter` handled all earlier messages, and ends this task.
  -/
  | close (done : IO.Promise Unit)

/-- The messages that wait for the task of a `LiveWriter`. -/
public structure LiveWriter.Mailbox where
  /--
  The messages that wait for the task of a `LiveWriter`, in the order in which this task handles
  them.
  -/
  messages : Array LiveWriter.Message := #[]
  /--
  The promise that the next message to a `LiveWriter` resolves. `some` only while the task of this
  `LiveWriter` waits for a message.
  -/
  arrival? : Option (IO.Promise Unit) := none

/--
Adds `msg` to the waiting messages `messages`, and removes the waiting writes that `msg` makes
useless: a write removes the writes of older versions, and a final write also the other writes of
its version, whose rows it replaces. `LiveWriter.Message.failSetup` removes all writes, because no
more rows follow. `msg` is useless itself if a write of a newer version waits, and a batch also if
the final write of its version waits.
-/
def LiveWriter.addMessage (messages : Array Message) (msg : Message) : Array Message :=
  match msg with
  | .startVersion version => addWrite messages msg version (isOwnVersionReplaced := false)
  | .appendBatch version _ =>
    if messages.any fun m => m matches .writeFinal .. && writeVersion? m == some version then
      messages
    else
      addWrite messages msg version (isOwnVersionReplaced := false)
  | .writeFinal version _ => addWrite messages msg version (isOwnVersionReplaced := true)
  | .failSetup => (messages.filter (writeVersion? · |>.isNone)).push msg
  | .flush _ | .close _ => messages.push msg
where
  /-- The document version of the waiting message `m` if it is a write. -/
  writeVersion? (m : Message) : Option Nat :=
    match m with
    | .startVersion version | .appendBatch version _ | .writeFinal version _ => some version
    | .failSetup | .flush _ | .close _ => none
  /--
  Adds `msg`, a write of the document version `version`, to the waiting messages `messages`, unless
  a write of a newer version waits in `messages`. Removes the waiting writes of older versions, and
  with `isOwnVersionReplaced` also the other writes of `version`.
  -/
  addWrite (messages : Array Message) (msg : Message) (version : Nat) (isOwnVersionReplaced : Bool)
      : Array Message :=
    if messages.any (isNewerWrite · version) then
      messages
    else
      (messages.filter (isKept · version isOwnVersionReplaced)).push msg
  /-- Whether the waiting message `m` is a write of a newer document version than `version`. -/
  isNewerWrite (m : Message) (version : Nat) : Bool :=
    match writeVersion? m with
    | some waitingVersion => version < waitingVersion
    | none => false
  /--
  Whether the waiting message `m` stays when a write of the document version `version` arrives. A
  write of another document version goes, and with `isOwnVersionReplaced` also a write of `version`.
  A message that is no write stays.
  -/
  isKept (m : Message) (version : Nat) (isOwnVersionReplaced : Bool) : Bool :=
    match writeVersion? m with
    | some waitingVersion => waitingVersion == version && !isOwnVersionReplaced
    | none => true

/--
The writer of one file worker for its module in the live layer. Its task handles the writes one
after another, so the reporting tasks of an old and a new document version can write at the same
time. Safe to use from many threads.
-/
public structure LiveWriter where
  /--
  The messages that wait for the task of a `LiveWriter`. `LiveWriter.send` adds a message, and the
  task takes the messages one after another.
  -/
  mailbox : Std.Mutex LiveWriter.Mailbox

/--
What the task of a `LiveWriter` reads and never changes: its connection, its worker and module, and
the log of failed writes. Only the task uses it.
-/
structure LiveWriter.Context where
  /--
  The indexer of the live layer with which the task of a `LiveWriter` writes rows, on the connection
  of this `LiveWriter` to the live layer.
  -/
  ix : Indexer
  /--
  The statements for the writes of a `LiveWriter` to the live layer, on the same connection as the
  indexer `LiveWriter.Context.ix`.
  -/
  statements : LiveStatements
  /--
  The id of the file worker that a `LiveWriter` writes for. It marks the rows and the final records
  of this file worker in the live layer.
  -/
  workerId : Lsp.WorkerId
  /-- The module of the open file of the file worker that a `LiveWriter` writes for. -/
  module : Name
  /-- Logs a message of the task of a `LiveWriter`, for example the error of a failed write. -/
  log : String → IO Unit
  /--
  The mailbox of a `LiveWriter` (`LiveWriter.mailbox`), from which the task of this `LiveWriter`
  takes its messages.
  -/
  mailbox : Std.Mutex LiveWriter.Mailbox

/-- The monad of the task of a `LiveWriter`: its context, and its state from message to message. -/
-- A `def`: instances for it apply only to it.
@[implicit_reducible]
def LiveWriter.TaskM : Type → Type := ReaderT LiveWriter.Context (StateT LiveWriter.State IO)
deriving Monad, MonadReaderOf LiveWriter.Context, MonadStateOf LiveWriter.State,
  MonadExceptOf IO.Error, MonadLift (StateT LiveWriter.State IO)

/--
The monad of the task of a `LiveWriter` in a write transaction (`LiveWriter.Context.withBatch`).
-/
@[implicit_reducible]
def LiveWriter.BatchM : Type → Type := ReaderT LiveWriter.Context (Indexer.BatchT IO)
deriving Monad, MonadReaderOf LiveWriter.Context, MonadLift (Indexer.BatchT IO)

/-- Runs `act` with the context `c` from the state `state`, and returns the state after it. -/
def LiveWriter.TaskM.run
    (act : LiveWriter.TaskM Unit) (c : LiveWriter.Context) (state : LiveWriter.State)
    : IO LiveWriter.State := do
  let ((), next) ← StateT.run (ReaderT.run act c) state
  return next

namespace LiveWriter.Context

/--
The writer of a write of the document version `version` by the file worker of the `LiveWriter`
context `c`: the id of this file worker with `version`.
-/
def writer (c : Context) (version : Nat) : Fence.WorkerVersion := {
  workerId := c.workerId
  version
}

/-- Runs `act` in one write transaction of the live layer. -/
def withBatch {Result : Type} (act : BatchM Result) : TaskM Result := do
  let c ← read
  c.ix.withBatch (m := IO) (ReaderT.run act c)

/--
The `module` row in the live layer of the module of a `LiveWriter` (`LiveWriter.Context.module`):
the id of this module and the writer of its rows.
-/
def readLiveModule? : BatchM (Option LiveStatements.LiveModule) := do
  let c ← read
  c.statements.readLiveModule? c.module

/--
Makes `version` the current document version of the `LiveWriter`, which then drops the writes of
older versions (`LiveWriter.Context.isOutdated`). A new version starts without numbers of local
variables.
-/
def advanceVersion (version : Nat) : TaskM Unit :=
  modify fun s => if s.version == version then s else { s with version, locals := {} }

/--
Numbers the local variables of `ilean` that the document version `version` does not number yet, and
makes `version` the current document version of the `LiveWriter`
(`LiveWriter.Context.advanceVersion`). Returns the numbers of the local variables of `version`.
-/
def numberLocals (version : Nat) (ilean : Ilean) : TaskM (Std.TreeMap String Nat) := do
  advanceVersion version
  -- Takes the map out of the state, so that the inserts can update it in place.
  let mut locals ← modifyGet fun s => (s.locals, { s with locals := {} })
  for (ident, _) in ilean.references do
    if let .fvar _ id := ident then
      locals := locals.insertIfNew id locals.size
  modify fun s => { s with locals }
  return locals

/--
Deletes the rows of the module of the `LiveWriter` from the live layer, and sets the writer of the
rows of this module to the file worker of the `LiveWriter` and the document version `version`.
Returns the id of the module, or `none` if the fence of the live layer (`Fence.mayReplace`) keeps
the current writer of the rows.
-/
def resetRows? (version : Nat) : BatchM (Option ModuleId) := do
  let c ← read
  match ← readLiveModule? with
  | some { moduleId, writer } =>
    if ! Fence.mayReplace (some writer) (c.writer version) then
      return none
    c.ix.deleteModuleData moduleId
    c.statements.setWriter moduleId (c.writer version)
    return some moduleId
  | none =>
    return some (← c.statements.addModule (← c.ix.internName c.module.toString) (c.writer version))

/--
Whether a write of the document version `version` comes too late: the `LiveWriter` already started
a newer version.
-/
def isOutdated (version : Nat) : TaskM Bool := do return version < (← get).version

def startVersion (version : Nat) : TaskM Unit := do
  if (← get).hasSetupFailed then
    return
  if ← isOutdated version then
    return
  -- No rows change: those of the older version stay until the first batch of this version replaces
  -- them, so that requests in the file still get results. A late batch of an older version is
  -- dropped from now on, also without a module row.
  advanceVersion version

/--
Records in the live layer that the file worker of the `LiveWriter` finalized the document version
`version` of its module, unless a newer file worker or this file worker already finalized a newer
version.
-/
def recordFinal (version : Nat) : BatchM Unit := do
  let c ← read
  if Fence.mayReplace (← c.statements.readFinalRecord? c.module) (c.writer version) then
    c.statements.setFinalRecord (← c.ix.internName c.module.toString) (c.writer version)

def appendBatch (version : Nat) (ilean : Ilean) : TaskM Unit := do
  if (← get).hasSetupFailed then
    return
  if ← isOutdated version then
    return
  let locals ← numberLocals version ilean
  withBatch do
    let c ← read
    -- A batch extends the rows of its own writer. Otherwise, it replaces the rows of the module, or
    -- creates its row.
    let moduleId? ←
      match ← readLiveModule? with
      | some { moduleId, writer } =>
        if Fence.mayExtend (some writer) (c.writer version) then
          pure (some moduleId)
        else
          resetRows? version
      | none => resetRows? version
    let some moduleId := moduleId?
      | return
    c.ix.insertRows moduleId ilean (locals[·]?)
    -- All batches of a version have the same imports, so only the first batch after a reset of the
    -- rows writes them.
    if !(← c.statements.containsImports moduleId) then
      c.ix.insertImports moduleId ilean

def writeFinal (version : Nat) (ilean : Ilean) : TaskM Unit := do
  if ← isOutdated version then
    return
  if (← get).hasSetupFailed then
    withBatch (recordFinal version)
    return
  let locals ← numberLocals version ilean
  withBatch do
    let c ← read
    let some moduleId ← resetRows? version
      | return
    c.ix.insertRows moduleId ilean (locals[·]?)
    c.ix.insertImports moduleId ilean
    recordFinal version

/--
Deletes the module of the `LiveWriter` from the live layer if the file worker of the `LiveWriter` or
an older file worker wrote its rows, and records the document version `version` as final, for a
version without rows of its own. Readers then use the data of this module from its last build.
-/
def writeFinalWithoutRows (version : Nat) : TaskM Unit := do
  if ← isOutdated version then
    return
  -- The waiting `startVersion` of the version can be gone (`addMessage`), so that a late batch of an
  -- older version would create the rows again.
  advanceVersion version
  withBatch do
    let c ← read
    if Fence.mayDelete ((← readLiveModule?).map (·.writer)) c.workerId then
      discard <| c.ix.deleteModule c.module
    recordFinal version

/--
Deletes the module of the `LiveWriter` from the live layer if the file worker of the `LiveWriter` or
an older file worker wrote the rows of this module (`Fence.mayDelete`).
-/
def deleteRows : TaskM Unit := do
  withBatch do
    let c ← read
    if ! Fence.mayDelete ((← readLiveModule?).map (·.writer)) c.workerId then
      return
    discard <| c.ix.deleteModule c.module

/--
Runs `act` and logs its error, unless the last write failed with the same error
(`LiveWriter.State.lastWriteError?`). A failed write leaves the rest of the state of the
`LiveWriter` (`LiveWriter.State`) as it was before the write, so that the task of the `LiveWriter`
goes on with the next message.
-/
def attempt (act : TaskM Unit) : TaskM Unit := do
  -- The `catch` of `StateT` starts from the state before `act`.
  try
    act
    modify fun s => { s with lastWriteError? := none }
  catch e =>
    let message := toString e
    if (← get).lastWriteError? != some message then
      discard <| ((← read).log s!"cannot write the reference index: {message}").toBaseIO
      modify fun s => { s with lastWriteError? := some message }

/--
Runs the write `act`, which replaces or deletes rows, and then the cleanup of the dictionaries of
the live layer if it is due (`Indexer.sweepIfDue`). The cleanup is an attempt of its own
(`attempt`): the transaction of `act` is committed by then, so a cleanup that fails must not put
the state of the `LiveWriter` back to the one before `act`.
-/
def attemptWithSweep (act : TaskM Unit) : TaskM Unit := do
  attempt act
  if (← get).lastWriteError?.isSome then
    return
  attempt do (← read).ix.sweepIfDue

/-- Handles the message `msg` to the task of the `LiveWriter`. -/
def handle (msg : Message) : TaskM Unit := do
  match msg with
  | .startVersion version => attempt (startVersion version)
  | .appendBatch version ilean => attempt (appendBatch version ilean)
  | .writeFinal version (some ilean) => attemptWithSweep (writeFinal version ilean)
  | .writeFinal version none => attemptWithSweep (writeFinalWithoutRows version)
  | .failSetup =>
    -- The flag stays set also if the delete fails, so that the writer writes no more rows.
    modify fun s => { s with hasSetupFailed := true }
    attemptWithSweep deleteRows
  | .flush done => done.resolve ()
  -- `run` ends at this message.
  | .close done => done.resolve ()

/--
The task of the `LiveWriter` with the context `c`. Handles the waiting messages of the mailbox of
`c` one after another until the process exits, and passes the state of the `LiveWriter`
(`LiveWriter.State`) on from one message to the next. It takes one message at a time, so that later
messages can still remove the waiting ones. While no message waits, it waits for
`LiveWriter.Mailbox.arrival?`, which the next message resolves.
-/
def run (c : Context) : BaseIO Unit := do
  let mut state : State := {}
  repeat
    let next ←
      c.mailbox.atomically do
        let box ← get
        if h : 0 < box.messages.size then
          set { box with messages := box.messages.extract 1 }
          return Sum.inl box.messages[0]
        let arrival ← IO.Promise.new
        set { box with arrival? := some arrival }
        return Sum.inr arrival
    match next with
    | .inl (.close done) =>
      done.resolve ()
      return
    | .inl msg =>
      -- `handle` catches the errors of writes and of the log, so the state always comes back.
      state := (← ((handle msg).run c state).toBaseIO).toOption.getD state
    | .inr arrival => discard <| (ServerTask.mk arrival.result?).wait

end LiveWriter.Context

namespace LiveWriter

/--
Opens the existing live layer at `path` for the worker `workerId` of `module` and starts the task
of the writer, which logs the error of each failed write with `log`. The task runs until the process
exits, so a program that opens a writer ends with `IO.Process.forceExit`, as a file worker does.
Tests end the task with `LiveWriter.close`.
-/
public def «open»
    (path : System.FilePath) (workerId : Lsp.WorkerId) (module : Name) (log : String → IO Unit)
    : IO LiveWriter := do
  let db ← openMutable path .live (cacheKiB := 128)
  let mailbox ← Std.Mutex.new {}
  let context : Context := {
    ix := ← Indexer.new db .live
    statements := ← LiveStatements.new db
    workerId
    module
    log
    mailbox
  }
  -- A dedicated task, so that a write that waits for the lock of the live layer blocks no thread
  -- of the task pool.
  discard <| ServerTask.BaseIO.asTask context.run
  return { mailbox }

/--
Adds `msg` to the waiting messages of the task of the writer `w` (`LiveWriter.addMessage`), without
waiting.
-/
def send (w : LiveWriter) (msg : Message) : BaseIO Unit :=
  w.mailbox.atomically do
    let box ← get
    set ({ messages := addMessage box.messages msg } : Mailbox)
    if let some arrival := box.arrival? then
      arrival.resolve ()

/--
Starts the document version `version` of the module of the writer `w`: later writes of older
versions are dropped. The rows of this module in the live layer stay as they are until the first
batch or the final write of `version` replaces them. Does nothing if the file worker of `w` already
started a newer version, or after a failed header setup.
-/
public def startVersion (w : LiveWriter) (version : Nat) : BaseIO Unit :=
  w.send (.startVersion version)

/--
Appends `ilean`, the rows of a reported batch of the document version `version`, to the rows of the
module of the writer `w` in the live layer. If another writer owns this module, for example the
version before `version`, the batch first deletes the rows of the module. Drops the write if the
file worker of `w` already wrote a newer version, if a newer file worker wrote the module, and after
a failed header setup. Also drops the write while a newer version or the final write of `version`
waits for the task of `w`.
-/
public def appendBatch (w : LiveWriter) (version : Nat) (ilean : Ilean) : BaseIO Unit :=
  w.send (.appendBatch version ilean)

/--
Replaces all rows of the module of the writer `w` in the live layer with `ilean`, the data of the
whole document version `version`, and marks `version` as final. Drops the write if a newer file
worker wrote the module or the file worker of `w` already wrote a newer version. After a failed
header setup, it writes no rows, so that readers use the lower layers, but it still records
`version` as final for `$/lean/waitForILeans`.
-/
public def writeFinal (w : LiveWriter) (version : Nat) (ilean : Ilean) : BaseIO Unit :=
  w.send (.writeFinal version (some ilean))

/--
Marks the document version `version` as final without rows of its own, for example when the header
of the open file of the writer `w` does not parse. Deletes the module of `w` from the live layer if
the file worker of `w` or an older file worker wrote its rows, so that readers use the data of this
module from its last build. Drops the write as `LiveWriter.writeFinal` does.
-/
public def writeFinalWithoutRows (w : LiveWriter) (version : Nat) : BaseIO Unit :=
  w.send (.writeFinal version none)

/--
Records that the header setup of the open file of the writer `w` failed, and deletes the module of
`w` from the live layer. Readers then use the data of this module from its last build, and `w`
writes no more rows. The record of the failed setup and the delete are one message to the task of
`w`, so that no document version that starts at the same time leaves a `module` row behind.
-/
public def failSetup (w : LiveWriter) : BaseIO Unit := w.send .failSetup

section Testing

/-! Only tests use the declarations of this section. -/

/-- The number of messages that wait for the task of the writer `w`. -/
public def waitingMessageCount (w : LiveWriter) : BaseIO Nat :=
  w.mailbox.atomically do return (← get).messages.size

/-- Waits until the task of the writer `w` has handled all earlier messages. -/
public def flush (w : LiveWriter) : BaseIO Unit := do
  let done ← IO.Promise.new
  w.send (.flush done)
  (ServerTask.mk (done.resultD ())).wait

/--
Waits until the task of the writer `w` has handled all earlier messages, and then ends this task,
which closes the connection of `w` to the live layer. Do not use `w` afterwards: a later
`LiveWriter.flush` waits forever.
-/
public def close (w : LiveWriter) : BaseIO Unit := do
  let done ← IO.Promise.new
  w.send (.close done)
  (ServerTask.mk (done.resultD ())).wait

end Testing

end LiveWriter

/--
Deletes from the live layer at `path` the rows and final records of the workers with ids below
`nextWorkerId` that are not in `kept`. The watchdog keeps those of running workers, and those of a
crashed worker until its file closes or gets a new worker. It calls this function after each exit of
a worker, so that the next call repairs one that failed. A worker that starts after the call has an
id of at least `nextWorkerId` and keeps its rows. Does nothing if the live layer no longer exists.
-/
public def deleteRowsOfStoppedWorkers
    (path : System.FilePath) (nextWorkerId : Lsp.WorkerId) (kept : Std.HashSet Lsp.WorkerId)
    : IO Unit := do
  -- At the end of the session, the live layer goes away with all its rows.
  if !(← path.pathExists) then
    return
  let db ← openMutable path .live (cacheKiB := 128)
  try
    let ix ← Indexer.new db .live
    ix.withBatch do
      for { module, workerId } in ← LiveStatements.readModuleWriters db do
        if isStopped workerId then
          discard <| ix.deleteModule module
      for workerId in ← LiveStatements.readFinalWorkers db do
        if isStopped workerId then
          LiveStatements.deleteFinalRecords db workerId
    ix.sweepIfDue
  finally
    db.close
where
  /--
  Whether the file worker `workerId` stopped before the call of `deleteRowsOfStoppedWorkers`, which
  then deletes the rows and final records of this file worker.
  -/
  isStopped (workerId : Lsp.WorkerId) : Bool :=
    workerId.value < nextWorkerId.value && ! kept.contains workerId

/--
The last document version of `module` that the worker `workerId` finalized in the live layer at
`path`. Opens a read-only connection for this one read.
-/
public def readFinalizedVersion? (path : System.FilePath) (module : Name) (workerId : Lsp.WorkerId)
    : IO (Option Nat) := do
  let db ← Connection.open path (isReadOnly := true)
  try
    LiveStatements.readFinalizedVersion? db module workerId
  finally
    db.close

end Lean.Server.ReferenceIndex
