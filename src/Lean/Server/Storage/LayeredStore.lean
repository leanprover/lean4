/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.Storage.Pool
public import Lean.Server.Storage.Basic
public import Lean.Server.RequestCancellation
public import Std.Sync.Mutex
public import Std.Data.TreeMap.Basic
public import Init.Data.String.Compare
import Init.Data.Range
import Std.Data.HashSet.Basic

/-!
# Layered store

A layered store reads several SQLite files with the same kind of content as one store. The layers
come in order of precedence. A layer *holds* a key, for example a module, if it has data for it, and
the first layer that holds a key *owns* it. Queries keep the data of a key only from its owner, so
a layer hides the data of the later layers for the keys that it holds.

A layer is mutable or immutable. A mutable layer can change while a query runs, so each session
reads it in one read transaction. An immutable layer never changes in place: a producer replaces it
with a rename. The store finds a replaced file by its stat and opens the new one.

A request runs in a `RequestSession`, which takes one connection for each layer from a pool and
gives them back at its end. A layer that cannot be opened is skipped. A layer whose file turns out
to be damaged in a query fails that query. An immutable layer with a missing or damaged file is then
skipped until its stat changes, and the `onError` of the store gets its error only once. An error
that can pass, for example an I/O error, does not switch a layer off: the next session tries the
layer again. After a damage error, no connection of the session goes back to the pool: its
statements can still run, and the writer of a damaged mutable layer can replace its file.
-/

namespace Lean.Server.Storage
open Lean.SQLite

variable {Kind Conn Info : Type}

/-- A layer of a store: a SQLite file and its kind, which the owner of the store defines. -/
public structure LayerSpec (Kind : Type) where
  /-- The kind of a layer of a layered store. The owner of the store defines the kinds. -/
  kind : Kind
  /-- The path of the SQLite file of a layer of a layered store. -/
  path : System.FilePath
deriving Inhabited

/--
What a layered store needs to know about its layers: `Kind` is the kind of a layer, `Conn` a
connection to a layer with its prepared statements, and `Info` what a layer holds for a key.
-/
public structure LayerOps (Kind Conn Info : Type) where
  /-- Whether the layers of a kind are immutable. -/
  isImmutable : Kind → Bool
  /-- Opens a connection to a layer and prepares its statements. -/
  connect : LayerSpec Kind → IO Conn
  /-- The database connection of a layer connection. -/
  connectionOf : Conn → Connection
  /--
  Prepares a connection to a layer for a request session. For a mutable layer, it runs in the read
  transaction of this session. Returns `false` if the layer counts as empty in this session, for
  example while its first build runs.
  -/
  startRequestSession : LayerSpec Kind → Conn → IO Bool
  /-- What a layer holds for a key, or `none` if it does not hold the key. -/
  holds? : Conn → String → IO (Option Info)

/-- An open layer: a connection to it, with the stat of its file when it was opened. -/
public structure OpenLayer (Kind Conn : Type) where
  /-- The layer that the connection `OpenLayer.conn` is open to. -/
  spec : LayerSpec Kind
  /-- A connection to the layer `OpenLayer.spec`, with its prepared statements. -/
  conn : Conn
  /--
  The stat of the file of the layer `OpenLayer.spec` when the layered store opened the connection
  `OpenLayer.conn`. `none` if the store could not read the stat.
  -/
  stat? : Option FileStat

/--
An error of an immutable layer of a layered store that can pass, as the store gave it to its
`LayeredStore.onError`.
-/
public structure ReportedError where
  /-- The stat of the file of the layer at the time of the reported error. -/
  stat? : Option FileStat
  /-- The text of the reported error. -/
  message : String
deriving BEq

/-- A layered store. Safe to use from many threads. -/
public structure LayeredStore (Kind Conn Info : Type) where
  /-- What the layered store needs to know about its layers, from the owner of the store. -/
  layerOps : LayerOps Kind Conn Info
  /-- The layers of the layered store, in order of precedence. -/
  layers : Array (LayerSpec Kind)
  /-- The idle connections of the layered store, by the path of their layer. -/
  pool : Pool (OpenLayer Kind Conn)
  /--
  The immutable layers of the layered store that the store could not read, by their path, each with
  the stat of its file at that time. The store skips such a layer until its stat changes.
  -/
  brokenLayers : Std.Mutex (Std.TreeMap String (Option FileStat))
  /--
  The last error of each immutable layer of the layered store that `LayeredStore.onError` got and
  that can pass, by the path of the layer. The store gives such an error to `LayeredStore.onError`
  again only when its text or the stat of the file changes.
  -/
  reportedErrors : Std.Mutex (Std.TreeMap String ReportedError)
  /--
  Gets the errors of layers that cannot be used, and the damage that a query finds in a layer. An
  error of an immutable layer comes once: a lasting one, a missing or damaged file, until the stat
  of the file changes, and one that can pass until its text or the stat changes. The errors of a
  mutable layer come in each session.
  -/
  onError : LayerSpec Kind → IO.Error → IO Unit

/-- The owner of a key in a request session: the first layer that holds it. -/
public structure LayerOwner (Info : Type) where
  /-- The index in `RequestSession.layers` of the layer that owns a key in a request session. -/
  layerIndex : Nat
  /-- What the layer with the index `LayerOwner.layerIndex` holds for the key that it owns. -/
  info : Info

/--
The state of one request: one connection for each usable layer, in order of precedence. Not for
concurrent use, because its connections are not.
-/
public structure RequestSession (Kind Conn Info : Type) where
  /-- What the request session needs to know about its layers (`LayeredStore.layerOps`). -/
  layerOps : LayerOps Kind Conn Info
  /--
  The layers that the request session reads, each with a connection of this session, in order of
  precedence.
  -/
  layers : Array (OpenLayer Kind Conn)
  /--
  The layers that the request session left out although they can hold data: a mutable layer that is
  missing, failed or counts as empty, for example during a first build, and an immutable layer
  whose file exists but is broken or failed. The queries of the session miss their data. An
  immutable layer without a file is not in the list.
  -/
  skippedLayers : Array (LayerSpec Kind)
  /-- The owners of the keys that the request session looked up, with what they hold. -/
  owners : IO.Ref (Std.TreeMap String (Option (LayerOwner Info)))

namespace LayeredStore

/--
A store over `layers`, in order of precedence. `onError` gets the errors of layers that cannot be
used, and the damage that a query finds in a layer. A lasting error of an immutable layer, a missing
or damaged file, comes once until its stat changes. Other errors come in each session. The store
keeps up to 4 idle connections for each layer.
-/
public def new
    (layerOps : LayerOps Kind Conn Info) (layers : Array (LayerSpec Kind))
    (onError : LayerSpec Kind → IO.Error → IO Unit)
    : BaseIO (LayeredStore Kind Conn Info) := do
  return {
    layerOps
    layers
    pool := ← Pool.new (fun c => discard (layerOps.connectionOf c.conn).close.toBaseIO) 4
    brokenLayers := ← Std.Mutex.new {}
    reportedErrors := ← Std.Mutex.new {}
    onError
  }

/--
Starts a dedicated task that closes connections after 60 seconds without use, checked every 10
seconds. A cancel of the task stops it (`Pool.startIdleTimer`).
-/
public def startIdleTimer (s : LayeredStore Kind Conn Info) : BaseIO (ServerTask Unit) :=
  s.pool.startIdleTimer (maxIdleMs := 60000) (periodMs := 10000)

def acquire (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind) (stat? : Option FileStat)
    : IO (OpenLayer Kind Conn) := do
  if let some c ← s.pool.take? spec.path.toString then
    -- A producer replaces an immutable file with a rename, and the writer of a mutable layer can
    -- delete and create it again, so its path can get a new file. The old file stays readable, but
    -- the store switches to the new one. A mutable file keeps its file id while it changes.
    let isSameFile :=
      if s.layerOps.isImmutable spec.kind then
        stat? == c.stat?
      else
        stat?.map (·.fileId) == c.stat?.map (·.fileId)
    if isSameFile then
      return c
    (s.layerOps.connectionOf c.conn).close
  return { spec, conn := ← s.layerOps.connect spec, stat? }

def release (s : LayeredStore Kind Conn Info) (c : OpenLayer Kind Conn) : BaseIO Unit :=
  s.pool.give c.spec.path.toString c

/--
Records that the immutable file at `path` with the stat `stat?` cannot be read. Returns whether
this is new, so that each damaged file is reported once.
-/
def markBroken (s : LayeredStore Kind Conn Info) (path : System.FilePath) (stat? : Option FileStat)
    : BaseIO Bool :=
  s.brokenLayers.atomically do
    modifyGet fun b => (b[path.toString]? != some stat?, b.insert path.toString stat?)

def isBroken (s : LayeredStore Kind Conn Info) (path : System.FilePath) (stat? : Option FileStat)
    : BaseIO Bool :=
  s.brokenLayers.atomically do return (← get)[path.toString]? == some stat?

/--
Records that `LayeredStore.onError` gets the error `error` for the immutable file at `path` with
the stat `stat?`. Returns whether this is new, so that an error that stays is reported once.
-/
def markReported (s : LayeredStore Kind Conn Info) (path : System.FilePath) (error : ReportedError)
    : BaseIO Bool :=
  s.reportedErrors.atomically do
    modifyGet fun reported =>
      (reported[path.toString]? != some error, reported.insert path.toString error)

/--
Gives `LayeredStore.onError` of the store `s` the error `e` of the layer `spec`, whose file has the
stat `stat?`. With `isLasting`, the file of an immutable layer counts as broken until its stat
changes, and its error goes to `LayeredStore.onError` only once. Without `isLasting`, the error of
an immutable layer goes there once until its text or the stat of the file changes.
-/
def reportFailure
    (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind) (stat? : Option FileStat)
    (e : IO.Error) (isLasting : Bool)
    : IO Unit := do
  if s.layerOps.isImmutable spec.kind then
    if isLasting then
      if !(← s.markBroken spec.path stat?) then
        return
    else if !(← s.markReported spec.path { stat?, message := toString e }) then
      return
  s.onError spec e

/--
Ends a request session on the connection `c`: commits the read transaction of a mutable layer and
gives `c` back to the pool of the store `s`. Closes `c` instead if the session ended with a damage
error (`isDamaged`), if the immutable file of `c` is broken, or if the commit fails.
-/
def endLayer (s : LayeredStore Kind Conn Info) (c : OpenLayer Kind Conn) (isDamaged : Bool)
    : BaseIO Unit := do
  let db := s.layerOps.connectionOf c.conn
  let isUsable ←
    if isDamaged then
      pure false
    else if s.layerOps.isImmutable c.spec.kind then
      pure !(← s.isBroken c.spec.path c.stat?)
    else
      pure (← (db.exec "COMMIT").toBaseIO).isOk
  if isUsable then
    s.release c
  else
    discard <| db.close.toBaseIO

/--
Starts a request session on the connection `c`: the read transaction of a mutable layer and
`LayerOps.startRequestSession`. Returns `false` if the layer of `c` counts as empty.
-/
def startLayer (s : LayeredStore Kind Conn Info) (c : OpenLayer Kind Conn) : IO Bool := do
  if ! s.layerOps.isImmutable c.spec.kind then
    (s.layerOps.connectionOf c.conn).exec "BEGIN"
  s.layerOps.startRequestSession c.spec c.conn

/-- What a request session gets for a layer of its store (`LayeredStore.openLayer`). -/
inductive LayerOpening (Kind Conn : Type) where
  /-- The open layer `layer`: a connection to a layer, with a request session started on it. -/
  | opened (layer : OpenLayer Kind Conn)
  /-- An immutable layer without a file, which thus has no data. -/
  | missing
  /--
  A layer that a request session leaves out: this layer is broken, counts as empty or cannot be
  opened.
  -/
  | skipped

/--
Opens the layer `spec` for a request session. If the layer cannot be opened, `LayeredStore.onError`
of the store `s` gets the error (`LayeredStore.reportFailure`).
-/
def openLayer (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind)
    : IO (LayerOpening Kind Conn) := do
  let isImmutable := s.layerOps.isImmutable spec.kind
  let stat? ← FileStat.tryRead? spec.path
  let unopened : LayerOpening Kind Conn :=
    if isImmutable && stat?.isNone then .missing else .skipped
  -- Only an immutable layer stays skipped, until its stat changes: then a producer replaced the
  -- file. A mutable layer has no stable stat, and its failures are usually short-lived or
  -- repaired by its writer, so each session tries it again.
  if isImmutable then
    if ← s.isBroken spec.path stat? then
      return unopened
  try
    let c ← s.acquire spec stat?
    let isStarted ←
      try
        s.startLayer c
      catch e =>
        -- Closing also ends a read transaction.
        (s.layerOps.connectionOf c.conn).close
        throw e
    if isStarted then
      return .opened c
    s.endLayer c (isDamaged := false)
  catch e =>
    -- A missing or damaged file stays so until a producer replaces it. Other errors, such as a lack
    -- of file handles or an I/O error, can pass, so the next session tries again.
    s.reportFailure spec stat? e (isLasting := stat?.isNone || isLastingDamageError e)
  return unopened

/--
Runs `act` in a new request session, for the request of the `CancellableM` context. A layer of the
store `s` that cannot be opened is skipped, and `LayeredStore.onError` of `s` gets its error. An
immutable layer that turns out to be damaged in a query fails the query. `LayeredStore.onError`
gets that error too, and later sessions skip the layer until its stat changes.
`LayeredStore.onError` also gets the damage that a query finds in a mutable layer, in each session:
only its writer can repair it. After a damage error, the session closes its connections instead of
giving them back to the pool of `s`.

The session finds the damaged layer by the last result code of each of its connections. So `act`
must let a damage error pass on to the session, and it must not use the connection of that layer
again while the error passes on.

A cancel request stops the running statements of the session, which then ends with
`RequestCancellation`. If the request is already cancelled, the session opens no connection. If the
request is cancelled before `act` starts, `act` does not run. As for `RequestM.checkCancelled`, an
edit does not stop a session.
-/
public def withRequestSession
    {Result : Type}
    (s : LayeredStore Kind Conn Info) (act : RequestSession Kind Conn Info → CancellableM Result)
    : CancellableM Result := do
  let cancelTk ← read
  CancellableM.checkCancelled
  -- References, because `catch` and `finally` see a `let mut` as it was before `try`.
  let opened ← IO.mkRef (#[] : Array (OpenLayer Kind Conn))
  let hasDamageError ← IO.mkRef false
  -- After the session, its connections can serve other sessions, which a late interrupt must not
  -- stop.
  let isActive ← Std.Mutex.new true
  try
    let mut skippedLayers := #[]
    for spec in s.layers do
      match ← s.openLayer spec with
      | .opened c => opened.modify (·.push c)
      | .missing => pure ()
      | .skipped => skippedLayers := skippedLayers.push spec
    let layers ← opened.get
    let session : RequestSession Kind Conn Info := {
      layerOps := s.layerOps
      layers
      skippedLayers
      owners := ← IO.mkRef {}
    }
    discard <| ServerTask.IO.mapTaskCheap (t := cancelTk.requestCancellationTask) fun _ =>
      isActive.atomically do
        if ← get then
          for c in layers do
            (s.layerOps.connectionOf c.conn).interrupt
    -- The interrupt misses a cancel request that came while the connections opened.
    CancellableM.checkCancelled
    act session
  catch e : IO.Error =>
    if isDamageError e then
      -- The statements of the session can still run after the error (`forInRows`), so no
      -- connection goes back to the pool.
      hasDamageError.set true
      for c in ← opened.get do
        let code ← (s.layerOps.connectionOf c.conn).errorCode
        if isDamageCode code then
          s.reportFailure c.spec c.stat? e (isLasting := isLastingDamageCode code)
    if errorCode? e == some ResultCode.interrupt then
      if ← cancelTk.wasCancelledByCancelRequest then
        throwThe RequestCancellation .requestCancelled
    throwThe IO.Error e
  finally
    isActive.atomically (set false)
    for c in ← opened.get do
      s.endLayer c (← hasDamageError.get)

section Testing

/-!
Only tests use the declarations of this section. The language server closes idle connections with
`startIdleTimer`.
-/

/-- Closes the connections that have been idle for at least `maxIdleMs` milliseconds. -/
public def closeIdle (s : LayeredStore Kind Conn Info) (maxIdleMs : Nat) : BaseIO Unit :=
  s.pool.closeIdle maxIdleMs

/-- The number of idle connections. -/
public def idleConnections (s : LayeredStore Kind Conn Info) : BaseIO Nat := s.pool.size

end Testing

end LayeredStore

namespace RequestSession

/--
The owner of `key`: the index of the first layer that holds it, with what it holds. Cached for the
session.
-/
public def findOwner? (s : RequestSession Kind Conn Info) (key : String)
    : IO (Option (LayerOwner Info)) := do
  if let some cached? := (← s.owners.get)[key]? then
    return cached?
  let mut result? := none
  for h : layerIndex in [0:s.layers.size] do
    if let some info ← s.layerOps.holds? s.layers[layerIndex].conn key then
      result? := some { layerIndex, info }
      break
  s.owners.modify (·.insert key result?)
  return result?

/--
Whether the layer with index `layerIndex` owns `key`: the row filter for data of `key` in that
layer.
-/
public def owns (s : RequestSession Kind Conn Info) (layerIndex : Nat) (key : String)
    : IO Bool := do
  let some owner ← s.findOwner? key
    | return false
  return owner.layerIndex == layerIndex

end RequestSession

end Lean.Server.Storage
