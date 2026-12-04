import Lean.Server.Storage
import Lean.Server.Test.Basic

/-!
Tests the layered store with a toy schema: precedence and ownership, the fixed state that a session
reads from a mutable layer, pooled connections, replaced and damaged immutable files, errors that
pass, layers that count as empty, a mutable layer that is created again, interrupts on cancellation,
sessions of a request that is cancelled already, and a cancellation that comes after its session.
-/

open Lean Server Storage SQLite Test System

inductive Kind where
  | mutable
  | immutable
deriving Inhabited, BEq, Repr

structure Conn where
  db : Connection
  get : Statement

/--
Layers with the tables `item` and `ready`. A layer without a `ready` row counts as empty. `opened`
counts the connections, and `connectError?` holds an error for the next connection to an immutable
layer.
-/
def ops (opened : IO.Ref Nat) (connectError? : IO.Ref (Option IO.Error))
    : LayerOps Kind Conn Int64 where
  isImmutable k := k == .immutable
  connect spec := do
    if spec.kind == .immutable then
      if let some e ← connectError?.swap none then
        throw e
    opened.modify (· + 1)
    let db ←
      if spec.kind == .immutable then
        Connection.open spec.path (isReadOnly := true) (isImmutable := true)
      else
        Connection.open spec.path (isCreatedIfMissing := false)
    return { db, get := ← prepareReadOnly db "SELECT value FROM item WHERE key = ?" }
  connectionOf c := c.db
  startRequestSession _ c := do return (← c.db.queryInt64? "SELECT count(*) FROM ready") != some 0
  holds? c key := c.get.firstRow? #[.text key] (·.columnInt64 0)

def fill (db : Connection) (items : List (String × Int64)) : IO Unit := do
  db.exec "CREATE TABLE IF NOT EXISTS item (key TEXT PRIMARY KEY, value INTEGER);\
    CREATE TABLE IF NOT EXISTS ready (x INTEGER)"
  for (k, v) in items do
    db.run "INSERT OR REPLACE INTO item VALUES (?, ?)" #[.text k, .int v]
  db.exec "INSERT INTO ready VALUES (1)"

/-- Writes an immutable layer to a temporary file and renames it to `path`, as producers do. -/
def writeImmutable (path : FilePath) (items : List (String × Int64)) : IO Unit := do
  let tmp := path.addExtension "tmp"
  let db ← Connection.open tmp
  fill db items
  db.close
  -- The store can hold `path` open, and then only `replaceFile` works on Windows.
  IO.FS.replaceFile tmp path

/-- Creates the mutable layer at `path` in WAL mode and returns a connection of its writer. -/
def createMutable (path : FilePath) (items : List (String × Int64)) : IO Connection := do
  let w ← Connection.open path
  w.exec "PRAGMA journal_mode = WAL"
  fill w items
  return w

/-- A store over the mutable layer `m.db` and the immutable layer `i.db`. -/
structure ToyStore where
  store : LayeredStore Kind Conn Int64
  mutablePath : FilePath
  immutablePath : FilePath
  /-- The connection of the writer of the mutable layer. -/
  writer : Connection
  /-- The number of connections that the store opened. -/
  opened : IO.Ref Nat
  /-- The file names of the layers whose errors the store reported, in order. -/
  errors : IO.Ref (Array String)
  /-- An error for the next connection to the immutable layer. -/
  connectError? : IO.Ref (Option IO.Error)

/--
Runs `act` with a store whose mutable layer holds `a = 1` and whose immutable layer holds `a = 2`
and `b = 3`.
-/
def withToyStore (act : ToyStore → IO Unit) : IO Unit :=
  withTestDir fun d => do
    let mutablePath := d.path / "m.db"
    let immutablePath := d.path / "i.db"
    let writer ← createMutable mutablePath [("a", 1)]
    writeImmutable immutablePath [("a", 2), ("b", 3)]
    let opened ← IO.mkRef 0
    let errors ← IO.mkRef #[]
    let connectError? ← IO.mkRef none
    let store ←
      LayeredStore.new (ops opened connectError?)
        #[{ kind := .mutable, path := mutablePath }, { kind := .immutable, path := immutablePath }]
        fun spec _ => errors.modify (·.push (spec.path.fileName.getD ""))
    act { store, mutablePath, immutablePath, writer, opened, errors, connectError? }

/-- A session of `t` that nobody cancels. -/
def ToyStore.session
    {Result : Type} (t : ToyStore) (act : Storage.RequestSession Kind Conn Int64 → IO Result)
    : IO Result :=
  uncancelled <| t.store.withRequestSession fun s => monadLift (act s)

/-- The owner of `key` in a new session of `t`, as the index of its layer and its value. -/
def ToyStore.readOwner (t : ToyStore) (key : String) : IO String :=
  t.session fun s => do
    let some o ← s.findOwner? key
      | return "none"
    return s!"layer {o.layerIndex} with {o.info}"

/-- The layer with the lowest index that holds a key owns it, and the row filter keeps its rows. -/
def precedence : IO Unit :=
  withToyStore fun t => do
    IO.println s!"owners: {← t.readOwner "a"}, {← t.readOwner "b"}, {← t.readOwner "c"}"
    let owns ← t.session fun s => return #[← s.owns 0 "a", ← s.owns 1 "a"]
    IO.println s!"rows of a kept in layers 0 and 1: {owns}"

in_test_run
/--
info: owners: layer 0 with 1, layer 1 with 3, none
rows of a kept in layers 0 and 1: #[true, false]
-/
#guard_msgs in
#eval precedence

/-- A session reads one state of a mutable layer, and its connections go back to the pool. -/
def sessionState : IO Unit :=
  withToyStore fun t => do
    let during? ←
      t.session fun s => do
        t.writer.run "INSERT INTO item VALUES ('y', 5)"
        s.findOwner? "y"
    IO.println s!"a write during a session, in the session: {during?.isSome}, \
      in the next one: {← t.readOwner "y"}"
    IO.println s!"idle connections: {← t.store.idleConnections}, opened: {← t.opened.get}"

in_test_run
/--
info: a write during a session, in the session: false, in the next one: layer 0 with 5
idle connections: 2, opened: 2
-/
#guard_msgs in
#eval sessionState

/--
A session opens a replaced immutable file again. A damaged one is skipped and reported once, until a
producer replaces it.
-/
def replacedAndDamagedFiles : IO Unit :=
  withToyStore fun t => do
    writeImmutable t.immutablePath [("b", 30)]
    IO.println s!"replaced: {← t.readOwner "b"}"
    IO.FS.writeFile (t.immutablePath.addExtension "tmp") "not a database"
    IO.FS.replaceFile (t.immutablePath.addExtension "tmp") t.immutablePath
    let damaged ← t.session fun s => return (s.layers.size, s.skippedLayers.size)
    let again ← t.session fun s => return s.layers.size
    IO.println s!"damaged: layers {damaged.1} and {again}, skipped layers {damaged.2}, \
      reports {← t.errors.get}"
    writeImmutable t.immutablePath [("b", 4)]
    IO.println s!"repaired: {← t.readOwner "b"}"

in_test_run
/--
info: replaced: layer 1 with 30
damaged: layers 1 and 1, skipped layers 1, reports #[i.db]
repaired: layer 1 with 4
-/
#guard_msgs in
#eval replacedAndDamagedFiles

/--
An error that is no damage, such as a lack of file handles, can pass: the next session tries the
immutable file again, although its stat did not change. While the error stays, the store reports it
once, and it reports an error with another text again.
-/
def passingErrors : IO Unit :=
  withToyStore fun t => do
    t.connectError?.set (some (.userError "too many open files"))
    let layers ← t.session fun s => return s.layers.size
    IO.println s!"layers with an error: {layers}, reports: {← t.errors.get}"
    for _ in [0:2] do
      t.connectError?.set (some (.userError "too many open files"))
      discard <| t.session fun s => return s.layers.size
    IO.println s!"the same error in two more sessions: reports {← t.errors.get}"
    t.connectError?.set (some (.userError "permission denied"))
    discard <| t.session fun s => return s.layers.size
    IO.println s!"another error: reports {← t.errors.get}"
    IO.println s!"next session: {← t.readOwner "b"}"

in_test_run
/--
info: layers with an error: 1, reports: #[i.db]
the same error in two more sessions: reports #[i.db]
another error: reports #[i.db, i.db]
next session: layer 1 with 3
-/
#guard_msgs in
#eval passingErrors

/-- A mutable layer without a `ready` row counts as empty, and the session lists it as skipped. -/
def emptyMutableLayer : IO Unit :=
  withToyStore fun t => do
    t.writer.exec "DELETE FROM ready"
    let r ← t.session fun s => return (s.layers.size, s.skippedLayers.map (·.path.fileName))
    IO.println s!"layers: {r.1}, skipped: {r.2}"

in_test_run
/-- info: layers: 1, skipped: #[(some m.db)] -/
#guard_msgs in
#eval emptyMutableLayer

/--
A cancellation of the request interrupts the running statement of the session, which then ends with
`RequestCancellation`. The statement runs before the cancellation, because SQLite ignores an
interrupt while no statement runs, and it would never end without the interrupt.
-/
def interruptOnCancel : IO Unit :=
  withToyStore fun t => do
    let cancelTk ← RequestCancellationToken.new
    let r ←
      CancellableM.run cancelTk <| t.store.withRequestSession fun s => do
        let some l := s.layers[0]?
          | return "no layer"
        let st ←
          l.conn.db.prepare
            "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) SELECT x FROM c"
        discard <| st.step
        cancelTk.cancelByCancelRequest
        let deadline := (← IO.monoMsNow) + 60000
        while (← IO.monoMsNow) < deadline do
          discard <| st.step
        return "not interrupted"
    IO.println s!"session: \
      {match r with
      | .ok msg => msg
      | .error _ => "cancelled"}"
    IO.println s!"next session: {← t.readOwner "a"}"

in_test_run
/--
info: session: cancelled
next session: layer 0 with 1
-/
#guard_msgs in
#eval interruptOnCancel

/--
Runs a statement that never ends on the connection of layer 0 in a session with `tk`, cancels
`cancelled` after the first step, and steps on for 500 ms.
-/
def stepAfterCancel (t : ToyStore) (tk cancelled : RequestCancellationToken) : IO String := do
  let r ←
    CancellableM.run tk <| t.store.withRequestSession fun s => do
      let some l := s.layers[0]?
        | return "no layer"
      let st ←
        l.conn.db.prepare
          "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) SELECT x FROM c"
      discard <| st.step
      cancelled.cancelByCancelRequest
      let deadline := (← IO.monoMsNow) + 500
      while (← IO.monoMsNow) < deadline do
        discard <| st.step
      st.reset
      return "not interrupted"
  return match r with
    | .ok msg => msg
    | .error _ => "cancelled"

/--
A cancellation after the end of its session does not interrupt a later session on the same pooled
connection. The cancellation of the running session itself interrupts it within the same time.
-/
def lateCancel : IO Unit :=
  withToyStore fun t => do
    let ended ← RequestCancellationToken.new
    discard <| CancellableM.run ended <| t.store.withRequestSession fun _ => return ()
    let openedBefore ← t.opened.get
    let late ← stepAfterCancel t (← RequestCancellationToken.new) ended
    let running ← RequestCancellationToken.new
    let own ← stepAfterCancel t running running
    IO.println s!"cancel of an ended session: {late}, same connections: \
      {(← t.opened.get) == openedBefore}"
    IO.println s!"cancel of the running session: {own}"

in_test_run
/--
info: cancel of an ended session: not interrupted, same connections: true
cancel of the running session: cancelled
-/
#guard_msgs in
#eval lateCancel

/--
After a damage error, the session closes its connections instead of giving them back to the pool,
because their statements can still run. A layer whose connection does not report the damage is not
reported.
-/
def damageErrorClosesConnections : IO Unit :=
  withToyStore fun t => do
    let r ←
      (t.session fun _ => throw (IO.Error.otherError ResultCode.corrupt "damaged")
        : IO Unit).toBaseIO
    IO.println s!"session: {if r.isOk then "ok" else "fails"}, idle connections: \
      {← t.store.idleConnections}, reports: {← t.errors.get}"
    IO.println s!"next session: {← t.readOwner "a"}, idle connections: {← t.store.idleConnections}"

in_test_run
/--
info: session: fails, idle connections: 0, reports: #[]
next session: layer 0 with 1, idle connections: 2
-/
#guard_msgs in
#eval damageErrorClosesConnections

/-- A session of a request that is cancelled already opens no connection and does not run `act`. -/
def cancelledSession : IO Unit :=
  withToyStore fun t => do
    let tk ← RequestCancellationToken.new
    tk.cancelByCancelRequest
    let r ← CancellableM.run tk <| t.store.withRequestSession fun _ => return "ran"
    IO.println s!"session: \
      {match r with
      | .ok msg => msg
      | .error _ => "cancelled"}\
      , \
      connections opened: {← t.opened.get}"

in_test_run
/-- info: session: cancelled, connections opened: 0 -/
#guard_msgs in
#eval cancelledSession

/--
A mutable layer that its writer deletes and creates again is a new file, which the next session
reads instead of a pooled connection to the old one.
-/
def recreatedMutableLayer : IO Unit :=
  withToyStore fun t => do
    IO.println s!"before: {← t.readOwner "a"}"
    -- On Windows, an open connection keeps the files of the layer.
    t.store.closeIdle (maxIdleMs := 0)
    t.writer.close
    removeDatabase t.mutablePath
    let w ← createMutable t.mutablePath [("a", 9)]
    IO.println s!"created again: {← t.readOwner "a"}"
    w.close

in_test_run
/--
info: before: layer 0 with 1
created again: layer 0 with 9
-/
#guard_msgs in
#eval recreatedMutableLayer
