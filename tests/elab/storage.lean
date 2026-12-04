import Lean.Server.Storage
import Lean.Server.Test.Basic

/-!
Tests the storage utilities of the language server: file stats and their columns, damage codes,
read-only statements, the deletion of databases with their side files, the pool of idle resources
with its timer, and intern tables with their sweep.
-/

open Lean Server Storage SQLite Test

/-- A stat goes into its columns and comes back from them. A missing file has no stat. -/
def statColumns : IO Unit :=
  withTestDir fun d => do
    let f := d.path / "f"
    IO.FS.writeFile f "x"
    let some stat ← FileStat.tryRead? f
      | throw <| .userError "no stat"
    check "size" (stat.size == 1)
    check "no stat of a missing file" (← FileStat.tryRead? (d.path / "missing")).isNone
    let db ← Connection.open (d.path / "s.db")
    db.exec "CREATE TABLE s (inode INTEGER, mtime_ns INTEGER, size INTEGER)"
    db.run "INSERT INTO s VALUES (?, ?, ?)" stat.columns
    let read? ← (← db.prepare "SELECT * FROM s").firstRow? #[] (·.row FileStat)
    check "stat columns" (read? == some stat)
    db.close

in_test_run
#guard_msgs in
#eval statColumns

-- Damage of a file lasts, a busy database does not.
#guard isDamageCode ResultCode.corrupt && ! isDamageCode ResultCode.busy

/-- A statement of a reader must not write. -/
def readOnlyStatements : IO Unit :=
  withTestDir fun d => do
    let db ← Connection.open (d.path / "r.db")
    db.exec "CREATE TABLE t (x INTEGER)"
    discard <| prepareReadOnly db "SELECT x FROM t"
    try
      discard <| prepareReadOnly db "INSERT INTO t VALUES (1)"
    catch e =>
      IO.println e
    db.close

in_test_run
/-- info: a statement of a reader changes the database: INSERT INTO t VALUES (1) -/
#guard_msgs in
#eval readOnlyStatements

/--
The side files of WAL mode go with their database. A database that does not exist is no error.
-/
def removedDatabases : IO Unit :=
  withTestDir fun d => do
    let db ← Connection.open (d.path / "r.db")
    db.exec "CREATE TABLE t (x INTEGER)"
    db.close
    IO.FS.writeFile (d.path / "r.db-wal") ""
    IO.FS.writeFile (d.path / "r.db-shm") ""
    removeDatabase (d.path / "r.db")
    removeDatabase (d.path / "never-created.db")
    IO.println s!"files left: {(← d.path.readDir).map (·.fileName)}"

in_test_run
/-- info: files left: #[] -/
#guard_msgs in
#eval removedDatabases

/--
The pool keeps up to `maxIdle` resources of a key and closes the others at once. It gives back the
resource that was returned last, and `closeIdle` closes the resources that were idle for long
enough.
-/
def poolLimits : IO Unit := do
  let closed ← IO.mkRef (#[] : Array Nat)
  let p ← Pool.new (fun n => closed.modify (·.push n)) (maxIdle := 2)
  check "empty" (← p.take? "a").isNone
  p.give "a" 1
  p.give "a" 2
  p.give "a" 3
  p.give "b" 4
  IO.println s!"closed over the limit: {← closed.get}"
  IO.println s!"taken: {← p.take? "a"}"
  IO.println s!"idle: {← p.size}"
  IO.sleep 20
  p.closeIdle (maxIdleMs := 10)
  IO.println s!"closed when idle: {← closed.get}"
  IO.println s!"idle: {← p.size}"

in_test_run
/--
info: closed over the limit: #[3]
taken: (some 2)
idle: 2
closed when idle: #[3, 1, 4]
idle: 0
-/
#guard_msgs in
#eval poolLimits

/-- Many threads take and give back at the same time, and the pool stays within its limit. -/
def poolContention : IO Unit := do
  let p ← Pool.new (fun (_ : Nat) => pure ()) (maxIdle := 4)
  let tasks ←
    (List.range 8).mapM fun i =>
      IO.asTask (prio := .dedicated) do
        for j in [0:200] do
          match ← p.take? "k" with
          | some a => p.give "k" a
          | none => p.give "k" (i * 1000 + j)
  for t in tasks do
    IO.ofExcept t.get
  check "bounded under contention" ((← p.size) ≤ 4)

in_test_run
#guard_msgs in
#eval poolContention

/-- The timer closes idle resources, and a cancel stops it. -/
def poolTimer : IO Unit := do
  let closed ← IO.mkRef (#[] : Array Nat)
  let p ← Pool.new (fun n => closed.modify (·.push n)) (maxIdle := 4)
  let timer ← p.startIdleTimer (maxIdleMs := 0) (periodMs := 5)
  p.give "a" 1
  waitUntil "the timer closes the resource" do return !(← closed.get).isEmpty
  timer.cancel
  timer.wait
  IO.println s!"closed by the timer: {← closed.get}"

in_test_run
/-- info: closed by the timer: #[1] -/
#guard_msgs in
#eval poolTimer

/-- An intern table in a database. -/
structure TestTable where
  db : Connection
  table : InternTable

/-- An intern table `name` in a new database at `path`, with a table `use` of two columns of ids. -/
def openInternTable (path : System.FilePath) : IO TestTable := do
  let db ← Connection.open path
  db.exec "CREATE TABLE name (id INTEGER PRIMARY KEY, value TEXT NOT NULL UNIQUE);\
    CREATE TABLE use (name_id INTEGER, other_id INTEGER)"
  return { db, table := ← InternTable.new db "name" }

/-- The columns of `use`, for which the sweep keeps entries. -/
def uses : Array IdColumn :=
  #[{ table := "use", column := "name_id" }, { table := "use", column := "other_id" }]

/-- A string gets one id, and the sweep removes the entries that no column uses. -/
def internAndSweep : IO Unit :=
  withTestDir fun d => do
    let { db, table := t } ← openInternTable (d.path / "t.db")
    let a ← t.intern "a"
    let b ← t.intern "b"
    check "same string, same id" ((← t.intern "a") == a && a != b)
    let foundB? ← t.findId? "b"
    let foundC? ← t.findId? "c"
    check "lookup" (foundB? == some b && foundC? == none)
    let c ← t.intern "c"
    db.run "INSERT INTO use VALUES (?, NULL), (NULL, ?)" #[.int a, .int c]
    db.withImmediateTransaction (t.sweep uses)
    let ids ← ["a", "b", "c"].mapM t.findId?
    IO.println s!"kept after the sweep: {ids == [some a, none, some c]}"
    db.close

in_test_run
/-- info: kept after the sweep: true -/
#guard_msgs in
#eval internAndSweep

/--
A sweep over more entries than one chunk of 4,096 rows, with ids in many bytes of its bitmap. In the
mark phase, `name_id` holds more values than one chunk, and `other_id` exactly one chunk.
-/
def sweepOfManyEntries : IO Unit :=
  withTestDir fun d => do
    let { db, table := t } ← openInternTable (d.path / "t.db")
    let count := 10000
    db.withImmediateTransaction do
      let ids ← (Array.range count).mapM fun i => t.intern s!"many-{i}"
      for h : i in [0:ids.size] do
        if i % 2 == 0 then
          db.run "INSERT INTO use VALUES (?, NULL)" #[.int ids[i]]
        else if i < 8192 then
          db.run "INSERT INTO use VALUES (NULL, ?)" #[.int ids[i]]
    let counts ← db.queryInt64? "SELECT count(name_id) * 100000 + count(other_id) FROM use"
    check "5,000 and 4,096 values" (counts == some 500004096)
    db.withImmediateTransaction (t.sweep uses)
    let kept ← (Array.range count).filterM fun i => return (← t.findId? s!"many-{i}").isSome
    check "exactly the used entries stay"
      (kept == (Array.range count).filter fun i => i % 2 == 0 || i < 8192)
    db.close

in_test_run
#guard_msgs in
#eval sweepOfManyEntries
