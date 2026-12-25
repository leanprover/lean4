/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.SQLite
import Init.Data.ToString.Macro
import Init.While

/-!
# Storage basics

Small helpers for the SQLite storage of the language server: file stats that show whether a file
was replaced, the result codes that mean a damaged database, the deletion of files and of a database
with its side files, statements that must not write, and loops over the rows of a statement.
-/

namespace Lean.Server.Storage
open Lean.SQLite

/-- The stat of a file, to find out if it was replaced or changed in place. -/
public structure FileStat where
  /--
  The id of the file of this stat (`IO.FS.Metadata.fileId`). Another id at the same path shows that
  the file was replaced.
  -/
  fileId : UInt64
  /-- The time of the last change of the file of this stat (`IO.FS.Metadata.modified`). -/
  modified : IO.FS.SystemTime
  /-- The size of the file of this stat in bytes (`IO.FS.Metadata.byteSize`). -/
  size : UInt64
deriving Inhabited, BEq, Repr

/-- The stat in the metadata `m` of a file. -/
public def FileStat.ofMetadata (m : IO.FS.Metadata) : FileStat := {
  fileId := m.fileId
  modified := m.modified
  size := m.byteSize
}

/-- Reads the stat of the file at `path`. Returns `none` if it cannot be read, for each reason. -/
public def FileStat.tryRead? (path : System.FilePath) : BaseIO (Option FileStat) := do
  return (← path.metadata.toBaseIO).toOption.map FileStat.ofMetadata

/--
The result of `act`, or `none` if it fails because a file or directory does not exist. Throws other
errors, which can be temporary, for example a lack of file handles.
-/
public def ifExists? {Result : Type} (act : IO Result) : IO (Option Result) := do
  try
    return some (← act)
  catch e =>
    if e matches .noFileOrDirectory .. then
      return none
    throw e

/-- Reads the stat of the file at `path`, or `none` if it does not exist. Throws other errors. -/
public def FileStat.read? (path : System.FilePath) : IO (Option FileStat) :=
  ifExists? do return .ofMetadata (← path.metadata)

/--
The columns of the stat in a table: file id, modification time in nanoseconds since the Unix epoch,
and size.
-/
public def FileStat.columns (s : FileStat) : Array Value :=
  let mtimeNs := s.modified.sec * 1000000000 + s.modified.nsec.toNat
  #[.int s.fileId.toInt64, .int (Int64.ofInt mtimeNs), .int s.size.toInt64]

/-- Reads a stat from the three columns of `FileStat.columns`. -/
public instance : Row FileStat where
  width := 3
  read stmt idx := do
    let (fileId, mtimeNs, size) ← Row.read (Result := Int64 × Int64 × Int64) stmt idx
    return {
      fileId := fileId.toUInt64
      modified := {
        sec := mtimeNs.toInt / 1000000000
        nsec := (mtimeNs.toInt % 1000000000).toNat.toUInt32
      }
      size := size.toUInt64
    }

/--
Whether the result code `code` means that a database file is damaged or cannot be read. A value
above the length limit of a connection (`SQLITE_TOOBIG`) counts as damage: readers lower that
limit for files that they do not trust.
-/
public def isDamageCode (code : UInt32) : Bool :=
  code == ResultCode.corrupt || code == ResultCode.notADb || code == ResultCode.ioErr
    || code == ResultCode.tooBig

/--
Whether the result code `code` means that a database file is damaged for good: it stays so until a
producer replaces the file. An I/O error (`SQLITE_IOERR`) is damage for `isDamageCode`, but it can
pass, for example on a network file system, so it is no lasting damage.
-/
public def isLastingDamageCode (code : UInt32) : Bool :=
  isDamageCode code && code != ResultCode.ioErr

/--
Whether `e` is an SQLite error whose result code means that a database file is damaged for good
(`isLastingDamageCode`).
-/
public def isLastingDamageError (e : IO.Error) : Bool :=
  match errorCode? e with
  | some code => isLastingDamageCode code
  | none => false

/--
Whether `e` is an SQLite error whose result code means that a database file is damaged or cannot be
read (`isDamageCode`).
-/
public def isDamageError (e : IO.Error) : Bool :=
  match errorCode? e with
  | some code => isDamageCode code
  | none => false

/-- Deletes the file at `path` if it exists. -/
public def removeFileIfExists (path : System.FilePath) : IO Unit := do
  try
    IO.FS.removeFile path
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

/--
Resets `stmt` after `e`, unless `e` is a damage error (`isDamageError`). The reset of a statement
gives its connection the code of that statement, so it would hide the code of a damage that a
statement inside a loop over the rows of `stmt` found. The next run resets `stmt` first.
-/
def resetAfterError (stmt : Statement) (e : IO.Error) : BaseIO Unit := do
  if ! isDamageError e then
    stmt.reset

/--
Runs `stmt` with `values` and collects `f` of each row. Resets `stmt` before and after, but not after
a damage error, whose code its connection keeps.
-/
public def collectRows
    {Result : Type} (stmt : Statement) (values : Array Value) (f : Statement → IO Result)
    : IO (Array Result) := do
  let mut result := #[]
  stmt.reset
  stmt.bindAll values
  try
    while ← stmt.step do
      result := result.push (← f stmt)
  catch e =>
    resetAfterError stmt e
    throw e
  stmt.reset
  return result

/--
Steps through the rows of `stmt` and passes `read` of each row to `f`, until `f` returns `.done`.
-/
partial def forInRowsLoop
    {Elem Acc : Type}
    (stmt : Statement) (read : Statement → IO Elem) (f : Elem → Acc → IO (ForInStep Acc))
    (acc : Acc)
    : IO Acc := do
  if !(← stmt.step) then
    return acc
  match ← f (← read stmt) acc with
  | .done acc => return acc
  | .yield acc =>
    -- A tail call, so that `acc` has no second reference and `f` changes its arrays in place.
    forInRowsLoop stmt read f acc

/--
Runs `stmt` with `values` and passes `read` of each row to `f`, as `ForIn.forIn` does. Resets `stmt`
before and after, also when the loop stops early, but not after a damage error, whose code its
connection keeps.
-/
public def forInRows
    {Elem Acc : Type}
    (stmt : Statement) (values : Array Value) (read : Statement → IO Elem) (init : Acc)
    (f : Elem → Acc → IO (ForInStep Acc))
    : IO Acc := do
  stmt.reset
  stmt.bindAll values
  let acc ←
    try
      forInRowsLoop stmt read f init
    catch e =>
      resetAfterError stmt e
      throw e
  stmt.reset
  return acc

/--
Deletes the files of the SQLite database at `path`: the database, its WAL and its shared memory.
The database goes first: SQLite deletes a leftover WAL when it opens a new, empty database at
`path`, but a database without its WAL can lack committed pages. Only this function deletes the WAL
and the shared memory: connections keep them when they close (`Connection.openRaw`), so a
connection to a deleted database never deletes the files of a new database at `path`.

On Windows, a process that still holds a connection to the deleted database must not use this
connection after it opens a new database at `path`. SQLite finds the shared memory of a database by
its path there, so the old and the new connections share one shared memory, which then describes
the new database. The connections to the deleted database then fail or read wrong rows. The new
database stays intact while no connection writes the deleted one.
-/
public def removeDatabase (path : System.FilePath) : IO Unit := do
  removeFileIfExists path
  removeFileIfExists (path.toString ++ "-wal")
  removeFileIfExists (path.toString ++ "-shm")

/-- Prepares the persistent statement `sql` on `db`. -/
public def preparePersistent (db : Connection) (sql : String) : IO Statement :=
  db.prepare sql (isPersistent := true)

/--
Prepares the persistent statement `sql` on `db`. Throws a user error if the statement can change the
database of `db` (`Statement.isReadOnly`).
-/
public def prepareReadOnly (db : Connection) (sql : String) : IO Statement := do
  let stmt ← preparePersistent db sql
  if !(← stmt.isReadOnly) then
    throw <| .userError s!"a statement of a reader changes the database: {sql}"
  return stmt

end Lean.Server.Storage
