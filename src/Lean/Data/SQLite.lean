/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.System.IO
public import Init.Data.ByteArray.Basic
public import Init.Data.SInt.Basic
public import Init.Data.Float
public import Init.While
import Init.Data.Range
import Init.Data.String.Basic
import Init.Data.String.Csimp
import Init.System.Uri
import Init.Data.ToString.Macro

/-!
A minimal binding to SQLite, which the language server uses for its reference index.

**Warning:** for a use case that can be security-sensitive, link SQLite separately instead of using
the copy in `Lean`. This copy changes only with Lean releases, so it gets security fixes late, and
its version, its build options and this binding serve the reference index. A separate copy does not
clash with this one, because this one has internal linkage. Do not open the same database file with
both copies in one process: on Unix, the file locks of SQLite do not work across two copies.

The C side (`src/library/sqlite.c`) includes the SQLite amalgamation with internal linkage, in
serialized threading mode. Connections and statements are external objects that close and finalize
themselves when the last reference goes away. `Connection.close` closes a connection earlier, and it
also finalizes the statements of the connection.

Several tasks can use one connection at the same time, each with its own statements. Only one task
can use a statement at a time: a step, the reads of its columns and a reset are separate calls, so
a second task that steps or resets the statement between them makes the first task read the values
of another row, or text that SQLite has freed.

Errors are `IO.Error.otherError code message`, where `code` is the extended SQLite result code.
-/

namespace Lean.SQLite

-- Primary SQLite result codes. The extended codes keep these values in their lowest byte.
namespace ResultCode
/-- `SQLITE_LOCKED` -/
public def locked : UInt32 := 6
/-- `SQLITE_INTERRUPT` -/
public def interrupt : UInt32 := 9
/-- `SQLITE_IOERR` -/
public def ioErr : UInt32 := 10
/-- `SQLITE_CORRUPT` -/
public def corrupt : UInt32 := 11
/-- `SQLITE_TOOBIG`: a string, a blob or a row is larger than `Limit.length`. -/
public def tooBig : UInt32 := 18
/-- `SQLITE_FULL` -/
public def full : UInt32 := 13
/-- `SQLITE_CANTOPEN` -/
public def cantOpen : UInt32 := 14
/-- `SQLITE_NOTADB` -/
public def notADb : UInt32 := 26
end ResultCode

/--
The primary SQLite result code of `e`, if `e` is an `IO.Error.otherError`, as each error of this
binding is. The runtime uses this constructor also for error numbers of the system that it does not
know, so `e` must come from a call of this binding.
-/
public def errorCode? : IO.Error → Option UInt32
  | .otherError code _ => some (code &&& 0xff)
  | _ => none

/-- Whether `e` is an SQLite error with the primary result code `code`. -/
public def isErrorCode (e : IO.Error) (code : UInt32) : Bool := errorCode? e == some code

/-- Whether `e` means that the file is damaged or is not an SQLite file. -/
public def isCorruptionError (e : IO.Error) : Bool :=
  isErrorCode e ResultCode.corrupt || isErrorCode e ResultCode.notADb

/-- The type behind `Connection`: an external object of the C side of the SQLite binding. -/
public opaque ConnectionImpl : NonemptyType.{0}

/-- A connection to an SQLite database. It closes when the last reference goes away. -/
public def Connection : Type := ConnectionImpl.type

public instance : Nonempty Connection := ConnectionImpl.property

/-- The type behind `Statement`: an external object of the C side of the SQLite binding. -/
public opaque StatementImpl : NonemptyType.{0}

/--
A prepared statement. It is finalized when the last reference goes away, or when its connection
closes (`Connection.close`).
-/
public def Statement : Type := StatementImpl.type

public instance : Nonempty Statement := StatementImpl.property

namespace OpenFlags
/-- `SQLITE_OPEN_READONLY` -/
public def readOnly : UInt32 := 0x1
/-- `SQLITE_OPEN_READWRITE` -/
public def readWrite : UInt32 := 0x2
/-- `SQLITE_OPEN_CREATE` -/
public def create : UInt32 := 0x4
end OpenFlags

/--
Opens the database at `uri` with the SQLite flags `flags`. `uri` is a file name or a `file:` URI.
All connections use serialized threading mode, defensive mode, `trusted_schema = OFF`, and no
views or triggers. They keep the WAL and the shared memory of a database in WAL mode when they
close (`SQLITE_FCNTL_PERSIST_WAL`), so these files go only when the caller deletes them.
-/
@[extern "lean_sqlite_open"]
public opaque Connection.openRaw (uri : @& String) (flags : UInt32) : IO Connection

/--
Sets the directory of SQLite's temporary files for this process, for example the files of the
sorter that builds an index. Without it, SQLite uses `SQLITE_TMPDIR`, `TMPDIR` or `/var/tmp`, which
can be a tmpfs. Only the first call has an effect, because SQLite reads the directory without a lock
when it creates some temporary files. Make this call before other threads use SQLite.
-/
@[extern "lean_sqlite_set_temp_directory"]
public opaque setTempDirectory (dir : @& String) : IO Unit

/--
Closes `db` and finalizes its statements, so the close releases the database file and its locks
also while statements of `db` still exist. Later uses of `db` fail. Later uses of its statements
fail, too, and their functions without an error result give default values: no columns, and `NULL`
for each column read. If another thread uses `db` or one of its statements at this time, or frees
one of its statements, the close happens when the call of that thread ends.
-/
@[extern "lean_sqlite_close"]
public opaque Connection.close (db : @& Connection) : IO Unit

/-- Runs all SQL statements in `sql`. -/
@[extern "lean_sqlite_exec"]
public opaque Connection.exec (db : @& Connection) (sql : @& String) : IO Unit

/--
Prepares the first statement in `sql`. Set `isPersistent` for statements that a caller keeps for
many uses.
-/
@[extern "lean_sqlite_prepare"]
public opaque Connection.prepare
    (db : @& Connection) (sql : @& String) (isPersistent : Bool := false)
    : IO Statement

/-- Sets the time that a statement waits for a lock that another connection holds. -/
@[extern "lean_sqlite_busy_timeout"]
public opaque Connection.setBusyTimeout (db : @& Connection) (ms : UInt32) : IO Unit

-- Identifiers of the run-time limits of a connection (`sqlite3_limit`).
namespace Limit
/-- `SQLITE_LIMIT_LENGTH`: the maximum size of a string, a blob or a row, in bytes. -/
public def length : UInt32 := 0
end Limit

/--
Sets the run-time limit `id` of `db` (see `Limit`) to `value`, which must be below `2 ^ 31`, and
returns the previous value. SQLite lowers a value above its compile-time maximum.
-/
@[extern "lean_sqlite_limit"]
public opaque Connection.setLimit (db : @& Connection) (id : UInt32) (value : UInt32)
    : BaseIO UInt32

/--
Stops the running statements of `db` with an `SQLITE_INTERRUPT` error. Safe on any thread, also
while another thread closes `db`.
-/
@[extern "lean_sqlite_interrupt"]
public opaque Connection.interrupt (db : @& Connection) : BaseIO Unit

/--
The primary result code of the last call on `db`. It is only defined right after a call that failed.
-/
@[extern "lean_sqlite_error_code"]
public opaque Connection.errorCode (db : @& Connection) : BaseIO UInt32

/-- The number of rows that the last `INSERT`, `UPDATE` or `DELETE` changed. -/
@[extern "lean_sqlite_changes"]
public opaque Connection.changes (db : @& Connection) : BaseIO UInt64

/-- The row id of the last successful `INSERT`. -/
@[extern "lean_sqlite_last_insert_rowid"]
public opaque Connection.lastInsertRowid (db : @& Connection) : BaseIO Int64

/-- Whether `db` is outside of an explicit transaction. -/
@[extern "lean_sqlite_get_autocommit"]
public opaque Connection.isAutocommit (db : @& Connection) : BaseIO Bool

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_int64"]
public opaque Statement.bindInt64 (stmt : @& Statement) (idx : UInt32) (v : Int64) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. SQLite stores NaN as `NULL`. -/
@[extern "lean_sqlite_bind_double"]
public opaque Statement.bindFloat (stmt : @& Statement) (idx : UInt32) (v : Float) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_text"]
public opaque Statement.bindText (stmt : @& Statement) (idx : UInt32) (v : @& String) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_blob"]
public opaque Statement.bindBlob (stmt : @& Statement) (idx : UInt32) (v : @& ByteArray) : IO Unit

/-- Binds the 1-based parameter `idx` to `NULL`. -/
@[extern "lean_sqlite_bind_null"]
public opaque Statement.bindNull (stmt : @& Statement) (idx : UInt32) : IO Unit

/-- Whether `stmt` does not change the database (`sqlite3_stmt_readonly`). -/
@[extern "lean_sqlite_stmt_readonly"]
public opaque Statement.isReadOnly (stmt : @& Statement) : BaseIO Bool

/--
Runs `stmt` to its next row. Returns `true` if a row is available, and `false` if `stmt` is done.
After an error, the statement is reset. A further call after `false` runs the statement again from
its start, so a statement that writes then writes a second time.
-/
@[extern "lean_sqlite_step"]
public opaque Statement.step (stmt : @& Statement) : IO Bool

/-- Resets `stmt` for another run. Keeps the bindings. -/
@[extern "lean_sqlite_reset"]
public opaque Statement.reset (stmt : @& Statement) : BaseIO Unit

@[extern "lean_sqlite_column_type"]
opaque Statement.columnTypeRaw (stmt : @& Statement) (idx : UInt32) : BaseIO UInt8

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_int64"]
public opaque Statement.columnInt64 (stmt : @& Statement) (idx : UInt32) : BaseIO Int64

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_double"]
public opaque Statement.columnFloat (stmt : @& Statement) (idx : UInt32) : BaseIO Float

/--
The value of the 0-based column `idx` of the current row. Invalid UTF-8 becomes replacement
characters.
-/
@[extern "lean_sqlite_column_text"]
public opaque Statement.columnText (stmt : @& Statement) (idx : UInt32) : BaseIO String

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_blob"]
public opaque Statement.columnBlob (stmt : @& Statement) (idx : UInt32) : BaseIO ByteArray

/--
The 64-bit integer that stands for `NULL` in the rows of `Statement.runInt64Rows`: the smallest one.
-/
public def nullInt64 : Int64 := Int64.minValue

/--
`rows` with the 64-bit integer `value` after it, in little-endian byte order. This builds the rows
of `Statement.runInt64Rows` value by value.
-/
@[inline]
public def pushInt64 (rows : ByteArray) (value : Int64) : ByteArray :=
  let bits := value.toUInt64
  rows.push bits.toUInt8 |>.push (bits >>> 8).toUInt8 |>.push (bits >>> 16).toUInt8
    |>.push (bits >>> 24).toUInt8 |>.push (bits >>> 32).toUInt8 |>.push (bits >>> 40).toUInt8
    |>.push (bits >>> 48).toUInt8 |>.push (bits >>> 56).toUInt8

@[extern "lean_sqlite_run_int64_rows"]
opaque Statement.runInt64RowsRaw (stmt : @& Statement) (ncols : UInt32) (rows : @& ByteArray)
  : IO Unit

/--
Runs `stmt` once for each row of `rows`, with the parameters `1` to `ncols` bound to the values of
that row, and resets `stmt` afterwards. `rows` holds the rows one after another, each as `ncols`
64-bit integers in little-endian byte order (`pushInt64`), where `nullInt64` stands for `NULL`.
This writes many rows in one call.

A row that fails ends the call with its error, and the rows before it stay written, as with one
call for each row. Throws a user error and writes nothing if `rows` does not hold whole rows.
-/
public def Statement.runInt64Rows (stmt : Statement) (ncols : UInt32) (rows : ByteArray)
    : IO Unit := do
  if ncols == 0 || rows.size % (8 * ncols.toNat) != 0 then
    throw <| .userError s!"{rows.size} bytes are not rows of {ncols} 64-bit integers"
  stmt.runInt64RowsRaw ncols rows

/--
Runs `stmt` for up to `maxRows` rows and reads the first `ncols` columns of each row as 64-bit
integers into one byte array: little-endian, row by row. The result is shorter if `stmt` is done
earlier. This reads many rows in one call.
-/
@[extern "lean_sqlite_step_int64_rows"]
public opaque Statement.stepInt64Rows (stmt : @& Statement) (ncols : UInt32) (maxRows : UInt32)
  : IO ByteArray

/-- Whether the 0-based column `idx` of the current row is `NULL`. -/
public def Statement.columnIsNull (stmt : Statement) (idx : UInt32) : BaseIO Bool := do
  return (← stmt.columnTypeRaw idx) == 5

/-- The value of the 0-based column `idx` of the current row, or `none` if it is `NULL`. -/
public def Statement.columnInt64? (stmt : Statement) (idx : UInt32) : BaseIO (Option Int64) := do
  if ← stmt.columnIsNull idx then
    return none
  return some (← stmt.columnInt64 idx)

/-- The value of the 0-based column `idx` of the current row, or `none` if it is `NULL`. -/
public def Statement.columnText? (stmt : Statement) (idx : UInt32) : BaseIO (Option String) := do
  if ← stmt.columnIsNull idx then
    return none
  return some (← stmt.columnText idx)

/-- The value of the 0-based column `idx` as a natural number. Negative values give `0`. -/
public def Statement.columnNat (stmt : Statement) (idx : UInt32) : BaseIO Nat := do
  return (← stmt.columnInt64 idx).toNatClampNeg

/-- The value of the 0-based column `idx` as a `Bool`: `false` for `0` and `NULL`. -/
public def Statement.columnBool (stmt : Statement) (idx : UInt32) : BaseIO Bool := do
  return (← stmt.columnInt64 idx) != 0

/-- Types whose values one column of a row holds. -/
public class ResultColumn (Column : Type) where
  /-- Reads the value of the 0-based column `idx` of the current row. -/
  read : Statement → UInt32 → BaseIO Column

public instance : ResultColumn Int64 := ⟨Statement.columnInt64⟩
public instance : ResultColumn Nat := ⟨Statement.columnNat⟩
public instance : ResultColumn Bool := ⟨Statement.columnBool⟩
public instance : ResultColumn Float := ⟨Statement.columnFloat⟩
public instance : ResultColumn String := ⟨Statement.columnText⟩
public instance : ResultColumn ByteArray := ⟨Statement.columnBlob⟩

/-- `NULL` gives `none`. -/
public instance {Column : Type} [ResultColumn Column] : ResultColumn (Option Column) where
  read stmt idx := do
    if ← stmt.columnIsNull idx then
      return none
    return some (← ResultColumn.read stmt idx)

/--
Types whose values consecutive columns of a row hold. A pair reads its components from left to
right, so a tuple reads one column after the other, and a structure can give its own instance.
-/
public class Row (Result : Type) where
  /-- The number of columns. -/
  width : Nat
  /-- Reads the value from the columns that start at the 0-based column `idx` of the current row. -/
  read : Statement → UInt32 → BaseIO Result

public instance (priority := low) {Column : Type} [ResultColumn Column] : Row Column :=
  ⟨1, ResultColumn.read⟩

public instance {First Rest : Type} [Row First] [Row Rest] : Row (First × Rest) where
  width := Row.width First + Row.width Rest
  read stmt idx := do
    let first ← Row.read stmt idx
    let rest ← Row.read stmt (idx + (Row.width First).toUInt32)
    return (first, rest)

/-- Reads the current row of `stmt` as a `Result`, from the 0-based column `first` on. -/
@[inline]
public def Statement.row
    (stmt : Statement) (Result : Type) [Row Result] (first : UInt32 := 0)
    : BaseIO Result :=
  Row.read stmt first

/-- A value for a statement parameter. -/
public inductive Value where
  /-- The SQL value `NULL` as the value of a statement parameter. -/
  | null
  /-- The 64-bit integer `v` as the value of a statement parameter. -/
  | int (v : Int64)
  /-- The floating-point number `v` as the value of a statement parameter. -/
  | float (v : Float)
  /-- The text `v` as the value of a statement parameter. -/
  | text (v : String)
  /-- The blob `v` as the value of a statement parameter. -/
  | blob (v : ByteArray)
deriving Inhabited

public instance : Coe String Value := ⟨.text⟩
public instance : Coe Int64 Value := ⟨.int⟩

/-- Converts `n` to an SQLite integer. Values beyond the range of `Int64` wrap around. -/
public def Value.ofNat (n : Nat) : Value := .int (Int64.ofNat n)

/-- Converts `b` to the SQLite integer `0` or `1`. -/
public def Value.ofBool (b : Bool) : Value := .int (if b then 1 else 0)

/--
Converts an optional value to the value of a statement parameter: `NULL` for `none`, and `f inner`
for `some inner`.
-/
public def Value.ofOption {Inner : Type} (f : Inner → Value) : Option Inner → Value
  | none => .null
  | some inner => f inner

/-- Binds the 1-based parameter `idx` to `v`. -/
public def Statement.bind (stmt : Statement) (idx : UInt32) : Value → IO Unit
  | .null => stmt.bindNull idx
  | .int v => stmt.bindInt64 idx v
  | .float v => stmt.bindFloat idx v
  | .text v => stmt.bindText idx v
  | .blob v => stmt.bindBlob idx v

/--
Binds the parameters `1` to `vs.size` to `vs`. A further parameter of `stmt` keeps the value of its
last binding, or is `NULL` without one.
-/
public def Statement.bindAll (stmt : Statement) (vs : Array Value) : IO Unit := do
  for h : i in [0:vs.size] do
    stmt.bind (i + 1).toUInt32 vs[i]

/-- Resets `stmt`, binds `vs`, and runs it to the end. Resets `stmt` again afterwards. -/
public def Statement.run (stmt : Statement) (vs : Array Value := #[]) : IO Unit := do
  stmt.reset
  stmt.bindAll vs
  try
    while ← stmt.step do
      pure ()
  finally
    stmt.reset

/-- Resets `stmt`, binds `vs`, and calls `f` for each row. Resets `stmt` again afterwards. -/
@[specialize]
public def Statement.forEachRow (stmt : Statement) (vs : Array Value) (f : Statement → IO Unit)
    : IO Unit := do
  stmt.reset
  stmt.bindAll vs
  try
    while ← stmt.step do
      f stmt
  finally
    stmt.reset

/--
Resets `stmt`, binds `vs`, and calls `f` on the first row if there is one. Resets `stmt` again
afterwards.
-/
@[specialize]
public def Statement.firstRow?
    {Result : Type} (stmt : Statement) (vs : Array Value) (f : Statement → IO Result)
    : IO (Option Result) := do
  stmt.reset
  stmt.bindAll vs
  try
    if ← stmt.step then
      return some (← f stmt)
    return none
  finally
    stmt.reset

/--
Builds a `file:` URI for `path`, with the query `immutable=1` for `isImmutable`. SQLite interprets
the URI because all connections open with `SQLITE_OPEN_URI`. A relative `path` is resolved against
the current directory, because a `file:` URI from `System.Uri.pathToUri` is always absolute.
-/
def fileUri (path : System.FilePath) (isImmutable : Bool) : IO String := do
  let path ← if path.isAbsolute then pure path else (· / path) <$> IO.currentDir
  let uri := System.Uri.pathToUri path
  return if isImmutable then uri ++ "?immutable=1" else uri

/--
Opens the database file at `path`. With `isReadOnly`, the connection cannot change the file. With
`isCreatedIfMissing`, a connection that can change the file creates the file if it does not exist.
With `isImmutable`, SQLite takes no locks and ignores `-wal` files, which is only correct for files
that never change.
-/
public def Connection.open
    (path : System.FilePath) (isReadOnly : Bool := false)
    (isCreatedIfMissing : Bool := !isReadOnly) (isImmutable : Bool := false)
    : IO Connection := do
  let flags :=
    (if isReadOnly then OpenFlags.readOnly else OpenFlags.readWrite)
      ||| (if isCreatedIfMissing && !isReadOnly then OpenFlags.create else 0)
  Connection.openRaw (← fileUri path isImmutable) flags

/-- Prepares `sql`, binds `vs` and runs it to the end. -/
public def Connection.run (db : Connection) (sql : String) (vs : Array Value := #[]) : IO Unit := do
  let stmt ← db.prepare sql
  stmt.run vs

/-- Runs a query that returns one integer, for example a `PRAGMA`. -/
public def Connection.queryInt64? (db : Connection) (sql : String) (vs : Array Value := #[])
    : IO (Option Int64) := do
  let stmt ← db.prepare sql
  stmt.firstRow? vs (·.columnInt64 0)

/--
Runs `act` in a transaction that starts with `BEGIN IMMEDIATE`. Commits if `act` succeeds and
rolls back otherwise.
-/
@[specialize]
public def Connection.withImmediateTransaction
    {Result : Type} (db : Connection) (act : IO Result)
    : IO Result := do
  db.exec "BEGIN IMMEDIATE"
  try
    let r ← act
    db.exec "COMMIT"
    return r
  catch e =>
    -- Also after a failed `COMMIT`, which leaves the transaction open.
    if !(← db.isAutocommit) then
      try db.exec "ROLLBACK" catch _ => pure ()
    throw e

/-- Runs `act` in a read transaction, so that all its reads see one state of the file. -/
@[specialize]
public def Connection.withReadTransaction
    {Result : Type} (db : Connection) (act : IO Result)
    : IO Result := do
  db.exec "BEGIN"
  try
    act
  finally
    try db.exec "COMMIT" catch _ => pure ()

section Testing

/-! Only tests use the declarations of this section. -/

/-- `SQLITE_ERROR` -/
public def ResultCode.error : UInt32 := 1

/-- `SQLITE_BUSY` -/
public def ResultCode.busy : UInt32 := 5

/-- `SQLITE_CONSTRAINT` -/
public def ResultCode.constraint : UInt32 := 19

/-- Sets all parameters to `NULL`. -/
@[extern "lean_sqlite_clear_bindings"]
public opaque Statement.clearBindings (stmt : @& Statement) : BaseIO Unit

/-- The number of columns in the result of `stmt`. -/
@[extern "lean_sqlite_column_count"]
public opaque Statement.columnCount (stmt : @& Statement) : BaseIO UInt32

/-- The storage class of a column value. -/
public inductive ColumnType where
  /-- The SQLite storage class `INTEGER` of a column value. -/
  | integer
  /-- The SQLite storage class `REAL` of a column value. -/
  | float
  /-- The SQLite storage class `TEXT` of a column value. -/
  | text
  /-- The SQLite storage class `BLOB` of a column value. -/
  | blob
  /-- The SQLite storage class `NULL` of a column value. -/
  | null
deriving Inhabited, BEq, Repr

/-- The storage class of the 0-based column `idx` of the current row. -/
public def Statement.columnType (stmt : Statement) (idx : UInt32) : BaseIO ColumnType := do
  match ← stmt.columnTypeRaw idx with
  | 1 => return .integer
  | 2 => return .float
  | 3 => return .text
  | 4 => return .blob
  | _ => return .null

/-- Opens a private in-memory database. -/
public def Connection.openMemory : IO Connection :=
  Connection.openRaw ":memory:" (OpenFlags.readWrite ||| OpenFlags.create)

end Testing

end Lean.SQLite
