import Lean.Data.SQLite

/-!
Shows how file operations behave on the platform of the test in cases where Windows can differ
from POSIX systems: a replacement under a plain file handle, lock calls on a handle while a lock
call waits on the same handle, the kinds of the errors of `IO.FS.readBinFileShared`, reads during
replacements, a replacement of a read-only file, paths with characters outside ASCII, the removal
of an open database, and a database in WAL mode that is removed and created again under a reader.
The expected output is the one of Linux, so on another platform the test fails
exactly where the platform differs, and its output shows the difference.

This file is a temporary check for CI on Windows.
-/

open IO FS

/-- The constructor of an `IO.Error`, without its fields, which hold paths of temporary files. -/
def errorKind (e : IO.Error) : String :=
  match e with
  | .alreadyExists .. => "alreadyExists"
  | .otherError .. => "otherError"
  | .resourceBusy .. => "resourceBusy"
  | .resourceVanished .. => "resourceVanished"
  | .unsupportedOperation .. => "unsupportedOperation"
  | .hardwareFault .. => "hardwareFault"
  | .unsatisfiedConstraints .. => "unsatisfiedConstraints"
  | .illegalOperation .. => "illegalOperation"
  | .protocolError .. => "protocolError"
  | .timeExpired .. => "timeExpired"
  | .interrupted .. => "interrupted"
  | .noFileOrDirectory .. => "noFileOrDirectory"
  | .invalidArgument .. => "invalidArgument"
  | .permissionDenied .. => "permissionDenied"
  | .resourceExhausted .. => "resourceExhausted"
  | .inappropriateType .. => "inappropriateType"
  | .noSuchThing .. => "noSuchThing"
  | .unexpectedEof => "unexpectedEof"
  | .userError .. => "userError"

/-- The result of `act` as a text: `ok`, or the kind of its error. -/
def outcome (act : IO Unit) : BaseIO String := do
  match ← act.toBaseIO with
  | .ok () => return "ok"
  | .error e => return s!"error ({errorKind e})"

/--
`IO.FS.replaceFile` while a handle of `IO.FS.Handle.mk` holds the old file. On Windows, such a
handle does not share delete access, so the documentation of `replaceFile` says that it fails.
-/
def replaceUnderPlainHandle : IO Unit :=
  withTempDir fun dir => do
    let dst := dir / "dst.txt"
    let src := dir / "src.txt"
    writeFile dst "old"
    writeFile src "new"
    let h ← Handle.mk dst .read
    IO.println s!"replace under a plain handle: {← outcome (replaceFile src dst)}"
    IO.println s!"the handle reads: {← h.readToEnd}"

/--
info: replace under a plain handle: ok
the handle reads: old
-/
#guard_msgs in
#eval replaceUnderPlainHandle

/-- Waits for `task` for at most `limitMs` milliseconds. Returns whether it finished. -/
def finishesWithin (task : Task α) (limitMs : Nat) : BaseIO Bool := do
  for _ in [0:limitMs / 10] do
    if ← IO.hasFinished task then
      return true
    IO.sleep 10
  IO.hasFinished task

/--
`tryLock` and `unlock` on a handle while a `lock` call of another thread waits on the same handle.
The maintainer of the reference index never does this: it waits for its lock with `tryLock` in a
loop, on the assumption that Windows makes the other calls wait for the pending `lock`.
-/
def lockCallsDuringPendingLock : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "test.lock"
    let holder ← Handle.mk path .append
    holder.lock (exclusive := true)
    let h ← Handle.mk path .append
    let pendingLock ← IO.asTask (prio := .dedicated) (h.lock (exclusive := true))
    IO.sleep 300
    IO.println s!"the lock call waits: {!(← IO.hasFinished pendingLock)}"
    let tryLock ← IO.asTask (prio := .dedicated) h.tryLock
    let tryLockReturns ← finishesWithin tryLock 2000
    IO.println s!"tryLock on the same handle returns at once: {tryLockReturns}"
    let unlock ← IO.asTask (prio := .dedicated) h.unlock
    let unlockReturns ← finishesWithin unlock 2000
    IO.println s!"unlock on the same handle returns at once: {unlockReturns}"
    holder.unlock
    IO.println s!"all calls end after the holder unlocks: \
      {(← finishesWithin pendingLock 10000) && (← finishesWithin tryLock 10000)
        && (← finishesWithin unlock 10000)}"
    IO.println s!"tryLock: {tryLock.get.toOption}"
    discard <| h.unlock.toBaseIO

/--
info: the lock call waits: true
tryLock on the same handle returns at once: true
unlock on the same handle returns at once: true
all calls end after the holder unlocks: true
tryLock: (some false)
-/
#guard_msgs in
#eval lockCallsDuringPendingLock

/-- The kinds of the errors of `IO.FS.readBinFileShared` for paths that are no readable file. -/
def sharedReadErrors : IO Unit :=
  withTempDir fun dir => do
    IO.println s!"missing file: {← outcome (discard <| readBinFileShared (dir / "missing"))}"
    IO.println s!"missing directory: \
      {← outcome (discard <| readBinFileShared (dir / "missing" / "file"))}"
    IO.println s!"directory: {← outcome (discard <| readBinFileShared dir)}"

/--
info: missing file: error (noFileOrDirectory)
missing directory: error (noFileOrDirectory)
directory: error (inappropriateType)
-/
#guard_msgs in
#eval sharedReadErrors

/--
The kinds of the errors of `IO.FS.readBinFileShared` while another thread replaces the file 300
times with `IO.FS.replaceFile`, and the outcome of the replacements.
-/
def readsDuringReplacements : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "artifact.bin"
    let tmp := dir / "artifact.bin.tmp"
    let content := ByteArray.mk (Array.replicate 200000 7)
    writeBinFile path content
    let isStopped ← IO.mkRef false
    let reader ← IO.asTask (prio := .dedicated) do
      let mut kinds : Array String := #[]
      while !(← isStopped.get) do
        if let .error e ← (readBinFileShared path).toBaseIO then
          if !kinds.contains (errorKind e) then
            kinds := kinds.push (errorKind e)
      return kinds.qsort (· < ·)
    let mut replaceErrors : Array String := #[]
    for _ in [0:300] do
      writeBinFile tmp content
      if let .error e ← (replaceFile tmp path).toBaseIO then
        if !replaceErrors.contains (errorKind e) then
          replaceErrors := replaceErrors.push (errorKind e)
    isStopped.set true
    IO.println s!"kinds of read errors: {← IO.ofExcept reader.get}"
    IO.println s!"kinds of replace errors: {replaceErrors}"

/--
info: kinds of read errors: #[]
kinds of replace errors: #[]
-/
#guard_msgs in
#eval readsDuringReplacements

/--
`IO.FS.replaceFile` onto a file without write access. On Windows, such a file has the read-only
attribute, which a rename does not replace without a further flag.
-/
def replaceReadOnlyTarget : IO Unit :=
  withTempDir fun dir => do
    let dst := dir / "dst.txt"
    let src := dir / "src.txt"
    writeFile dst "old"
    writeFile src "new"
    IO.setAccessRights dst { user := { read := true } }
    IO.println s!"replace a read-only file: {← outcome (replaceFile src dst)}"
    -- So that the temporary directory can be removed.
    discard <| (IO.setAccessRights dst { user := { read := true, write := true } }).toBaseIO
    IO.println s!"content: {← readFile dst}"

/--
info: replace a read-only file: ok
content: new
-/
#guard_msgs in
#eval replaceReadOnlyTarget

/--
`IO.FS.replaceFile` and `IO.FS.readBinFileShared` with characters outside ASCII in the names of the
source, the target and their directory.
-/
def nonAsciiPaths : IO Unit :=
  withTempDir fun dir => do
    let sub := dir / "größe 源 ω"
    createDir sub
    let dst := sub / "ziel é.txt"
    let src := sub / "quelle ü.txt"
    writeFile dst "old"
    writeFile src "new"
    IO.println s!"replace: {← outcome (replaceFile src dst)}"
    let readNew : IO Unit := do
      if String.fromUTF8? (← readBinFileShared dst) != some "new" then
        throw <| .userError "wrong content"
    IO.println s!"shared read: {← outcome readNew}"
    IO.println s!"files: {(← sub.readDir).map (·.fileName)}"

/--
info: replace: ok
shared read: ok
files: #[ziel é.txt]
-/
#guard_msgs in
#eval nonAsciiPaths

open Lean SQLite in
/--
The removal of a database file while its connection is open and a statement is in the middle of its
rows, as an error path of `lean --ilean-index` does with its temporary file.
-/
def removeOpenDatabase : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "tmp.db"
    let db ← Connection.open path
    db.exec "CREATE TABLE t (x); INSERT INTO t VALUES (1), (2), (3)"
    let stmt ← db.prepare "SELECT x FROM t"
    discard stmt.step
    IO.println s!"remove the open database: {← outcome (removeFile path)}"
    IO.println s!"the path exists: {← path.pathExists}, files: {(← dir.readDir).map (·.fileName)}"
    IO.println s!"the open statement reads on: {← outcome (discard stmt.step)}"
    db.close
    IO.println s!"files after the close: {(← dir.readDir).map (·.fileName)}"

/--
info: remove the open database: ok
the path exists: false, files: #[]
the open statement reads on: ok
files after the close: #[]
-/
#guard_msgs in
#eval removeOpenDatabase

open Lean SQLite in
/-- The smallest and the largest value and the number of rows of the table `t` of `db`. -/
def readSummary (db : Connection) : BaseIO String := do
  let summary : IO String := do
    let stmt ← db.prepare "SELECT min(x), max(x), count(*) FROM t"
    let some row ← stmt.firstRow? #[] (·.row (Nat × Nat × Nat))
      | throw <| .userError "no row"
    return s!"{row}"
  match ← summary.toBaseIO with
  | .ok text => return text
  | .error e => return s!"error ({errorKind e}: {e})"

open Lean SQLite in
/-- Creates a database in WAL mode at `path` with 2000 rows of `value`. -/
def createWalDatabase (path : System.FilePath) (value : Nat) : IO Connection := do
  let db ← Connection.open path
  db.exec "PRAGMA journal_mode = WAL"
  db.exec "CREATE TABLE t (x INTEGER)"
  let ins ← db.prepare "INSERT INTO t VALUES (?)"
  for _ in [0:2000] do
    ins.run #[.ofNat value]
  return db

open Lean SQLite in
/--
A database in WAL mode that is removed and created again at the same path while a reader holds the
old database, as the maintainer of the reference index does with a damaged delta. Each step prints
its outcome, so that the output shows which removal fails and whether the old and the new database
stay apart. On Windows, SQLite finds the shared memory of a database by its file name.
-/
def recreateWalDatabaseUnderReader : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "delta.db"
    let writer ← createWalDatabase path 1
    let reader ← Connection.open path (isReadOnly := true)
    IO.println s!"the reader before the removal: {← readSummary reader}"
    writer.close
    for suffix in #["", "-wal", "-shm"] do
      let file : System.FilePath := path.toString ++ suffix
      IO.println s!"remove delta.db{suffix}: {← outcome (removeFile file)}, \
        exists after: {← file.pathExists}"
    match ← (createWalDatabase path 2).toBaseIO with
    | .error e => IO.println s!"create again: error ({errorKind e}: {e})"
    | .ok writer2 =>
      IO.println "create again: ok"
      IO.println s!"the old reader: {← readSummary reader}"
      IO.println s!"the new writer: {← readSummary writer2}"
      let reader2 ← Connection.open path (isReadOnly := true)
      IO.println s!"a new reader: {← readSummary reader2}"
      IO.println s!"a further write: {← outcome (writer2.run "INSERT INTO t VALUES (3)")}"
      IO.println s!"the old reader after it: {← readSummary reader}"
      IO.println s!"a new reader after it: {← readSummary reader2}"
      let integrity ← writer2.prepare "PRAGMA integrity_check"
      let result ← (integrity.firstRow? #[] (·.columnText 0)).toBaseIO
      IO.println s!"integrity of the new database: {result.toOption}"
      reader2.close
      writer2.close
    reader.close
    IO.println s!"files at the end: {(← dir.readDir).map (·.fileName) |>.qsort (· < ·)}"

/--
info: the reader before the removal: (1, (1, 2000))
remove delta.db: ok, exists after: false
remove delta.db-wal: ok, exists after: false
remove delta.db-shm: ok, exists after: false
create again: ok
the old reader: (1, (1, 2000))
the new writer: (2, (2, 2000))
a new reader: (2, (2, 2000))
a further write: ok
the old reader after it: (1, (1, 2000))
a new reader after it: (2, (3, 2001))
integrity of the new database: (some (some ok))
files at the end: #[delta.db, delta.db-shm, delta.db-wal]
-/
#guard_msgs in
#eval recreateWalDatabaseUnderReader
