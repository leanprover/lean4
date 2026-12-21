import Lean.Data.SQLite

/-!
Tests file operations under open handles, which Windows restricts and which the reference index of
the language server needs: the replacement of a file under its readers, and the removal of a
database right after the close of its connection. The readers are SQLite connections and
`IO.FS.readBinFileShared`, which open their files with delete sharing on Windows.

This file is a temporary check for CI on Windows.
-/

open Lean SQLite

def check (msg : String) (b : Bool) : IO Unit := do
  if !b then
    throw <| .userError s!"check failed: {msg}"

/-- The number of rows in each test database, so that the database has many pages. -/
def rowCount : Nat := 3000

/-- Creates a database at `path` with `rowCount` rows that start with `value`. -/
def createDatabase (path : System.FilePath) (value : String) : IO Unit := do
  let db ← Connection.open path
  db.exec "CREATE TABLE t (x TEXT)"
  let ins ← db.prepare "INSERT INTO t VALUES (?)"
  let filler := "".pushn '.' 100
  db.exec "BEGIN"
  for i in [0:rowCount] do
    ins.run #[.text s!"{value} {i} {filler}"]
  db.exec "COMMIT"
  db.close

/-- The first word of the first row of the database of `db`. This reads one page of the table. -/
def readFirst (db : Connection) : IO String := do
  let stmt ← db.prepare "SELECT substr(x, 1, instr(x, ' ') - 1) FROM t LIMIT 1"
  let some value ← stmt.firstRow? #[] (·.columnText 0)
    | throw <| .userError "the database has no row"
  return value

/--
The first words of all rows of the database of `db`, if they are equal, with the number of rows.
This reads all pages of the table.
-/
def readAll (db : Connection) : IO String := do
  let stmt ←
    db.prepare
      "SELECT min(substr(x, 1, instr(x, ' ') - 1)), max(substr(x, 1, instr(x, ' ') - 1)), count(*) \
       FROM t"
  let some row ← stmt.firstRow? #[] (·.row (String × String × Nat))
    | throw <| .userError "the database has no row"
  let (first, last, count) := row
  if first != last then
    throw <| .userError s!"mixed rows: {first} and {last}"
  return s!"{first} ({count} rows)"

/--
`IO.FS.replaceFile` replaces a database while connections read it, as a new base file of the
reference index replaces an old one. Each connection keeps the data of the file that it opened, also
for pages that it reads after the replacement, and a new connection reads the new file.
-/
def replaceUnderReaders : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "base.db"
    let tmp := dir / "base.db.tmp"
    createDatabase path "first"
    let reader1 ← Connection.open path (isReadOnly := true) (isImmutable := true)
    check "the first reader before the replacement" ((← readFirst reader1) == "first")
    createDatabase tmp "second"
    IO.FS.replaceFile tmp path
    check "the temporary file is gone" !(← tmp.pathExists)
    let reader2 ← Connection.open path (isReadOnly := true) (isImmutable := true)
    check "the second reader before the next replacement" ((← readFirst reader2) == "second")
    createDatabase tmp "third"
    IO.FS.replaceFile tmp path
    let reader3 ← Connection.open path (isReadOnly := true) (isImmutable := true)
    IO.println s!"readers after two replacements: {← readAll reader1}, {← readAll reader2}, \
      {← readAll reader3}"
    reader1.close
    reader2.close
    reader3.close
    IO.println s!"files after the closes: {(← dir.readDir).map (·.fileName)}"

/-- Whether `content` has `size` bytes that all equal `byte`. -/
def isUniform (content : ByteArray) (size : Nat) (byte : UInt8) : Bool :=
  content.size == size && content.data.all (· == byte)

/--
`IO.FS.replaceFile` replaces a file again and again while another thread reads it with
`IO.FS.readBinFileShared`, as a build replaces module artifacts under the language server. Each read
gives one of the two contents as a whole. The replacements go on until there are 200 of them and
the reader got 20 contents in that time, so that reads and replacements really overlap. A read can
fail while the file is replaced, and the replacement itself never fails.
-/
def replaceDuringSharedReads : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "artifact.bin"
    let tmp := dir / "artifact.bin.tmp"
    let small := ByteArray.mk (Array.replicate 100000 1)
    let large := ByteArray.mk (Array.replicate 150000 2)
    IO.FS.writeBinFile path small
    let isStopped ← IO.mkRef false
    let goodReads ← IO.mkRef 0
    let reader ← IO.asTask (prio := .dedicated) do
      while !(← isStopped.get) do
        match ← (IO.FS.readBinFileShared path).toBaseIO with
        | .ok content =>
          if !(isUniform content 100000 1 || isUniform content 150000 2) then
            throw <| .userError s!"a read gave a mixed content of {content.size} bytes"
          goodReads.modify (· + 1)
        | .error _ => pure ()
    -- The reader thread must be at work before the first replacement.
    while (← goodReads.get) == 0 do
      if ← IO.hasFinished reader then
        break
      IO.sleep 1
    let readsBefore ← goodReads.get
    let start ← IO.monoMsNow
    let mut replacements := 0
    repeat
      let readsDuring := (← goodReads.get) - readsBefore
      if replacements ≥ 200 && readsDuring ≥ 20 then
        break
      if ← IO.hasFinished reader then
        break
      if (← IO.monoMsNow) - start > 120000 then
        isStopped.set true
        throw <| .userError s!"only {readsDuring} reads during {replacements} replacements"
      IO.FS.writeBinFile tmp (if replacements % 2 == 0 then large else small)
      IO.FS.replaceFile tmp path
      replacements := replacements + 1
    isStopped.set true
    discard <| IO.ofExcept reader.get
    IO.println "replacements during shared reads: each read gave one whole content"

/--
After the close of a connection, its database can be removed at once, with its directory, and a
new database can take its path, as the maintainer of the reference index does with a damaged delta.
The statements of the connection still exist then.
-/
def removeAfterClose : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let sub := dir / "index"
    let path := sub / "delta.db"
    for round in [0:2] do
      IO.FS.createDir sub
      let db ← Connection.open path
      db.exec "PRAGMA journal_mode = WAL"
      db.exec "CREATE TABLE t (x TEXT)"
      let ins ← db.prepare "INSERT INTO t VALUES (?)" (isPersistent := true)
      ins.run #[.text "a"]
      ins.run #[.text "b"]
      -- A statement in the middle of its rows.
      let sel ← db.prepare "SELECT x FROM t"
      check "a row" (← sel.step)
      db.close
      -- The WAL and the shared memory stay after a close (`SQLITE_FCNTL_PERSIST_WAL`).
      let names := (← sub.readDir).map (·.fileName) |>.qsort (· < ·)
      for name in names do
        IO.FS.removeFile (sub / name)
      IO.FS.removeDir sub
      check "the directory is gone" !(← sub.pathExists)
      check "the statements of the closed connection fail"
        (!(← sel.step.toBaseIO).isOk && !(← (ins.run #[.text "c"]).toBaseIO).isOk)
      IO.println s!"round {round}: removed {names} and the directory after the close"

def main : IO Unit := do
  replaceUnderReaders
  replaceDuringSharedReads
  removeAfterClose
