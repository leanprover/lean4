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
import Init.Data.Range

/-!
# Intern tables

An intern table stores each string once and gives it an integer id, so that other tables refer to
the string by its id. The table has this form:

```
CREATE TABLE <table> (id INTEGER PRIMARY KEY, value TEXT NOT NULL UNIQUE)
```

Rewrites of the rows that use the ids leave entries that no row uses any more.
`InternTable.sweep` removes them: it reads each column that holds ids once, marks the ids in a
bitmap, and deletes the entries without a mark.
-/

namespace Lean.Server.Storage
open Lean.SQLite

/-- A column of a table that holds ids of an intern table. -/
public structure IdColumn where
  /-- The name of the table whose column `IdColumn.column` holds ids of an intern table. -/
  table : String
  /-- The name of the column of the table `IdColumn.table` that holds ids of an intern table. -/
  column : String

/--
An intern table of a database. Not for concurrent use. It keeps no cache: an owner that caches ids
decides how long they stay valid.
-/
public structure InternTable where
  /-- The connection to the database that holds the intern table. -/
  db : Connection
  /-- The name of the intern table in its database. -/
  table : String
  /-- The statement that reads the id of a string from the intern table. -/
  selectId : Statement
  /-- The statement that adds a string to the intern table. -/
  insertValue : Statement

namespace InternTable

/-- The number of rows that `InternTable.sweep` reads at a time. -/
def chunkRows : UInt32 := 4096

/-- Reads the little-endian 64-bit integer at `pos` of a result of `Statement.stepInt64Rows`. -/
def int64At (b : ByteArray) (pos : Nat) : Int64 := Id.run do
  let mut value : UInt64 := 0
  for i in [0:8] do
    value := value ||| b[pos + i]!.toUInt64 <<< (8 * i).toUInt64
  return value.toInt64

/-- The intern table `table` of `db`. The table must exist. -/
public def new (db : Connection) (table : String) : IO InternTable := do
  return {
    db
    table
    selectId := ← db.prepare s!"SELECT id FROM {table} WHERE value = ?" (isPersistent := true)
    insertValue := ← db.prepare s!"INSERT INTO {table} (value) VALUES (?)" (isPersistent := true)
  }

/-- The id of `s`, if the intern table `t` holds it. -/
public def findId? (t : InternTable) (s : String) : IO (Option Int64) :=
  t.selectId.firstRow? #[.text s] (·.columnInt64 0)

/-- The id of `s` in the intern table `t`. Adds `s` if `t` does not hold it. -/
public def intern (t : InternTable) (s : String) : IO Int64 := do
  if let some id ← t.findId? s then
    return id
  t.insertValue.run #[.text s]
  t.db.lastInsertRowid

/--
Deletes the entries of the intern table `t` whose id none of the columns `refs` holds. `refs` must
list every column that holds ids of `t`: the sweep deletes an entry that only other columns use. It
reads each column once and needs no index on it. Its memory is one bit for each id up to the
largest id, for example 125 KB for one million ids.

Run it in a write transaction: otherwise, a write during the sweep can add a row that uses an entry
that the sweep then deletes. Afterwards, ids that a caller cached can belong to deleted entries, so
the caller forgets them.
-/
public def sweep (t : InternTable) (refs : Array IdColumn) : IO Unit := do
  -- The table assigns the ids from 1 up. The write transaction prevents new entries, so no entry
  -- gets an id larger than `maxId` during the sweep.
  let maxId := ((← t.db.queryInt64? s!"SELECT max(id) FROM {t.table}").getD 0).toNatClampNeg
  -- Bit `id % 8` of byte `id / 8` marks the id `id`. Only this function holds `marked`, so `set!`
  -- changes it in place.
  let mut marked := ByteArray.mk (Array.replicate (maxId / 8 + 1) 0)
  -- The mark phase: marks the ids that the columns of `refs` hold.
  for { table, column } in refs do
    let stmt ← t.db.prepare s!"SELECT {column} FROM {table} WHERE {column} IS NOT NULL"
    repeat
      -- Up to `chunkRows` values, each as 8 bytes. A shorter chunk is the last one.
      let chunk ← stmt.stepInt64Rows 1 chunkRows
      let mut i := 0
      while i + 8 ≤ chunk.size do
        let id := (int64At chunk i).toNatClampNeg
        -- A value larger than `maxId` refers to no entry and has no bit. A negative value, which is
        -- no id, becomes 0, and no entry has the id 0.
        if id ≤ maxId then
          marked := marked.set! (id / 8) (marked[id / 8]! ||| (1 <<< (id % 8).toUInt8))
        i := i + 8
      if chunk.size < chunkRows.toNat * 8 then
        break
    stmt.reset
  -- The sweep phase. It collects the unused ids first and deletes them after `sel` is done, so that
  -- the deletes do not change the table while `sel` reads it.
  let del ← t.db.prepare s!"DELETE FROM {t.table} WHERE id = ?"
  let sel ← t.db.prepare s!"SELECT id FROM {t.table}"
  let mut unused := #[]
  repeat
    let chunk ← sel.stepInt64Rows 1 chunkRows
    let mut i := 0
    while i + 8 ≤ chunk.size do
      let id := (int64At chunk i).toNatClampNeg
      -- The write transaction keeps all ids at most `maxId`. An entry with a larger id could only
      -- come from a write that breaks this contract, so the sweep keeps it.
      if id ≤ maxId && marked[id / 8]! &&& (1 <<< (id % 8).toUInt8) == 0 then
        unused := unused.push id
      i := i + 8
    if chunk.size < chunkRows.toNat * 8 then
      break
  sel.reset
  for id in unused do
    del.run #[Value.ofNat id]

end InternTable

end Lean.Server.Storage
