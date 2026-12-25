/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.SQLite
public import Init.Data.Ord.SInt
import Lean.PrivateName
import Init.Data.ToString.Name
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.While

/-!
# Schema of the reference index

The reference index consists of layers. Each layer is one SQLite file with the schema of this
module:

- **Base files** are read-only layers next to library directories, at
  `<libdir>/lean-index/core.db`. `lean --ilean-index` writes them.
- The **delta** is the mutable layer of one workspace copy. The watchdog writes it for the modules
  whose artifacts differ from the base files.
- The **live layer** is the mutable layer of one server session. File workers write the data of
  their open files into it.

`Schema.md` next to this file describes each table, column and index, and the rules that all
layers share. `Architecture.html` next to this file describes the architecture of the reference
index.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/-- `PRAGMA application_id` of all index files: `LEAN` in ASCII. -/
def applicationId : Int64 := 0x4C45414E

/--
`PRAGMA user_version` of all index files: the version of the format of the reference index, that
is, of the schema of its layers and of the rules of its indexers. Each change that gives other rows
for the same module artifact raises this version.
-/
public def formatVersion : Int64 := 1

/-- The kind of a layer. -/
public inductive LayerKind where
  /--
  The kind of a base file: a read-only layer of the reference index next to a library directory,
  which `lean --ilean-index` writes.
  -/
  | base
  /--
  The kind of the delta: the mutable layer of the reference index for one workspace copy. The
  watchdog writes the delta for the modules whose artifacts differ from the base files.
  -/
  | delta
  /--
  The kind of the live layer: the mutable layer of the reference index for one server session. File
  workers write the data of their open files into the live layer.
  -/
  | live
deriving Inhabited, BEq, Repr

/-- The id of a row of the table `name` in one layer. -/
public structure NameId where
  /-- The `id` of a row of the table `name` in one layer of the reference index. -/
  value : Int64
deriving BEq, Ord, Hashable, Repr, Inhabited

/-- The id of a row of the table `ident` in one layer. -/
public structure IdentId where
  /-- The `id` of a row of the table `ident` in one layer of the reference index. -/
  value : Int64
deriving BEq, Ord, Hashable, Repr, Inhabited

/-- The id of a row of the table `module` in one layer. -/
public structure ModuleId where
  /-- The `id` of a row of the table `module` in one layer of the reference index. -/
  value : Int64
deriving BEq, Ord, Hashable, Repr, Inhabited

/-- The id of a row of the table `library_dir` of the delta. -/
public structure LibraryDirId where
  /-- The `id` of a row of the table `library_dir` of the delta. -/
  value : Int64
deriving BEq, Ord, Hashable, Repr, Inhabited

/-- The row id of a symbol in `symbol_trigram` of one layer (`symbolRowId`). -/
public structure TrigramRowId where
  /-- The row id of a row of the table `symbol_trigram` in one layer of the reference index. -/
  value : Int64
deriving BEq, Ord, Hashable, Repr, Inhabited

public instance : ResultColumn NameId := ⟨fun s i => return ⟨← s.columnInt64 i⟩⟩

public instance : ResultColumn IdentId := ⟨fun s i => return ⟨← s.columnInt64 i⟩⟩

public instance : ResultColumn ModuleId := ⟨fun s i => return ⟨← s.columnInt64 i⟩⟩

public instance : ResultColumn LibraryDirId := ⟨fun s i => return ⟨← s.columnInt64 i⟩⟩

public instance : ResultColumn TrigramRowId := ⟨fun s i => return ⟨← s.columnInt64 i⟩⟩

/-- Creates the tables that all layers share. -/
def createCoreSchema (db : Connection) : IO Unit :=
  db.exec "\nCREATE TABLE name (\
    \n  id    INTEGER PRIMARY KEY,\
    \n  value TEXT NOT NULL UNIQUE\
    \n);\
    \nCREATE TABLE ident (\
    \n  id             INTEGER PRIMARY KEY,\
    \n  module_name_id INTEGER NOT NULL,\
    \n  name_id        INTEGER,\
    \n  local_number   INTEGER,\
    \n  CHECK ((name_id IS NULL) != (local_number IS NULL))\
    \n);\
    \nCREATE UNIQUE INDEX ident_constant ON ident (name_id, module_name_id)\
    \n  WHERE local_number IS NULL;\
    \nCREATE UNIQUE INDEX ident_local ON ident (module_name_id, local_number)\
    \n  WHERE name_id IS NULL;\
    \nCREATE TABLE ref (\
    \n  module_id      INTEGER NOT NULL,\
    \n  line           INTEGER NOT NULL,\
    \n  start_char     INTEGER NOT NULL,\
    \n  end_char       INTEGER NOT NULL,\
    \n  ident_id       INTEGER NOT NULL,\
    \n  is_def         INTEGER NOT NULL,\
    \n  parent_name_id INTEGER,\
    \n  PRIMARY KEY (module_id, line, start_char, end_char, ident_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE decl (\
    \n  module_id      INTEGER NOT NULL,\
    \n  name_id        INTEGER NOT NULL,\
    \n  start_line     INTEGER NOT NULL,\
    \n  start_char     INTEGER NOT NULL,\
    \n  end_line       INTEGER NOT NULL,\
    \n  end_char       INTEGER NOT NULL,\
    \n  sel_line       INTEGER,\
    \n  sel_start_char INTEGER,\
    \n  sel_end_char   INTEGER,\
    \n  CHECK ((sel_line IS NULL) = (sel_start_char IS NULL)\
    \n    AND (sel_line IS NULL) = (sel_end_char IS NULL)),\
    \n  PRIMARY KEY (module_id, name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE module_import (\
    \n  module_id        INTEGER NOT NULL,\
    \n  imported_name_id INTEGER NOT NULL,\
    \n  is_private       INTEGER NOT NULL,\
    \n  is_all           INTEGER NOT NULL,\
    \n  meta_kind        INTEGER NOT NULL,\
    \n  PRIMARY KEY (module_id, imported_name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE symbol (\
    \n  module_id     INTEGER NOT NULL,\
    \n  ident_id      INTEGER NOT NULL,\
    \n  trigram_rowid INTEGER NOT NULL,\
    \n  is_private    INTEGER NOT NULL,\
    \n  PRIMARY KEY (module_id, ident_id)\
    \n) WITHOUT ROWID;\
    \nCREATE VIRTUAL TABLE symbol_trigram USING fts5 (\
    \n  name, tokenize = 'trigram', detail = 'none', content = '', contentless_delete = 1\
    \n);\n"

/--
Creates the `module` table of a layer of the kind `kind`. The table gets the additional columns
of the live layer only if `kind` is `LayerKind.live`.
-/
def createModuleTable (db : Connection) (kind : LayerKind) : IO Unit :=
  let liveColumns :=
    if kind == .live then
      ",\
        \n  worker_id     INTEGER NOT NULL,\
        \n  doc_version   INTEGER NOT NULL"
    else
      ""
  db.exec s!"\nCREATE TABLE module (\
    \n  id            INTEGER PRIMARY KEY,\
    \n  name_id       INTEGER NOT NULL UNIQUE,\
    \n  content_hash  INTEGER{liveColumns}\
    \n);\n"

/-- Creates the tables that only the live layer has (`worker_final` and `live_state`). -/
def createLiveSchema (db : Connection) : IO Unit :=
  db.exec "\nCREATE TABLE worker_final (\
    \n  module_name_id INTEGER PRIMARY KEY,\
    \n  worker_id      INTEGER NOT NULL,\
    \n  version        INTEGER NOT NULL\
    \n);\
    \nCREATE TABLE live_state (\
    \n  id       INTEGER PRIMARY KEY CHECK (id = 0),\
    \n  rewrites INTEGER NOT NULL\
    \n);\
    \nINSERT INTO live_state VALUES (0, 0);\n"

/--
Creates the tables that only the delta has: the artifact records of the maintainer (`artifact`,
`library_dir`), and the state of the delta.
-/
def createDeltaSchema (db : Connection) : IO Unit :=
  db.exec "\nCREATE TABLE artifact (\
    \n  library_dir_id INTEGER NOT NULL,\
    \n  module_name_id INTEGER NOT NULL,\
    \n  inode          INTEGER NOT NULL,\
    \n  mtime_ns       INTEGER NOT NULL,\
    \n  size           INTEGER NOT NULL,\
    \n  content_hash   INTEGER NOT NULL,\
    \n  PRIMARY KEY (library_dir_id, module_name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE library_dir (\
    \n  id            INTEGER PRIMARY KEY,\
    \n  key           TEXT NOT NULL UNIQUE\
    \n);\
    \nCREATE TABLE delta_state (\
    \n  id                  INTEGER PRIMARY KEY CHECK (id = 0),\
    \n  rewrites            INTEGER NOT NULL,\
    \n  next_symbol_counter INTEGER NOT NULL,\
    \n  base_state          TEXT NOT NULL\
    \n);\
    \nINSERT INTO delta_state VALUES (0, 0, 0, '');\n"

/--
Creates the lookup indexes of the layer of `db`. The first build of a layer creates its lookup
indexes only at its end.
-/
public def createLookupIndexes (db : Connection) : IO Unit :=
  db.exec "\nCREATE INDEX IF NOT EXISTS ref_by_ident ON ref (ident_id, is_def);\
    \nCREATE INDEX IF NOT EXISTS module_import_by_imported_name ON module_import \
    (imported_name_id);\
    \nCREATE UNIQUE INDEX IF NOT EXISTS symbol_by_trigram_rowid ON symbol (trigram_rowid);\n"

/--
The row id of a symbol in `symbol_trigram`: `nameLength`, the length of the user-facing name of
the symbol, times `2^40`, plus `counter`, which keeps the row ids of names with the same length
apart. FTS5 returns its matches in the order of their row ids. So the symbol search reads the
shortest names of a layer first, without a sort, and can stop when it has enough matches of this
layer.
-/
public def symbolRowId (nameLength : Nat) (counter : Nat) : TrigramRowId :=
  ⟨Int64.ofNat (nameLength * 2 ^ 40 + counter % 2 ^ 40)⟩

/-- The user-facing name of the full name `name`: private names lose their private prefix. -/
public def userFacingName (name : String) : String :=
  let n := name.toName
  match privateToUserName? n with
  | some u => u.toString
  | none => name

/-- Creates the schema of a new layer of kind `kind`. -/
public def createSchema (db : Connection) (kind : LayerKind) : IO Unit := do
  db.withImmediateTransaction do
    createCoreSchema db
    createModuleTable db kind
    if kind == .delta then
      createDeltaSchema db
    -- The live layer is small and never has a first build.
    if kind == .live then
      createLiveSchema db
      createLookupIndexes db
    db.exec s!"PRAGMA application_id = {applicationId}"
    db.exec s!"PRAGMA user_version = {formatVersion}"

/--
Whether the layer of `db` has its lookup indexes, that is, whether the first build of this layer
is done.
-/
public def checkHasLookupIndexes (db : Connection) : IO Bool := do
  let n? ←
    db.queryInt64? "SELECT count(*) FROM sqlite_schema WHERE type = 'index' AND name IN \
      ('ref_by_ident', 'module_import_by_imported_name', 'symbol_by_trigram_rowid')"
  return n? == some 3

/-- Whether the file of `db` has a schema at all. -/
public def checkHasSchema (db : Connection) : IO Bool := do
  let some n ← db.queryInt64? "SELECT count(*) FROM sqlite_schema WHERE name = 'module'"
    | return false
  return n > 0

/--
Whether the header of the file of `db` marks this file as an index file of the current format
version (`formatVersion`).
-/
public def checkHasCurrentFormat (db : Connection) : IO Bool := do
  let app? ← db.queryInt64? "PRAGMA application_id"
  let version? ← db.queryInt64? "PRAGMA user_version"
  return app? == some applicationId && version? == some formatVersion

/--
Applies the settings of a connection to a mutable layer. `synchronous` is `NORMAL` for the delta
and `OFF` for the live layer, because a later watchdog deletes the live layer after a crash.
-/
public def configureMutable (db : Connection) (kind : LayerKind) (cacheKiB : Nat) : IO Unit := do
  db.setBusyTimeout 10000
  db.exec "PRAGMA journal_mode = WAL"
  -- Without a limit, the WAL keeps the size of its largest transaction, for example of a first
  -- build. Connections keep the WAL when they close (`Connection.openRaw`), and with a limit, the
  -- last one empties it.
  db.exec "PRAGMA journal_size_limit = 4194304"
  db.exec (if kind == .live then "PRAGMA synchronous = OFF" else "PRAGMA synchronous = NORMAL")
  db.exec s!"PRAGMA cache_size = -{cacheKiB}"
  -- With memory-mapped reads, a file that shrinks under a reader would crash it (`SIGBUS`).
  db.exec "PRAGMA mmap_size = 0"

/--
Compares the size of the file at `path` with the page count in its SQLite header times the page
size. They differ for a truncated file, or one that something other than SQLite wrote to. A file
that a producer renames over `path` after `db` opened also counts as inconsistent, once.
-/
def checkHasConsistentSize (db : Connection) (path : System.FilePath) : IO Bool := do
  let some pageCount ← db.queryInt64? "PRAGMA page_count"
    | return false
  let some pageSize ← db.queryInt64? "PRAGMA page_size"
    | return false
  let size := (← path.metadata).byteSize
  return size == (pageCount * pageSize).toUInt64

/--
The largest string, blob or row that a reader accepts from a base file, in bytes. Base files hold
names and short records, so a larger value comes from a damaged or hostile file.
-/
def baseValueLimit : UInt32 := 1048576

/--
The length limit of a string that a request looks for, a name or a symbol query, far below
`baseValueLimit`. A longer string finds nothing. A value above `baseValueLimit` then can only come
from a base file, so that `SQLITE_TOOBIG` stays a sign of damage (`isDamageCode`).
-/
public def maxQueryLength : Nat := 4096

/--
Opens the base file at `path` read-only and checks its format and size. A base file can be
untrusted, so the returned connection checks cells and limits the size of values. Another format
gives an error with the code `notADb`, and a wrong size one with `corrupt`, so that readers count
both as damage (`isDamageCode`).
-/
public def openBase (path : System.FilePath) : IO Connection := do
  let db ← Connection.open path (isReadOnly := true) (isImmutable := true)
  discard <| db.setLimit Limit.length baseValueLimit
  db.exec "PRAGMA cell_size_check = ON"
  db.exec "PRAGMA query_only = ON"
  db.exec "PRAGMA cache_size = -128"
  db.exec "PRAGMA mmap_size = 0"
  if !(← checkHasCurrentFormat db) then
    db.close
    throw <| .otherError ResultCode.notADb
      s!"{path} is not a reference index of format version {formatVersion}"
  if !(← checkHasConsistentSize db path) then
    db.close
    throw <|
      .otherError ResultCode.corrupt s!"{path} is damaged: its size does not match its page count"
  return db

/--
Opens the existing mutable layer of the kind `kind` at `path`, with a page cache of `cacheKiB` KiB,
and checks its format. Throws if the file is missing or has another format.
-/
public def openMutable (path : System.FilePath) (kind : LayerKind) (cacheKiB : Nat)
    : IO Connection := do
  let db ← Connection.open path (isCreatedIfMissing := false)
  configureMutable db kind cacheKiB
  if !(← checkHasCurrentFormat db) then
    db.close
    throw <| .userError s!"{path} is not a reference index of format version {formatVersion}"
  return db

end Lean.Server.ReferenceIndex
