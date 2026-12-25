/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
public import Lean.Server.ReferenceIndex.Fence
public import Lean.Server.Storage.InternTable
public import Lean.Server.Storage.Basic
public import Lean.Data.Lsp.Internal
public import Lean.Data.Lsp.Extra
public import Init.Data.Ord.SInt
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Length
import Init.Data.String.Search
import Init.While

/-!
# Statements

This module holds the SQL for the data of a layer of the reference index. `Schema.lean` creates the
tables, and `Schema.md` describes them. Other modules read and write the rows through five
structures, as typed rows: the indexer through `WriteStatements`, the live writer through
`LiveStatements`, the maintainer through `HashStatements` and, for the artifact records of the
delta, `RecordStatements`, and the reader through `ReadStatements`.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp Lean.Server.Storage

/-- A range in four columns: start line, start character, end line and end character. -/
public instance : Row Lsp.Range where
  width := 4
  read stmt idx := do
    return ⟨
      ⟨← stmt.columnNat idx, ← stmt.columnNat (idx + 1)⟩,
      ⟨← stmt.columnNat (idx + 2), ← stmt.columnNat (idx + 3)⟩
    ⟩

/-- The values of a range for its four columns. -/
def rangeValues (r : Lsp.Range) : Array Value := #[
  Value.ofNat r.start.line, Value.ofNat r.start.character, Value.ofNat r.end.line,
  Value.ofNat r.end.character
]

/--
The values of a range within one line for the three columns of `ref`: line, start character and end
character. The queries of `ref` select the line twice, so that `Row Lsp.Range` reads its range.
-/
def lineRangeValues (r : Lsp.Range) : Array Value :=
  #[Value.ofNat r.start.line, Value.ofNat r.start.character, Value.ofNat r.end.character]

/-- A parent declaration with its ranges. -/
public structure ParentDecl where
  /-- The name of a declaration that contains a reference. -/
  name : String
  /-- The range of the whole declaration `ParentDecl.name` in the source of its module. -/
  range : Lsp.Range
  /-- The selection range of the declaration `ParentDecl.name`, usually the range of its name. -/
  selectionRange : Lsp.Range
deriving Inhabited, BEq

/-- One reference in the result of a query. -/
public structure RefLocation where
  /-- The module whose source contains a reference that a query of the reference index found. -/
  module : Name
  /-- The range of a reference in the source of the module `RefLocation.module`. -/
  range : Lsp.Range
  /-- Whether the reference at `RefLocation.range` is the definition of its ident, not a use. -/
  isDef : Bool
  /--
  The declaration that contains the reference at `RefLocation.range`, with its ranges. `none` if
  the reference has no parent declaration, or if the module `RefLocation.module` has no ranges for
  this declaration.
  -/
  parent? : Option ParentDecl
deriving Inhabited

/-- An import in the result of a query. -/
public structure ImportRow where
  /-- A module that another module imports directly. -/
  module : Name
  /-- Whether all imports of the module `ImportRow.module` by one importing module are private. -/
  isPrivate : Bool
  /--
  Whether at least one import of the module `ImportRow.module` by one importing module is an
  `import all`.
  -/
  isAll : Bool
  /--
  Whether the imports of the module `ImportRow.module` by one importing module are all `meta`
  imports, all imports without `meta`, or imports of both kinds (`LeanImportMetaKind.full`).
  -/
  metaKind : LeanImportMetaKind

/-- The code of `module_import.meta_kind`. -/
def metaKindCode : LeanImportMetaKind → Nat
  | .nonMeta => 0
  | .meta => 1
  | .full => 2

def metaKindOf (code : Nat) : LeanImportMetaKind :=
  match code with
  | 0 => .nonMeta
  | 1 => .meta
  | _ => .full

/-- The statements for writes to a layer. Not for concurrent use. -/
public structure WriteStatements where
  /-- The connection to a layer of the reference index on which these write statements run. -/
  db : Connection
  /--
  The intern table `name` of the layer of `WriteStatements.db`, which holds each name of this
  layer once.
  -/
  names : InternTable
  /--
  Reads the id of the ident of a constant in the layer of `WriteStatements.db`, by the name ids
  of the constant and of its module.
  -/
  selectIdent : Statement
  /--
  Reads the id of the ident of a local variable in the layer of `WriteStatements.db`, by the
  name id of its module and its number.
  -/
  selectLocalIdent : Statement
  /--
  Adds an ident to the layer of `WriteStatements.db`: the ident of a constant or of a local
  variable of a module.
  -/
  insertIdent : Statement
  /--
  Reads the id of the `module` row of a module in the layer of `WriteStatements.db`, by the
  name id of the module.
  -/
  selectModule : Statement
  /--
  Adds a `module` row to the layer of `WriteStatements.db`, with the name id and the content
  hash of a module.
  -/
  insertModule : Statement
  /-- Sets the content hash of a `module` row in the layer of `WriteStatements.db`. -/
  updateModule : Statement
  /-- Deletes a `module` row from the layer of `WriteStatements.db`. -/
  deleteModuleRow : Statement
  /-- Deletes the `ref` rows of one module from the layer of `WriteStatements.db`. -/
  deleteRefs : Statement
  /-- Deletes the `decl` rows of one module from the layer of `WriteStatements.db`. -/
  deleteDecls : Statement
  /-- Deletes the `module_import` rows of one module from the layer of `WriteStatements.db`. -/
  deleteImports : Statement
  /--
  Reads the row ids in `symbol_trigram` of the symbols of one module in the layer of
  `WriteStatements.db`.
  -/
  selectSymbolRows : Statement
  /-- Deletes a row of `symbol_trigram` from the layer of `WriteStatements.db`, by its row id. -/
  deleteTrigram : Statement
  /-- Deletes the `symbol` rows of one module from the layer of `WriteStatements.db`. -/
  deleteSymbols : Statement
  /--
  Adds a `ref` row to the layer of `WriteStatements.db`, unless this layer has a row with the
  same key.
  -/
  insertRef : Statement
  /--
  Adds a `decl` row to the layer of `WriteStatements.db`. The new row replaces a row with the
  same key.
  -/
  insertDecl : Statement
  /--
  Adds a `module_import` row to the layer of `WriteStatements.db`. The new row replaces a row
  with the same key.
  -/
  insertImport : Statement
  /--
  Adds the user-facing name of a symbol to `symbol_trigram` in the layer of
  `WriteStatements.db`, at a given row id.
  -/
  insertTrigram : Statement
  /--
  Adds a `symbol` row to the layer of `WriteStatements.db`. The new row replaces a row with the
  same key.
  -/
  insertSymbol : Statement

namespace WriteStatements

/-- Prepares the statements for writes to the layer of `db`. -/
public def new (db : Connection) : IO WriteStatements := do
  let p := preparePersistent db
  return {
    db
    names := ← InternTable.new db "name"
    selectIdent :=
      ← p "SELECT id FROM ident WHERE name_id = ? AND module_name_id = ? AND local_number IS NULL"
    selectLocalIdent :=
      ← p "SELECT id FROM ident WHERE name_id IS NULL AND module_name_id = ? AND local_number = ?"
    insertIdent := ← p "INSERT INTO ident (module_name_id, name_id, local_number) VALUES (?, ?, ?)"
    selectModule := ← p "SELECT id FROM module WHERE name_id = ?"
    insertModule := ← p "INSERT INTO module (name_id, content_hash) VALUES (?, ?)"
    updateModule := ← p "UPDATE module SET content_hash = ? WHERE id = ?"
    deleteModuleRow := ← p "DELETE FROM module WHERE id = ?"
    deleteRefs := ← p "DELETE FROM ref WHERE module_id = ?"
    deleteDecls := ← p "DELETE FROM decl WHERE module_id = ?"
    deleteImports := ← p "DELETE FROM module_import WHERE module_id = ?"
    selectSymbolRows := ← p "SELECT trigram_rowid FROM symbol WHERE module_id = ?"
    deleteTrigram := ← p "DELETE FROM symbol_trigram WHERE rowid = ?"
    deleteSymbols := ← p "DELETE FROM symbol WHERE module_id = ?"
    insertRef := ← p "INSERT OR IGNORE INTO ref VALUES (?, ?, ?, ?, ?, ?, ?)"
    insertDecl := ← p "INSERT OR REPLACE INTO decl VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)"
    insertImport := ← p "INSERT OR REPLACE INTO module_import VALUES (?, ?, ?, ?, ?)"
    insertTrigram := ← p "INSERT INTO symbol_trigram (rowid, name) VALUES (?, ?)"
    -- A plain `INSERT`: a second symbol with the row id of another one is an error of the indexer
    -- and fails, so the other symbol stays.
    insertSymbol := ← p "INSERT INTO symbol VALUES (?, ?, ?, ?)"
  }

/-- The id of the name `s` in the layer of `w`, if this layer has the name. -/
public def readNameId? (w : WriteStatements) (s : String) : IO (Option NameId) :=
  return (← w.names.findId? s).map (⟨·⟩)

/-- The id of the name `s` in the layer of `w`. Adds the name if this layer does not have it. -/
public def internName (w : WriteStatements) (s : String) : IO NameId := return ⟨← w.names.intern s⟩

/--
The id of the ident of the constant with the name id `nameId` in the module with the name id
`moduleNameId`, if the layer of `w` has this ident.
-/
public def readConstIdentId? (w : WriteStatements) (moduleNameId nameId : NameId)
    : IO (Option IdentId) :=
  w.selectIdent.firstRow? #[.int nameId.value, .int moduleNameId.value] (·.row IdentId)

/--
The id of the ident of the local variable with the number `number` in the module with the name id
`moduleNameId`, if the layer of `w` has this ident.
-/
public def readLocalIdentId? (w : WriteStatements) (moduleNameId : NameId) (number : Nat)
    : IO (Option IdentId) :=
  w.selectLocalIdent.firstRow? #[.int moduleNameId.value, Value.ofNat number] (·.row IdentId)

/--
Adds the ident of the constant with the name id `nameId` in the module with the name id
`moduleNameId` to the layer of `w`, and returns the id of the ident. Fails if this layer has the
ident already.
-/
public def addConstIdent (w : WriteStatements) (moduleNameId nameId : NameId) : IO IdentId := do
  w.insertIdent.run #[.int moduleNameId.value, .int nameId.value, .null]
  return ⟨← w.db.lastInsertRowid⟩

/--
Adds the ident of the local variable with the number `number` in the module with the name id
`moduleNameId` to the layer of `w`, and returns the id of the ident. Fails if this layer has the
ident already.
-/
public def addLocalIdent (w : WriteStatements) (moduleNameId : NameId) (number : Nat)
    : IO IdentId := do
  w.insertIdent.run #[.int moduleNameId.value, .null, Value.ofNat number]
  return ⟨← w.db.lastInsertRowid⟩

/-- The id of the `module` row of the module named `nameId`. -/
public def readModuleId? (w : WriteStatements) (nameId : NameId) : IO (Option ModuleId) :=
  w.selectModule.firstRow? #[.int nameId.value] (·.row ModuleId)

/-- Adds a `module` row and returns its id. -/
public def addModule (w : WriteStatements) (nameId : NameId) (contentHash? : Option UInt64)
    : IO ModuleId := do
  w.insertModule.run
    #[.int nameId.value, Value.ofOption (fun h => Value.int h.toInt64) contentHash?]
  return ⟨← w.db.lastInsertRowid⟩

/-- Sets the content hash of a `module` row. -/
public def setContentHash (w : WriteStatements) (moduleId : ModuleId) (contentHash? : Option UInt64)
    : IO Unit :=
  w.updateModule.run
    #[Value.ofOption (fun h => Value.int h.toInt64) contentHash?, .int moduleId.value]

/-- Deletes a `module` row. -/
public def removeModuleRow (w : WriteStatements) (moduleId : ModuleId) : IO Unit :=
  w.deleteModuleRow.run #[.int moduleId.value]

/-- Deletes the data rows of the module `moduleId`, one key range per table. -/
public def deleteModuleData (w : WriteStatements) (moduleId : ModuleId) : IO Unit := do
  w.deleteRefs.run #[.int moduleId.value]
  w.deleteDecls.run #[.int moduleId.value]
  w.deleteImports.run #[.int moduleId.value]
  for rowid in ← collectRows w.selectSymbolRows #[.int moduleId.value] (·.row TrigramRowId) do
    w.deleteTrigram.run #[.int rowid.value]
  w.deleteSymbols.run #[.int moduleId.value]

/--
`rows` with one more reference within one line, as a row of the table `ref` for
`WriteStatements.addRefs`.
-/
public def pushRefRow
    (rows : ByteArray) (moduleId : ModuleId) (range : Lsp.Range) (identId : IdentId) (isDef : Bool)
    (parentNameId? : Option NameId)
    : ByteArray :=
  let parent :=
    match parentNameId? with
    | some id => id.value
    | none => nullInt64
  let rows := pushInt64 rows moduleId.value
  let rows := pushInt64 rows (Int64.ofNat range.start.line)
  let rows := pushInt64 rows (Int64.ofNat range.start.character)
  let rows := pushInt64 rows (Int64.ofNat range.end.character)
  let rows := pushInt64 rows identId.value
  let rows := pushInt64 rows (if isDef then 1 else 0)
  pushInt64 rows parent

/--
Adds the references `rows` to the layer of `w`, which `WriteStatements.pushRefRow` built. A
reference with the same key as an earlier one keeps the earlier row.
-/
public def addRefs (w : WriteStatements) (rows : ByteArray) : IO Unit :=
  w.insertRef.runInt64Rows 7 rows

/--
Adds a declaration with its range and selection range. A selection range that equals the range or
spans several lines is stored as `NULL`, which readers take as the range.
-/
public def addDecl
    (w : WriteStatements) (moduleId : ModuleId) (nameId : NameId) (range selectionRange : Lsp.Range)
    : IO Unit :=
  -- A selection range over several lines is the whole command of a generated declaration, such as
  -- an auxiliary of `macro_rules`, and can even reach beyond `range`.
  let selection :=
    if selectionRange == range || selectionRange.start.line != selectionRange.end.line then
      #[Value.null, .null, .null]
    else
      lineRangeValues selectionRange
  w.insertDecl.run (#[.int moduleId.value, .int nameId.value] ++ rangeValues range ++ selection)

/-- Adds a direct import with merged flags. -/
public def addImport
    (w : WriteStatements) (moduleId : ModuleId) (importedNameId : NameId) (isPrivate isAll : Bool)
    (metaKind : LeanImportMetaKind)
    : IO Unit :=
  w.insertImport.run #[
    .int moduleId.value, .int importedNameId.value, Value.ofBool isPrivate, Value.ofBool isAll,
    Value.ofNat (metaKindCode metaKind)
  ]

/--
Adds a symbol to the layer of `w`. Its user-facing name must also go into the trigram index
(`symbol_trigram`) of this layer at the row id `rowid`, in the same transaction
(`WriteStatements.addTrigram`).
-/
public def addSymbol
    (w : WriteStatements) (moduleId : ModuleId) (identId : IdentId) (rowid : TrigramRowId)
    (isPrivate : Bool)
    : IO Unit :=
  w.insertSymbol.run
    #[.int moduleId.value, .int identId.value, .int rowid.value, Value.ofBool isPrivate]

/--
Adds the user-facing name `userName` of a symbol to the trigram index (`symbol_trigram`) of the
layer of `w`, at the row id `rowid`. The index writes its pending data to the database at each row
id that is not above the row id before it in the same transaction, so a caller with many names
adds them in the order of their row ids.
-/
public def addTrigram (w : WriteStatements) (rowid : TrigramRowId) (userName : String) : IO Unit :=
  w.insertTrigram.run #[.int rowid.value, .text userName]

/--
The next counter for row ids in `symbol_trigram`. The delta stores it in `delta_state`. Any other
layer starts at 0: an indexer builds a base file from an empty file, and the live layer has no
symbols.
-/
public def readNextSymbolCounter (w : WriteStatements) (kind : LayerKind) : IO Nat := do
  if kind != .delta then
    return 0
  return
    ((← w.db.queryInt64? "SELECT next_symbol_counter FROM delta_state").map (·.toNatClampNeg)).getD
      0

/--
Adds `rewrites` to the rewrite count of the delta and sets its next symbol counter to `counter`.
-/
public def updateDeltaState (w : WriteStatements) (rewrites counter : Nat) : IO Unit :=
  w.db.run "UPDATE delta_state SET rewrites = rewrites + ?, next_symbol_counter = ?"
    #[Value.ofNat rewrites, Value.ofNat counter]

/-- Adds `rewrites` to the rewrite count of the live layer. -/
public def addLiveRewrites (w : WriteStatements) (rewrites : Nat) : IO Unit :=
  w.db.run "UPDATE live_state SET rewrites = rewrites + ?" #[Value.ofNat rewrites]

/-- The table with the rewrite count of a delta or live layer. -/
def stateTable (kind : LayerKind) : String := if kind == .live then "live_state" else "delta_state"

/--
The number of module rewrites and deletes of the layer of `w`, which has the kind `kind`, since
the last sweep of this layer.
-/
public def readRewrites (w : WriteStatements) (kind : LayerKind) : IO Nat := do
  return ((← w.db.queryInt64? s!"SELECT rewrites FROM {stateTable kind}").getD 0).toNatClampNeg

/--
Sets the rewrite count of the layer of `w`, which has the kind `kind`, to zero, after a sweep of
this layer.
-/
public def resetRewrites (w : WriteStatements) (kind : LayerKind) : IO Unit :=
  w.db.run s!"UPDATE {stateTable kind} SET rewrites = 0"

/-- The number of modules that the layer of `w` holds. -/
public def readModuleCount (w : WriteStatements) : IO Nat := do
  return ((← w.db.queryInt64? "SELECT count(*) FROM module").getD 0).toNatClampNeg

/--
Merges the segments of the trigram index (`symbol_trigram`) of the layer of `w`, at the end of a
first build.
-/
public def optimizeSymbols (w : WriteStatements) : IO Unit :=
  w.db.exec "INSERT INTO symbol_trigram (symbol_trigram) VALUES ('optimize')"

/-- The columns that hold ids of `name` in a layer of kind `kind`. -/
def nameColumns (kind : LayerKind) : Array IdColumn :=
  #[
    { table := "module", column := "name_id" }, { table := "ident", column := "module_name_id" },
    { table := "ident", column := "name_id" }, { table := "ref", column := "parent_name_id" },
    { table := "decl", column := "name_id" },
    { table := "module_import", column := "imported_name_id" }
  ] ++ (if kind == .delta then #[{ table := "artifact", column := "module_name_id" }] else #[])
    ++ (if kind == .live then #[{ table := "worker_final", column := "module_name_id" }] else #[])

/--
Deletes the entries of `ident` that no reference uses, and then the entries of `name` that no row
uses. Run it in a write transaction.
-/
public def sweep (w : WriteStatements) (kind : LayerKind) : IO Unit := do
  w.db.exec "DELETE FROM ident WHERE NOT EXISTS (SELECT 1 FROM ref WHERE ref.ident_id = ident.id)"
  w.names.sweep (nameColumns kind)

end WriteStatements

/-- The statements for the writes of a file worker to the live layer. Not for concurrent use. -/
public structure LiveStatements where
  /-- The connection to the live layer on which these live statements run. -/
  db : Connection
  /--
  Adds a `module` row to the live layer, with the name id of a module and the writer of its rows:
  a file worker and a document version.
  -/
  insertModule : Statement
  /--
  Reads the `module` row of a module in the live layer, by the name of the module: the id of the
  row and the writer of the rows of the module.
  -/
  selectLiveModule : Statement
  /--
  Sets the writer of the rows of a module in the live layer, in the `module` row of this module:
  a file worker and a document version.
  -/
  updateWriter : Statement
  /--
  Reads the writer of the final record of a module in the live layer (table `worker_final`), by
  the name of the module.
  -/
  selectFinal : Statement
  /--
  Sets the final record of a module in the live layer (table `worker_final`): a file worker and
  the document version of the module that this file worker finalized.
  -/
  upsertFinalRecord : Statement
  /-- Reads whether a module has rows in the table `module_import` of the live layer. -/
  selectHasImports : Statement

namespace LiveStatements

/-- Prepares the statements for the writes to the live layer of `db`. -/
public def new (db : Connection) : IO LiveStatements := do
  let p := preparePersistent db
  return {
    db
    insertModule :=
      ← p
        "INSERT INTO module (name_id, content_hash, worker_id, doc_version) VALUES (?, NULL, ?, ?)"
    selectLiveModule :=
      ← p "SELECT m.id, m.worker_id, m.doc_version FROM name n \
        JOIN module m ON m.name_id = n.id WHERE n.value = ?"
    updateWriter := ← p "UPDATE module SET worker_id = ?, doc_version = ? WHERE id = ?"
    selectFinal :=
      ← p "SELECT f.worker_id, f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ?"
    upsertFinalRecord := ← p "INSERT OR REPLACE INTO worker_final VALUES (?, ?, ?)"
    selectHasImports := ← p "SELECT EXISTS (SELECT 1 FROM module_import WHERE module_id = ?)"
  }

/-- The `module` row of a module in the live layer: its id and the writer of its rows. -/
public structure LiveModule where
  /-- The id of the `module` row of a module in the live layer. -/
  moduleId : ModuleId
  /--
  The writer of the rows of the module with the id `LiveModule.moduleId` in the live layer: a file
  worker and its document version.
  -/
  writer : Fence.WorkerVersion

/-- The `module` row of `module`. -/
public def readLiveModule? (l : LiveStatements) (module : Name) : IO (Option LiveModule) := do
  let row? ← l.selectLiveModule.firstRow? #[.text module.toString] (·.row (ModuleId × Nat × Nat))
  return row?.map fun (moduleId, worker, version) => {
    moduleId
    writer := { workerId := ⟨worker⟩, version }
  }

/-- Adds a `module` row for the module named `nameId`, written by `w`, and returns its id. -/
public def addModule (l : LiveStatements) (nameId : NameId) (w : Fence.WorkerVersion)
    : IO ModuleId := do
  l.insertModule.run #[.int nameId.value, Value.ofNat w.workerId.value, Value.ofNat w.version]
  return ⟨← l.db.lastInsertRowid⟩

/-- Makes `w` the writer of the rows of the module `moduleId`, which are not final yet. -/
public def setWriter (l : LiveStatements) (moduleId : ModuleId) (w : Fence.WorkerVersion)
    : IO Unit :=
  l.updateWriter.run #[Value.ofNat w.workerId.value, Value.ofNat w.version, .int moduleId.value]

/-- Whether the module `moduleId` has rows in `module_import`. -/
public def containsImports (l : LiveStatements) (moduleId : ModuleId) : IO Bool := do
  return (← l.selectHasImports.firstRow? #[.int moduleId.value] (·.row Nat)) == some 1

/-- The writer of the final record of `module`. -/
public def readFinalRecord? (l : LiveStatements) (module : Name)
    : IO (Option Fence.WorkerVersion) := do
  let row? ← l.selectFinal.firstRow? #[.text module.toString] (·.row (Nat × Nat))
  return row?.map fun (worker, version) => { workerId := ⟨worker⟩, version }

/-- Sets the final record of the module named `moduleNameId` to `w`. -/
public def setFinalRecord (l : LiveStatements) (moduleNameId : NameId) (w : Fence.WorkerVersion)
    : IO Unit :=
  l.upsertFinalRecord.run
    #[.int moduleNameId.value, Value.ofNat w.workerId.value, Value.ofNat w.version]

/-- A module of the live layer with the worker that wrote its rows. -/
public structure ModuleWriter where
  /-- A module that the live layer holds. -/
  module : Name
  /--
  The id of the file worker that wrote the rows of the module `ModuleWriter.module` in the live
  layer.
  -/
  workerId : Lsp.WorkerId

/-- The modules of the live layer with the workers that wrote their rows. -/
public def readModuleWriters (db : Connection) : IO (Array ModuleWriter) := do
  let st ← db.prepare "SELECT n.value, m.worker_id FROM module m JOIN name n ON n.id = m.name_id"
  collectRows st #[] fun s => do
    let (module, worker) ← s.row (String × Nat)
    return { module := module.toName, workerId := ⟨worker⟩ }

/-- The workers that have final records. -/
public def readFinalWorkers (db : Connection) : IO (Array Lsp.WorkerId) := do
  let st ← db.prepare "SELECT DISTINCT worker_id FROM worker_final"
  collectRows st #[] fun s => return ⟨← s.row Nat⟩

/-- Deletes the final records of the worker `worker`. -/
public def deleteFinalRecords (db : Connection) (worker : Lsp.WorkerId) : IO Unit :=
  db.run "DELETE FROM worker_final WHERE worker_id = ?" #[Value.ofNat worker.value]

/-- The last version of `module` that the worker `worker` finalized. -/
public def readFinalizedVersion? (db : Connection) (module : Name) (worker : Lsp.WorkerId)
    : IO (Option Nat) := do
  let r? ←
    db.queryInt64?
      "SELECT f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ? AND f.worker_id = ?"
      #[.text module.toString, Value.ofNat worker.value]
  return r?.map (·.toNatClampNeg)

end LiveStatements

/-- The lookup of the content hashes of modules in a layer. Not for concurrent use. -/
public structure HashStatements where
  /--
  Reads the content hash that the layer of these hash statements stores for a module, by the name
  of the module.
  -/
  selectHash : Statement
  /-- Reads the names of all modules that the layer of these hash statements holds. -/
  selectModuleNames : Statement

/-- Prepares the lookup of content hashes in the layer of `db`. -/
public def HashStatements.new (db : Connection) : IO HashStatements := do
  return {
    selectHash :=
      ← prepareReadOnly db
        "SELECT m.content_hash FROM name n JOIN module m ON m.name_id = n.id \
          WHERE n.value = ?"
    selectModuleNames :=
      ← prepareReadOnly db "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id"
  }

/-- The names of the modules that the layer of `h` holds. -/
public def HashStatements.readModuleNames (h : HashStatements) : IO (Array Name) :=
  collectRows h.selectModuleNames #[] fun s => return (← s.columnText 0).toName

/-- What a layer stores for a module, as far as the content hash of its artifact goes. -/
public inductive StoredHash where
  /-- A layer of the reference index does not hold a module. -/
  | absent
  /--
  A layer of the reference index holds a module, with a `module` row without a content hash. The
  indexer writes a content hash into each `module` row of a delta and of a base file, so only a
  file of another writer has such a row.
  -/
  | noData
  /--
  A layer of the reference index holds a module, with the data of the module artifact whose content
  hash is `contentHash`.
  -/
  | hash (contentHash : UInt64)
deriving BEq

/-- What the layer of `h` stores for the module `module` (`StoredHash`). -/
public def HashStatements.readHash (h : HashStatements) (module : Name) : IO StoredHash := do
  let row? ← h.selectHash.firstRow? #[.text module.toString] (·.columnInt64? 0)
  return match row? with
    | none => .absent
    | some none => .noData
    | some (some hash) => .hash hash.toUInt64

/--
The record in the delta of the artifact of a module in a library directory: the stat and the
content hash of this artifact when the reference index last got up to date with it, by copying it
into the delta or by finding its content in the delta or a base file.
-/
public structure ArtifactRecord where
  /-- The module of the artifact that the record in the delta describes. -/
  module : Name
  /--
  The stat of the artifact of `ArtifactRecord.module` when the reference index last got up to date
  with this artifact.
  -/
  stat : FileStat
  /--
  The content hash of the artifact of `ArtifactRecord.module` when the reference index last got up
  to date with this artifact.
  -/
  hash : UInt64

/--
A position in the artifact records of one library directory, for
`RecordStatements.readRecordPage`. The records after it are those whose module name has a larger id
in the table `name` of the delta.
-/
public structure ArtifactRecordPosition where
  /--
  The id in the table `name` of the delta of the module of the last artifact record before this
  position.
  -/
  moduleNameId : Int64

/--
One page of the artifact records of a library directory, as `RecordStatements.readRecordPage` gives
it.
-/
public structure ArtifactRecordPage where
  /-- The artifact records of one page of the records of a library directory. -/
  records : Array ArtifactRecord
  /--
  The position after the last artifact record of this page, for the read of the next page
  (`RecordStatements.readRecordPage`). `none` if the library directory has no records after this
  page.
  -/
  next? : Option ArtifactRecordPosition

/--
The record of the artifact of a module in one library directory, as
`RecordStatements.readModuleRecords` gives it.
-/
public structure ModuleRecord where
  /-- The id in the delta of the library directory of the artifact that the record describes. -/
  dirId : LibraryDirId
  /--
  The stat of the artifact that the record describes, in the library directory `ModuleRecord.dirId`,
  when the reference index last got up to date with this artifact.
  -/
  stat : FileStat
  /--
  The content hash of the artifact that the record describes, in the library directory
  `ModuleRecord.dirId`, when the reference index last got up to date with this artifact.
  -/
  hash : UInt64

/-- A library directory that the delta has records for, with its key (`libDirKey`). -/
public structure LibraryDirRow where
  /-- The id of a library directory in the table `library_dir` of the delta. -/
  id : LibraryDirId
  /--
  The key of the library directory with the id `LibraryDirRow.id` in the delta (`libDirKey`): its
  path, relative to the workspace root if the directory is in the workspace.
  -/
  key : String

/--
The statements for the records of the maintainer in the delta: the library directories, and the
artifacts and base files in them. Not for concurrent use.
-/
public structure RecordStatements where
  /-- The connection to the delta on which these record statements run. -/
  db : Connection
  /-- The intern table `name` of the delta, for the modules of artifacts. -/
  names : InternTable
  /--
  Reads the id of a library directory in the table `library_dir` of the delta, by the key of this
  library directory (`libDirKey`).
  -/
  selectLibraryDir : Statement
  /--
  Adds a library directory to the table `library_dir` of the delta, with the key of this library
  directory (`libDirKey`).
  -/
  insertLibraryDir : Statement
  /--
  Reads the records of the module artifacts in one library directory from the table `artifact` of
  the delta.
  -/
  selectArtifactRecords : Statement
  /--
  Reads a number of records of the module artifacts in one library directory from the table
  `artifact` of the delta, in the order of the ids of their module names: those after a given id.
  -/
  selectArtifactRecordPage : Statement
  /--
  Writes the record of a module artifact to the table `artifact` of the delta. The new record
  replaces the record of the same module in the same library directory.
  -/
  upsertArtifactRecord : Statement
  /--
  Deletes the record of the artifact of one module in one library directory from the table
  `artifact` of the delta.
  -/
  deleteArtifactRecord : Statement
  /--
  Reads the records of the artifacts of one module from the table `artifact` of the delta, in all
  library directories that the delta has in its table `library_dir`.
  -/
  selectModuleRecords : Statement

namespace RecordStatements

/-- Prepares the statements for the records in the delta `db`, with its intern table `names`. -/
public def new (db : Connection) (names : InternTable) : IO RecordStatements := do
  let p := preparePersistent db
  return {
    db
    names
    selectLibraryDir := ← p "SELECT id FROM library_dir WHERE key = ?"
    insertLibraryDir := ← p "INSERT INTO library_dir (key) VALUES (?)"
    selectArtifactRecords :=
      ← p "SELECT n.value, a.inode, a.mtime_ns, a.size, a.content_hash FROM artifact a \
        JOIN name n ON n.id = a.module_name_id WHERE a.library_dir_id = ?"
    selectArtifactRecordPage :=
      ← p "SELECT a.module_name_id, n.value, a.inode, a.mtime_ns, a.size, a.content_hash \
        FROM artifact a JOIN name n ON n.id = a.module_name_id \
        WHERE a.library_dir_id = ? AND a.module_name_id > ? ORDER BY a.module_name_id LIMIT ?"
    upsertArtifactRecord := ← p "INSERT OR REPLACE INTO artifact VALUES (?, ?, ?, ?, ?, ?)"
    deleteArtifactRecord :=
      ← p "DELETE FROM artifact WHERE library_dir_id = ? AND module_name_id = ?"
    -- The form of the condition lets SQLite use the primary key.
    selectModuleRecords :=
      ← p "SELECT library_dir_id, inode, mtime_ns, size, content_hash FROM artifact \
        WHERE library_dir_id IN (SELECT id FROM library_dir) AND module_name_id = ?"
  }

/-- The id of the library directory with the key `key`. Adds a row for it if the delta has none. -/
public def readOrAddLibraryDir (r : RecordStatements) (key : String) : IO LibraryDirId := do
  if let some id ← r.selectLibraryDir.firstRow? #[.text key] (·.row LibraryDirId) then
    return id
  r.insertLibraryDir.run #[.text key]
  return ⟨← r.db.lastInsertRowid⟩

/-- The library directories that the delta has records for. -/
public def readLibraryDirs (r : RecordStatements) : IO (Array LibraryDirRow) := do
  let st ← r.db.prepare "SELECT id, key FROM library_dir"
  collectRows st #[] fun s => do
    let (id, key) ← s.row (LibraryDirId × String)
    return { id, key }

/-- Deletes the library directory `dirId` with the records of its artifacts. -/
public def deleteLibraryDir (r : RecordStatements) (dirId : LibraryDirId) : IO Unit := do
  r.db.run "DELETE FROM artifact WHERE library_dir_id = ?" #[.int dirId.value]
  r.db.run "DELETE FROM library_dir WHERE id = ?" #[.int dirId.value]

/-- The records of the artifacts in the library directory `dirId`. -/
public def readRecords (r : RecordStatements) (dirId : LibraryDirId) : IO (Array ArtifactRecord) :=
  collectRows r.selectArtifactRecords #[.int dirId.value] fun s => do
    let (name, stat, hash) ← s.row (String × FileStat × Int64)
    return { module := name.toName, stat, hash := hash.toUInt64 }

/--
Up to `pageSize` records of the artifacts in the library directory `dirId`: the first ones without
`position?`, else those after `position?`. With `ArtifactRecordPage.next?` of each page as the
position of the next read, the pages give each record of `dirId` once. A caller that reads the
records in pages holds only one page in memory.
-/
public def readRecordPage
    (r : RecordStatements) (dirId : LibraryDirId) (position? : Option ArtifactRecordPosition)
    (pageSize : Nat)
    : IO ArtifactRecordPage := do
  let afterNameId :=
    match position? with
    | some position => position.moduleNameId
    | none => Int64.minValue
  let rows ←
    collectRows r.selectArtifactRecordPage
      #[.int dirId.value, .int afterNameId, Value.ofNat pageSize] fun s => do
        let (nameId, name, stat, hash) ← s.row (Int64 × String × FileStat × Int64)
        let record : ArtifactRecord := { module := name.toName, stat, hash := hash.toUInt64 }
        return (nameId, record)
  let some last := rows.back?
    | return { records := #[], next? := none }
  let next? := if rows.size < pageSize then none else some { moduleNameId := last.1 }
  return { records := rows.map (·.2), next? }

/--
The modules that the delta holds, but has no artifact record for in the library directories that
it knows.
-/
public def readModulesWithoutRecord (r : RecordStatements) : IO (Array Name) := do
  let st ←
    r.db.prepare
      "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id WHERE NOT EXISTS \
        (SELECT 1 FROM artifact a WHERE a.library_dir_id IN (SELECT id FROM library_dir) \
          AND a.module_name_id = m.name_id)"
  collectRows st #[] fun s => return (← s.columnText 0).toName

/-- Writes the record of an artifact in the library directory `dirId`. -/
public def writeRecord (r : RecordStatements) (dirId : LibraryDirId) (record : ArtifactRecord)
    : IO Unit := do
  r.upsertArtifactRecord.run
    (#[.int dirId.value, .int (← r.names.intern record.module.toString)] ++ record.stat.columns
      ++ #[.int record.hash.toInt64])

/-- Deletes the record of the artifact of `module` in the library directory `dirId`, if any. -/
public def deleteRecord (r : RecordStatements) (dirId : LibraryDirId) (module : Name)
    : IO Unit := do
  let some nameId ← r.names.findId? module.toString
    | return
  r.deleteArtifactRecord.run #[.int dirId.value, .int nameId]

/-- The records of the artifacts of `module` in all library directories. -/
public def readModuleRecords (r : RecordStatements) (module : Name) : IO (Array ModuleRecord) := do
  let some nameId ← r.names.findId? module.toString
    | return #[]
  collectRows r.selectModuleRecords #[.int nameId] fun s => do
    let (dirId, stat, hash) ← s.row (LibraryDirId × FileStat × Int64)
    return { dirId, stat, hash := hash.toUInt64 }

/--
The base state that the records of the delta are up to date with: a text for the search path and
its base files, which the maintainer compares with the current one. Empty in a new delta.
-/
public def readBaseState (r : RecordStatements) : IO String := do
  let st ← r.db.prepare "SELECT base_state FROM delta_state"
  return (← st.firstRow? #[] (·.columnText 0)).getD ""

/-- Stores `state` as the base state that the records of the delta are up to date with. -/
public def writeBaseState (r : RecordStatements) (state : String) : IO Unit :=
  r.db.run "UPDATE delta_state SET base_state = ?" #[.text state]

end RecordStatements

/-- The statements for reads from a layer. Not for concurrent use. -/
public structure ReadStatements where
  /-- The connection to a layer of the reference index on which these read statements run. -/
  db : Connection
  /--
  Reads the id of the `module` row of a module in the layer of `ReadStatements.db`, by the name
  of the module.
  -/
  selectModuleByName : Statement
  /--
  Reads the name of a module in the layer of `ReadStatements.db`, by the id of the `module` row
  of this module.
  -/
  selectModuleName : Statement
  /--
  Reads the references of a module on one line from the layer of `ReadStatements.db`: the range
  and the ident id of each reference, and whether this reference is a definition.
  -/
  selectRefsOnLine : Statement
  /--
  Reads what an ident id of the layer of `ReadStatements.db` stands for: the module of the ident,
  and the name of a constant or the number of a local variable.
  -/
  selectIdentInfo : Statement
  /--
  Reads the id of the ident of a constant in the layer of `ReadStatements.db`, by the names of
  the constant and of its module.
  -/
  selectConstIdent : Statement
  /--
  Reads the id of the ident of a local variable in the layer of `ReadStatements.db`, by the name
  of its module and its number.
  -/
  selectLocalIdent : Statement
  /--
  Reads the references of an ident from the layer of `ReadStatements.db`, the definition first,
  each with its parent declaration. A parameter says whether the result includes the definition.
  -/
  selectRefsOfIdent : Statement
  /--
  Reads the definition of an ident in one module from the layer of `ReadStatements.db`, with its
  parent declaration.
  -/
  selectDefinitionOfIdent : Statement
  /--
  Reads the references of one module in the layer of `ReadStatements.db` that have a given parent
  declaration and are not definitions.
  -/
  selectOutgoing : Statement
  /--
  Reads the direct imports of one module from the layer of `ReadStatements.db`, with the flags of
  each import.
  -/
  selectImportsOf : Statement
  /--
  Reads the modules of the layer of `ReadStatements.db` that import a given module directly, with
  the flags of each import.
  -/
  selectImportedBy : Statement
  /-- Reads the names of all modules that the layer of `ReadStatements.db` holds. -/
  selectModules : Statement
  /--
  Reads the symbols of the layer of `ReadStatements.db` whose user-facing names match an FTS5
  query, in the order of their row ids in `symbol_trigram`, that is, shortest names first.
  -/
  selectSymbolCandidates : Statement
  /--
  Reads the range of the definition of an ident in one module from the layer of
  `ReadStatements.db`.
  -/
  selectDefinitionRange : Statement
  /--
  Reads the definitions of the constants with a given full name from the layer of
  `ReadStatements.db`: the module id and the range of each definition.
  -/
  selectDefinitionsNamed : Statement
  /--
  Reads the definitions of all constants of the layer of `ReadStatements.db`: the module id, the
  full name of the constant and the range of each definition.
  -/
  selectLiveDefinitions : Statement

namespace ReadStatements

/-- Prepares the statements for reads from the layer of `db`. -/
public def new (db : Connection) : IO ReadStatements := do
  -- The reader also opens the delta and the live layer for writing, so each statement is checked.
  let p := prepareReadOnly db
  let parentCols :=
    "p.value, d.start_line, d.start_char, d.end_line, d.end_char, \
      d.sel_line, d.sel_start_char, d.sel_end_char"
  let parentJoin :=
    "LEFT JOIN name p ON p.id = r.parent_name_id \
      LEFT JOIN decl d ON d.module_id = r.module_id AND d.name_id = r.parent_name_id"
  return {
    db
    selectModuleByName :=
      ← p "SELECT m.id FROM name n JOIN module m ON m.name_id = n.id WHERE n.value = ?"
    selectModuleName :=
      ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id WHERE m.id = ?"
    selectRefsOnLine :=
      ← p "SELECT line, start_char, line, end_char, ident_id, is_def FROM ref \
        WHERE module_id = ? AND line = ?"
    selectIdentInfo :=
      ← p "SELECT mn.value, n.value, i.local_number FROM ident i \
        JOIN name mn ON mn.id = i.module_name_id LEFT JOIN name n ON n.id = i.name_id \
        WHERE i.id = ?"
    selectConstIdent :=
      ← p "SELECT i.id FROM name n, name mn, ident i WHERE n.value = ? AND mn.value = ? \
        AND i.name_id = n.id AND i.module_name_id = mn.id AND i.local_number IS NULL"
    selectLocalIdent :=
      ← p "SELECT i.id FROM name mn, ident i WHERE mn.value = ? \
        AND i.name_id IS NULL AND i.module_name_id = mn.id AND i.local_number = ?"
    -- The definition first, so that a truncated result of the layer keeps it; a later layer can
    -- still hold it. A backward scan of `ref_by_ident`
    -- gives this order without a sort, which would read all rows before the first one.
    selectRefsOfIdent :=
      ← p s!"SELECT r.module_id, r.line, r.start_char, r.line, r.end_char, \
        r.is_def, {parentCols} FROM ref r {parentJoin} WHERE r.ident_id = ? AND r.is_def <= ? \
        ORDER BY r.is_def DESC"
    selectDefinitionOfIdent :=
      ← p s!"SELECT r.module_id, r.line, r.start_char, r.line, r.end_char, \
        r.is_def, {parentCols} FROM ref r {parentJoin} \
        WHERE r.ident_id = ? AND r.module_id = ? AND r.is_def = 1 LIMIT 1"
    selectOutgoing :=
      ← p "SELECT r.ident_id, r.line, r.start_char, r.line, r.end_char FROM ref r \
        WHERE r.module_id = ? AND r.is_def = 0 \
        AND r.parent_name_id = (SELECT id FROM name WHERE value = ?)"
    selectImportsOf :=
      ← p "SELECT n.value, mi.is_private, mi.is_all, mi.meta_kind FROM module_import mi \
        JOIN name n ON n.id = mi.imported_name_id WHERE mi.module_id = ?"
    selectImportedBy :=
      ← p "SELECT mi.module_id, mi.is_private, mi.is_all, mi.meta_kind \
        FROM module_import mi WHERE mi.imported_name_id = (SELECT id FROM name WHERE value = ?)"
    selectModules := ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id"
    selectSymbolCandidates :=
      ← p "SELECT s.module_id, s.ident_id, s.is_private, n.value \
        FROM symbol_trigram t JOIN symbol s ON s.trigram_rowid = t.rowid \
        JOIN ident i ON i.id = s.ident_id JOIN name n ON n.id = i.name_id \
        WHERE symbol_trigram MATCH ? ORDER BY t.rowid"
    selectDefinitionRange :=
      ← p "SELECT line, start_char, line, end_char FROM ref \
        WHERE ident_id = ? AND is_def = 1 AND module_id = ? LIMIT 1"
    selectDefinitionsNamed :=
      ← p "SELECT r.module_id, r.line, r.start_char, r.line, r.end_char \
        FROM name n JOIN ident i ON i.name_id = n.id AND i.local_number IS NULL \
        JOIN ref r ON r.ident_id = i.id AND r.is_def = 1 WHERE n.value = ?"
    selectLiveDefinitions :=
      ← p "SELECT r.module_id, n.value, r.line, r.start_char, r.line, \
        r.end_char FROM ref r JOIN ident i ON i.id = r.ident_id JOIN name n ON n.id = i.name_id \
        WHERE r.is_def = 1"
  }

/--
Whether `s`, a string of a request, is longer than any name of the index (`maxQueryLength`). Its
query finds nothing then, and a value above the value limit of base files would count as damage.
-/
def isTooLong (s : String) : Bool := s.length > maxQueryLength

/--
The id of the `module` row of the module named `module`, if the layer of `r` holds this module.
-/
public def readModuleId? (r : ReadStatements) (module : String) : IO (Option ModuleId) := do
  if isTooLong module then
    return none
  r.selectModuleByName.firstRow? #[.text module] (·.row ModuleId)

/-- The name of the module with id `moduleId`. -/
public def readModuleName? (r : ReadStatements) (moduleId : ModuleId) : IO (Option Name) :=
  r.selectModuleName.firstRow? #[.int moduleId.value] fun s => return (← s.columnText 0).toName

/-- The names of the modules that the layer of `r` holds. -/
public def readModuleNames (r : ReadStatements) : IO (Array Name) :=
  collectRows r.selectModules #[] fun s => return (← s.columnText 0).toName

/-- A reference row: its range, the id of its ident and whether it is a definition. -/
public structure RefRow where
  /-- The range of a reference in the source of the module that contains this reference. -/
  range : Lsp.Range
  /--
  The id of the ident that the reference at `RefRow.range` refers to, in the layer that holds this
  reference.
  -/
  identId : IdentId
  /-- Whether the reference at `RefRow.range` is the definition of its ident, not a use. -/
  isDef : Bool

/-- The references of the module `moduleId` on the line `line`. -/
public def readRefsOnLine (r : ReadStatements) (moduleId : ModuleId) (line : Nat)
    : IO (Array RefRow) :=
  collectRows r.selectRefsOnLine #[.int moduleId.value, Value.ofNat line] fun s => do
    let (range, identId, isDef) ← s.row (Lsp.Range × IdentId × Bool)
    return { range, identId, isDef }

/-- The id of `ident` in the layer of `r`, if this layer has the ident. -/
public def readIdentId? (r : ReadStatements) (ident : RefIdent) : IO (Option IdentId) :=
  match ident with
  | .const m n =>
    if isTooLong m || isTooLong n then
      return none
    else
      r.selectConstIdent.firstRow? #[.text n, .text m] (·.row IdentId)
  | .fvar m k =>
    if isTooLong m then
      return none
    else
      match k.toNat? with
      | some k => r.selectLocalIdent.firstRow? #[.text m, Value.ofNat k] (·.row IdentId)
      | none => return none

/--
The `RefIdent` of the ident with id `identId` in the layer of `r`. A local variable gets its number
in this layer as its id, which `ReadStatements.readIdentId?` accepts.
-/
public def readRefIdent? (r : ReadStatements) (identId : IdentId) : IO (Option RefIdent) :=
  r.selectIdentInfo.firstRow? #[.int identId.value] fun s => do
    match ← s.row (String × Option String × Nat) with
    | (m, some n, _) => return .const m n
    | (m, none, k) => return .fvar m (toString k)

/--
Reads the selection range of a declaration from its three columns at `idx`: line, start character
and end character. `NULL` in one of them means that the selection range is `range`, the range of the
whole declaration.
-/
def readSelectionRange (st : Statement) (idx : UInt32) (range : Lsp.Range) : IO Lsp.Range := do
  for i in #[idx, idx + 1, idx + 2] do
    if ← st.columnIsNull i then
      return range
  let line ← st.columnNat idx
  return ⟨⟨line, ← st.columnNat (idx + 1)⟩, ⟨line, ← st.columnNat (idx + 2)⟩⟩

/-- Reads a reference from the columns after the module id in column 0. -/
def readLocation (st : Statement) (module : Name) : IO RefLocation := do
  let (range, isDef, parentName?) ← st.row (Lsp.Range × Bool × Option String) (first := 1)
  let parent? ←
    match parentName? with
    | some name =>
      -- The ranges of the parent are `NULL` if its module has no `decl` row for it.
      if ← st.columnIsNull 7 then
        pure none
      else
        let declRange ← st.row Lsp.Range (first := 7)
        pure (some {
          name
          range := declRange
          selectionRange := ← readSelectionRange st 11 declRange
        })
    | none => pure none
  return { module, range, isDef, parent? }

/-- A reference of an ident: the id of its module and a function that reads the reference. -/
public structure RefOfIdent where
  /--
  The id of the module whose source contains a reference of an ident, in the layer that holds this
  reference.
  -/
  moduleId : ModuleId
  /--
  Reads a reference of an ident in the module with the id `RefOfIdent.moduleId`. The caller gives
  the name of this module. The function is valid only until the next iteration of the `for … in`
  loop over a `RefsOfIdent`.
  -/
  read : Name → IO RefLocation

/-- The references of an ident (`ReadStatements.readRefsOfIdent`), for `for … in`. -/
public structure RefsOfIdent where
  /--
  The read statements of the layer from which a `for … in` loop reads the references of an ident.
  -/
  statements : ReadStatements
  /--
  The id of the ident whose references a `for … in` loop reads, in the layer of
  `RefsOfIdent.statements`.
  -/
  identId : IdentId
  /--
  Whether the references of the ident `RefsOfIdent.identId` that a `for … in` loop reads include
  the definition of this ident.
  -/
  isDefinitionIncluded : Bool

/--
The references of the ident `identId` in the layer of `r`, the definition first. They include the
definition only if `isDefinitionIncluded` is true.
-/
public def readRefsOfIdent (r : ReadStatements) (identId : IdentId) (isDefinitionIncluded : Bool)
    : RefsOfIdent := {
  statements := r
  identId
  isDefinitionIncluded
}

/-- Steps through the references of an ident that `refs` stands for (`forInRows`). -/
public def RefsOfIdent.forIn
    {Acc : Type} (refs : RefsOfIdent) (init : Acc) (f : RefOfIdent → Acc → IO (ForInStep Acc))
    : IO Acc :=
  forInRows refs.statements.selectRefsOfIdent
    #[.int refs.identId.value, Value.ofBool refs.isDefinitionIncluded]
    (fun st => return { moduleId := ← st.row ModuleId, read := readLocation st })
    init f

public instance : ForIn IO RefsOfIdent RefOfIdent where
  forIn refs init f := RefsOfIdent.forIn refs init f

/-- The definition of the ident `identId` in the module `module` with id `moduleId`, if any. -/
public def readDefinition?
    (r : ReadStatements) (identId : IdentId) (moduleId : ModuleId) (module : Name)
    : IO (Option RefLocation) :=
  r.selectDefinitionOfIdent.firstRow? #[.int identId.value, .int moduleId.value]
    (readLocation · module)

/-- A reference that is not a definition, with the id of its ident. -/
public structure OutgoingRow where
  /--
  The id of the ident that a reference that is not a definition refers to, in the layer that holds
  this reference.
  -/
  identId : IdentId
  /--
  The range of a reference to the ident `OutgoingRow.identId`, in the source of the module that
  contains this reference.
  -/
  range : Lsp.Range

/--
The references of the module `moduleId` whose parent declaration is `parent` and that are not
definitions.
-/
public def readOutgoing (r : ReadStatements) (moduleId : ModuleId) (parent : String)
    : IO (Array OutgoingRow) := do
  if isTooLong parent then
    return #[]
  collectRows r.selectOutgoing #[.int moduleId.value, .text parent] fun s => do
    let (identId, range) ← s.row (IdentId × Lsp.Range)
    return { identId, range }

/-- The direct imports of the module `moduleId`, with merged flags. -/
public def readImports (r : ReadStatements) (moduleId : ModuleId) : IO (Array ImportRow) :=
  collectRows r.selectImportsOf #[.int moduleId.value] fun s => do
    let (module, isPrivate, isAll, kind) ← s.row (String × Bool × Bool × Nat)
    return { module := module.toName, isPrivate, isAll, metaKind := metaKindOf kind }

/-- A module that imports another one, with the flags of the import. -/
public structure ImporterRow where
  /--
  The id of a module that imports another module directly, in the layer that holds this importing
  module.
  -/
  moduleId : ModuleId
  /--
  Whether all imports of one imported module by the importing module `ImporterRow.moduleId` are
  private.
  -/
  isPrivate : Bool
  /--
  Whether at least one import of one imported module by the importing module
  `ImporterRow.moduleId` is an `import all`.
  -/
  isAll : Bool
  /--
  Whether the imports of one imported module by the importing module `ImporterRow.moduleId` are all
  `meta` imports, all imports without `meta`, or imports of both kinds (`LeanImportMetaKind.full`).
  -/
  metaKind : LeanImportMetaKind

/--
The modules of the layer of `r` that import the module `module` directly, each with the flags of
its import.
-/
public def readImporters (r : ReadStatements) (module : Name) : IO (Array ImporterRow) := do
  let module := module.toString
  if isTooLong module then
    return #[]
  collectRows r.selectImportedBy #[.text module] fun s => do
    let (moduleId, isPrivate, isAll, kind) ← s.row (ModuleId × Bool × Bool × Nat)
    return { moduleId, isPrivate, isAll, metaKind := metaKindOf kind }

/-- A definition of a constant: the id of its module and its range. -/
public structure DefinitionRow where
  /-- The id of a module that defines a constant, in the layer that holds this definition. -/
  moduleId : ModuleId
  /--
  The range of the definition of a constant in the source of the module `DefinitionRow.moduleId`.
  -/
  range : Lsp.Range

/-- The definitions of constants with the full name `name`. -/
public def readDefinitionsNamed (r : ReadStatements) (name : String) : IO (Array DefinitionRow) :=
  collectRows r.selectDefinitionsNamed #[.text name] fun s => do
    let (moduleId, range) ← s.row (ModuleId × Lsp.Range)
    return { moduleId, range }

/-- A definition of a constant with its full name. -/
public structure NamedDefinitionRow where
  /-- The id of a module that defines a constant, in the layer that holds this definition. -/
  moduleId : ModuleId
  /-- The full name of a constant that the module `NamedDefinitionRow.moduleId` defines. -/
  name : String
  /--
  The range of the definition of the constant `NamedDefinitionRow.name` in the source of the module
  `NamedDefinitionRow.moduleId`.
  -/
  range : Lsp.Range

/--
The definitions of all constants of the layer of `r`. The symbol search reads them from the live
layer, which has no `symbol` rows.
-/
public def readLiveDefinitions (r : ReadStatements) : IO (Array NamedDefinitionRow) :=
  collectRows r.selectLiveDefinitions #[] fun s => do
    let (moduleId, name, range) ← s.row (ModuleId × String × Lsp.Range)
    return { moduleId, name, range }

/-- A candidate of the symbol search: a row of `symbol` with the full name of its constant. -/
public structure SymbolCandidate where
  /--
  The id of the module that defines the constant `SymbolCandidate.name`, in the layer that holds
  this candidate of the symbol search.
  -/
  moduleId : ModuleId
  /--
  The id of the ident of the constant `SymbolCandidate.name`, in the layer that holds this
  candidate of the symbol search.
  -/
  identId : IdentId
  /-- Whether the constant `SymbolCandidate.name` is private. -/
  isPrivate : Bool
  /-- The full name of a constant that is a candidate of the symbol search. -/
  name : String

/-- The symbol candidates of a query (`ReadStatements.readSymbolCandidates`), for `for … in`. -/
public structure SymbolCandidates where
  /--
  The read statements of the layer from which a `for … in` loop reads candidates of the symbol
  search.
  -/
  statements : ReadStatements
  /--
  The FTS5 query that the user-facing names of the candidates of the symbol search match. A
  `for … in` loop reads these candidates from the layer of `SymbolCandidates.statements`.
  -/
  ftsQuery : String

/-- The symbols whose user-facing names match the FTS5 query `ftsQuery`, shortest names first. -/
public def readSymbolCandidates (r : ReadStatements) (ftsQuery : String) : SymbolCandidates := {
  statements := r
  ftsQuery
}

/-- Steps through the symbol candidates that `cands` stands for (`forInRows`). -/
public def SymbolCandidates.forIn
    {Acc : Type}
    (cands : SymbolCandidates) (init : Acc) (f : SymbolCandidate → Acc → IO (ForInStep Acc))
    : IO Acc :=
  forInRows cands.statements.selectSymbolCandidates #[.text cands.ftsQuery]
    (fun st => do
      let (moduleId, identId, isPrivate, name) ← st.row (ModuleId × IdentId × Bool × String)
      return { moduleId, identId, isPrivate, name })
    init f

public instance : ForIn IO SymbolCandidates SymbolCandidate where
  forIn cands init f := SymbolCandidates.forIn cands init f

/-- The range of the definition of the ident `identId` in the module `moduleId`. -/
public def readDefinitionRange? (r : ReadStatements) (identId : IdentId) (moduleId : ModuleId)
    : IO (Option Lsp.Range) :=
  r.selectDefinitionRange.firstRow? #[.int identId.value, .int moduleId.value] (·.row Lsp.Range)

end ReadStatements

end Lean.Server.ReferenceIndex
