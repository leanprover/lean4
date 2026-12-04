/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Statements
public import Lean.Server.Ilean
public import Std.Data.HashMap.Basic
import Lean.PrivateName
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Length
import Init.While

/-!
# Indexer

The indexer copies module data (`Ilean`) into a layer, through a `WriteStatements`. The
watchdog uses it for the delta, `lean --ilean-index` for base files, and file workers for the live
layer.

To replace a module, the indexer deletes the old rows of the module, one key range per table, and
writes the new rows. The caller groups many modules into one transaction with `Indexer.withBatch`.

The dictionaries `name` and `ident` keep entries that no row uses any more after a rewrite.
`Indexer.sweepInTransaction` removes them.

A first build inserts all rows without the lookup indexes and creates them at its end
(`Indexer.finishFirstBuild`). SQLite builds an index from sorted entries in one pass, which is
faster than updating it with each row. Readers also take the lookup indexes as the mark of a
finished first build: until then, they treat the delta as empty.

The delta and the live layer sweep their dictionaries when their rewrites since the last sweep
reach their number of modules (`Indexer.sweepIfDue`).

An indexer is not for concurrent use: its owner serializes the calls. The caches of names and
idents live in the state of `Indexer.withBatch`, so they end with their write transaction.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/-- An indexer for one layer: the write statements on its connection, its kind and its counter. -/
public structure Indexer where
  /-- The write statements for the layer of the reference index that this indexer writes. -/
  statements : WriteStatements
  /-- The kind of the layer of the reference index that this indexer writes. -/
  kind : LayerKind
  /--
  The next counter for row ids in `symbol_trigram` of the layer that this indexer writes. The
  counter outlives a batch (`Indexer.withBatch`), so that row ids stay unique in this layer. The
  delta stores the counter in `delta_state` after each batch, and the next indexer of the delta
  continues from there. A base file needs no stored counter, because one indexer builds a base file
  from an empty file.
  -/
  symbolCounter : IO.Ref Nat

/-- The key of a constant ident: the name ids of its module and its name. -/
public structure IdentKey where
  /-- The id in the table `name` of the name of the module that declares a constant. -/
  moduleNameId : NameId
  /--
  The id in the table `name` of the name of a constant that the module `IdentKey.moduleNameId`
  declares.
  -/
  nameId : NameId
deriving Ord

/--
A symbol whose user-facing name one write transaction of an indexer adds to the trigram index.
-/
public structure Indexer.PendingTrigram where
  /-- The row id in the trigram index (`symbol_trigram`) of a symbol that a transaction added. -/
  rowId : TrigramRowId
  /-- The user-facing name of the symbol with the row id `Indexer.PendingTrigram.rowId`. -/
  userName : String

/-- The caches of one write transaction of an indexer (`Indexer.withBatch`). -/
public structure Indexer.Batch where
  /--
  The ids of the names that one write transaction of an indexer (`Indexer.withBatch`) read or
  added so far, by the text of each name. The ids are those of the layer that the indexer writes.
  -/
  nameIds : Std.TreeMap String NameId
  /--
  The ids of the constant idents that one write transaction of an indexer (`Indexer.withBatch`)
  read or added so far. The key of a constant ident holds the name id of its module and the name id
  of its constant.
  -/
  identIds : Std.TreeMap IdentKey IdentId compare
  /--
  The symbols that one write transaction of an indexer (`Indexer.withBatch`) added so far and whose
  user-facing names are not in the trigram index yet. `Indexer.withBatch` adds them at the end of
  the transaction, in the order of their row ids.
  -/
  pendingTrigrams : Array PendingTrigram
  /--
  The number of module rewrites and deletes of one write transaction of an indexer
  (`Indexer.withBatch`) so far. The state table of the layer of this indexer (`delta_state` or
  `live_state`) does not count them yet: `Indexer.withBatch` adds them at the end of the
  transaction. `Indexer.sweepIfDue` uses the count of the state table to find when a sweep is due.
  -/
  rewrites : Nat

/-- A monad with the caches of one write transaction of an indexer. -/
-- A `def`: its lift instance applies only to it, and never to a `StateT ?σ` whose state type is not
-- known yet, in each module that imports this one.
@[expose, implicit_reducible]
public def Indexer.BatchT (m : Type → Type) : Type → Type := StateT Indexer.Batch m

namespace Indexer.BatchT

variable {m : Type → Type} [Monad m]

public instance : Monad (BatchT m) := inferInstanceAs (Monad (StateT Batch m))

public instance : MonadLift m (BatchT m) := inferInstanceAs (MonadLift m (StateT Batch m))

public instance : MonadStateOf Batch (BatchT m) :=
  inferInstanceAs (MonadStateOf Batch (StateT Batch m))

public instance {Error : Type} [MonadExceptOf Error m] : MonadExceptOf Error (BatchT m) :=
  inferInstanceAs (MonadExceptOf Error (StateT Batch m))

/-- Runs a batch action over `IO` in a batch over `m`, with the same caches. -/
public instance [MonadLiftT IO m] : MonadLift (BatchT IO) (BatchT m) where
  monadLift act := fun b => monadLift (StateT.run act b)

end Indexer.BatchT

namespace Indexer

/-- An indexer for a layer of kind `kind`. -/
public def new (db : Connection) (kind : LayerKind) : IO Indexer := do
  let statements ← WriteStatements.new db
  return { statements, kind, symbolCounter := ← IO.mkRef (← statements.readNextSymbolCounter kind) }

/-- The connection of the indexer. -/
public def db (ix : Indexer) : Connection := ix.statements.db

/-- The id of the name `s` in the layer of the indexer `ix`, if this layer has the name. -/
def findNameId? (ix : Indexer) (s : String) : BatchT IO (Option NameId) := do
  if let some id := (← get).nameIds[s]? then
    return some id
  let some id ← ix.statements.readNameId? s
    | return none
  modify fun b => { b with nameIds := b.nameIds.insert s id }
  return some id

/--
The id of the name `s` in the layer of the indexer `ix`. Adds the name if this layer does not
have it.
-/
public def internName (ix : Indexer) (s : String) : BatchT IO NameId := do
  if let some id := (← get).nameIds[s]? then
    return id
  let id ← ix.statements.internName s
  modify fun b => { b with nameIds := b.nameIds.insert s id }
  return id

/--
The id of the ident of the constant with the name id `nameId` in the module with the name id
`moduleNameId`, in the layer of the indexer `ix`. Adds the ident if this layer does not have it.
-/
def internConstIdent (ix : Indexer) (moduleNameId nameId : NameId) : BatchT IO IdentId := do
  if let some id := (← get).identIds[{ moduleNameId, nameId : IdentKey }]? then
    return id
  let id ←
    (← ix.statements.readConstIdentId? moduleNameId nameId).getDM
      (ix.statements.addConstIdent moduleNameId nameId)
  modify fun b => { b with identIds := b.identIds.insert { moduleNameId, nameId } id }
  return id

/--
The id of the ident of the local variable with the number `number` in the module with the name id
`moduleNameId`, in the layer of the indexer `ix`. Adds the ident if this layer does not have it.
-/
def internLocalIdent (ix : Indexer) (moduleNameId : NameId) (number : Nat) : IO IdentId := do
  (← ix.statements.readLocalIdentId? moduleNameId number).getDM
    (ix.statements.addLocalIdent moduleNameId number)

/--
The id of the module `module` in the layer of the indexer `ix`, if this layer holds the module.
-/
def findModuleId? (ix : Indexer) (module : Name) : BatchT IO (Option ModuleId) := do
  let some nameId ← ix.findNameId? module.toString
    | return none
  ix.statements.readModuleId? nameId

/--
Deletes the data rows of the module with id `moduleId`, but not its `module` row. Counts as a
rewrite for `Indexer.sweepIfDue`.
-/
public def deleteModuleData (ix : Indexer) (moduleId : ModuleId) : BatchT IO Unit := do
  ix.statements.deleteModuleData moduleId
  modify fun b => { b with rewrites := b.rewrites + 1 }

/--
Deletes the module `module` and all its rows from the layer of the indexer `ix`. Returns whether
this layer held the module.
-/
public def deleteModule (ix : Indexer) (module : Name) : BatchT IO Bool := do
  let some moduleId ← ix.findModuleId? module
    | return false
  ix.deleteModuleData moduleId
  ix.statements.removeModuleRow moduleId
  return true

/-- An import of a module with the merged flags of its repetitions. -/
structure MergedImport where
  /-- The name of a module that one other module imports directly, one or more times. -/
  module : String
  /--
  Whether all imports of the module `MergedImport.module` by one importing module are private.
  -/
  isPrivate : Bool
  /--
  Whether at least one import of the module `MergedImport.module` by one importing module is an
  `import all`.
  -/
  isAll : Bool
  /--
  Whether the imports of the module `MergedImport.module` by one importing module are all
  `meta` imports, all imports without `meta`, or imports of both kinds (`LeanImportMetaKind.full`).
  -/
  metaKind : LeanImportMetaKind

/--
Merges the repeated imports of the same module in `imports`, in the order of the first import of
each module. A merged import is private only if all of its imports are, is an `import all` if one
of them is, and has the kind `full` if both `meta` imports and other imports exist.
-/
def mergeImports (imports : Array ImportInfo) : Array MergedImport := Id.run do
  let mut merged : Array MergedImport := #[]
  let mut indexOf : Std.HashMap String Nat := {}
  for i in imports do
    let metaKind : LeanImportMetaKind := if i.isMeta then .meta else .nonMeta
    match indexOf[i.module]? with
    | none =>
      indexOf := indexOf.insert i.module merged.size
      merged :=
        merged.push { module := i.module, isPrivate := i.isPrivate, isAll := i.isAll, metaKind }
    | some k =>
      merged :=
        merged.modify k fun m => {
          m with
          isPrivate := m.isPrivate && i.isPrivate
          isAll := m.isAll || i.isAll
          metaKind := if m.metaKind == metaKind then metaKind else .full
        }
  return merged

/--
Writes the rows of `ilean` for the module with id `moduleId`. Local variables get rows only if
`localNumber?` numbers them, and references that span several lines get none. A reference that the
module already has keeps its row. A declaration replaces its row. Writes no imports
(`Indexer.insertImports`).
-/
public def insertRows
    (ix : Indexer) (moduleId : ModuleId) (ilean : Ilean) (localNumber? : String → Option Nat)
    : BatchT IO Unit := do
  let moduleStr := ilean.module.toString
  let hasSymbols := ix.kind != .live
  -- A reference over several lines is the syntax of a term around an identifier with its own
  -- reference, such as `do c`, or of a generated constant, such as `unsafe_impl_1`. Without them,
  -- a query at a position reads only the references that start on its line.
  let mut refRows := ByteArray.empty
  for (ident, info) in ilean.references do
    let definition? := info.definition?.filter isOneLine
    let locs := definition?.toArray.map (·, true) ++ (info.usages.filter isOneLine).map (·, false)
    if locs.isEmpty then
      continue
    let identId? ←
      match ident with
      | .const m n => some <$> ix.internConstIdent (← ix.internName m) (← ix.internName n)
      | .fvar m id => (localNumber? id).mapM fun k => do ix.internLocalIdent (← ix.internName m) k
    let some identId := identId?
      | continue
    for (loc, isDef) in locs do
      let parent? ← loc.parentDecl?.mapM ix.internName
      refRows := WriteStatements.pushRefRow refRows moduleId loc.range identId isDef parent?
    if hasSymbols then
      if let (.const m n, some _) := (ident, definition?) then
        if m == moduleStr then
          let name := n.toName
          let userName := userFacingName n
          let counter ← ix.symbolCounter.modifyGet fun c => (c, c + 1)
          let rowId := symbolRowId userName.length counter
          ix.statements.addSymbol moduleId identId rowId (isPrivateName name)
          modify fun b => { b with pendingTrigrams := b.pendingTrigrams.push { rowId, userName } }
  -- One call of the binding for all references of the module.
  ix.statements.addRefs refRows
  for (name, d) in ilean.decls.toArray do
    ix.statements.addDecl moduleId (← ix.internName name) d.range d.selectionRange
where
  /-- Whether the reference at `loc` starts and ends on the same line. -/
  isOneLine (loc : RefInfo.Location) : Bool := loc.startPosLine == loc.endPosLine

/-- Writes the imports of `ilean` for the module with id `moduleId`. An import replaces its row. -/
public def insertImports (ix : Indexer) (moduleId : ModuleId) (ilean : Ilean) : BatchT IO Unit := do
  for i in mergeImports ilean.directImports do
    ix.statements.addImport moduleId (← ix.internName i.module) i.isPrivate i.isAll i.metaKind

/--
Replaces the data of `ilean.module` in a base file or the delta with `ilean`. `contentHash?` is the
content hash of the module artifact that `ilean` comes from. Writes no rows for local variables,
which these layers do not hold.
-/
public def writeModule (ix : Indexer) (ilean : Ilean) (contentHash? : Option UInt64)
    : BatchT IO Unit := do
  let moduleId ←
    match ← ix.findModuleId? ilean.module with
    | some moduleId =>
      ix.deleteModuleData moduleId
      ix.statements.setContentHash moduleId contentHash?
      pure moduleId
    | none => ix.statements.addModule (← ix.internName ilean.module.toString) contentHash?
  ix.insertRows moduleId ilean fun _ => none
  ix.insertImports moduleId ilean

/--
Runs `act` in one write transaction (`BEGIN IMMEDIATE`) of the indexer `ix`, with empty caches
(`Indexer.Batch`). In the delta, it also adds the module rewrites of `act` to `delta_state` and
stores the symbol counter (`Indexer.symbolCounter`), in the same transaction. In the live layer, it
adds these rewrites to `live_state`. At the end of `act`, it adds the user-facing names of the new
symbols to the trigram index, in the order of their row ids. The caches end with the transaction, so
that no cached id outlives a sweep of another writer.
-/
public def withBatch
    {m : Type → Type} {Result : Type}
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m] [MonadControlT IO m]
    (ix : Indexer) (act : BatchT m Result)
    : m Result :=
  controlAt IO fun runInBase =>
    ix.db.withImmediateTransaction <| runInBase do
      let (r, b) ←
        StateT.run act { nameIds := {}, identIds := {}, pendingTrigrams := #[], rewrites := 0 }
      -- The trigram index writes its pending data at each row id that is not above the one before
      -- it, and the row ids of symbols start with the name length.
      for { rowId, userName } in b.pendingTrigrams.qsort (·.rowId.value < ·.rowId.value) do
        ix.statements.addTrigram rowId userName
      if ix.kind == .delta then
        ix.statements.updateDeltaState b.rewrites (← (ix.symbolCounter.get : BaseIO Nat))
      else if ix.kind == .live then
        if b.rewrites > 0 then
          ix.statements.addLiveRewrites b.rewrites
      return r

/--
Creates the lookup indexes of the layer of the indexer `ix` and merges the segments of its symbol
index. This ends the first build of a base file or the delta.
-/
public def finishFirstBuild (ix : Indexer) : IO Unit := do
  ix.db.withImmediateTransaction do
    createLookupIndexes ix.db
    ix.statements.optimizeSymbols

/--
Removes the entries of `ident` and `name` that no row of the layer of the indexer `ix` uses, and
forgets the cached ids of the current batch (`Indexer.withBatch`). It runs in the write transaction
of this batch, so that no other batch can use an entry between the reads and the deletes of the
sweep.
-/
public def sweepInTransaction (ix : Indexer) : BatchT IO Unit := do
  ix.statements.sweep ix.kind
  modify fun b => { b with nameIds := {}, identIds := {} }

/-- Runs `VACUUM` if more than half of the pages of the file of the indexer `ix` are free. -/
def vacuumIfSparse (ix : Indexer) : IO Unit := do
  let free := (← ix.db.queryInt64? "PRAGMA freelist_count").getD 0
  let total := (← ix.db.queryInt64? "PRAGMA page_count").getD 0
  if total > 0 && free * 2 > total then
    ix.db.exec "VACUUM"

/--
Runs a sweep of the dictionaries `name` and `ident` of the delta or the live layer when the number
of module rewrites since the last sweep gets to the number of modules in this layer. Unused entries
come only from rewrites, so the dictionaries stay below about twice their used size. A sparse delta
also gets a `VACUUM`.
-/
public def sweepIfDue (ix : Indexer) : IO Unit := do
  let rewrites ← ix.statements.readRewrites ix.kind
  if rewrites == 0 then
    return
  if rewrites < (← ix.statements.readModuleCount) then
    return
  ix.withBatch do
    ix.sweepInTransaction
    ix.statements.resetRewrites ix.kind
  -- The live layer goes away with its session.
  if ix.kind == .delta then
    ix.vacuumIfSparse

end Indexer

end Lean.Server.ReferenceIndex
