/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Statements
public import Lean.Server.Storage.LayeredStore
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.While

/-!
# Reader

The reader answers queries over all layers of the reference index. It is a layered store
(`Lean.Server.Storage.LayeredStore`) whose keys are modules: the live layer, then the delta, then
the base files in search-path order. A layer holds a module if its `module` table has a row for it,
and the first layer that holds a module owns it. Queries over many modules keep a row only if its
layer owns its module (the row filter).

Base files are immutable layers. The delta and the live layer are mutable, so each session reads
them in one read transaction. A delta in its first build counts as empty.

Layers store module names, not paths. Callers resolve the URIs of modules.

`Architecture.html` next to this file shows the layers, the processes that write them and the
queries over them.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp Lean.Server.Storage

/-- A layer of the reference index, as a reader sees it. -/
public abbrev LayerSpec := Storage.LayerSpec LayerKind

/--
A connection of a reader to one layer of the reference index, with its statements and caches. Not
for concurrent use: the connection pool of the reader gives it to one request session at a time.
-/
public structure LayerConn where
  /-- The SQLite connection of a reader to one layer of the reference index. -/
  db : Connection
  /--
  The statements for reads from one layer of the reference index, on the connection `LayerConn.db`.
  -/
  statements : ReadStatements
  /--
  The names of modules by their module ids in one layer of the reference index, as far as a
  `LayerConn` read them from this layer. For a mutable layer, they are only those of the current
  request session of the `LayerConn`, because a mutable layer can reuse the id of a deleted module.
  -/
  -- A tree map, because the pool passes connections between threads.
  moduleNames : IO.Ref (Std.TreeMap ModuleId Name)
  /--
  The names of the modules that the live layer holds in the current request session of a connection
  to the live layer. These modules are few. With them, `LayerConn.holds?` needs no query for a
  module that the live layer does not hold. `none` before the first request session, and in a
  connection to a layer of another kind.
  -/
  liveModules? : IO.Ref (Option (Std.HashSet String))

namespace LayerConn

/-- Opens a connection to the layer `spec`. -/
public def connect (spec : LayerSpec) : IO LayerConn := do
  let db ←
    match spec.kind with
    | .base => openBase spec.path
    | kind => openMutable spec.path kind (cacheKiB := 512)
  return {
    db
    statements := ← ReadStatements.new db
    moduleNames := ← IO.mkRef {}
    liveModules? := ← IO.mkRef none
  }

/--
Prepares the connection `c` to the layer `spec` for a new request session. Returns `false` if the
layer counts as empty in this request session: the delta counts as empty during its first build.
-/
public def startRequestSession (spec : LayerSpec) (c : LayerConn) : IO Bool := do
  if spec.kind != .base then
    c.moduleNames.set {}
  if spec.kind == .delta then
    if !(← checkHasLookupIndexes c.db) then
      return false
  if spec.kind == .live then
    let modules ← c.statements.readModuleNames
    c.liveModules?.set (some (.ofArray (modules.map (·.toString))))
  return true

/--
What the layer of the connection `c` holds for the module `module`: the id of the module in this
layer, or `none` if the layer does not hold the module.
-/
public def holds? (c : LayerConn) (module : String) : IO (Option ModuleId) := do
  if let some ms ← c.liveModules?.get then
    if ! ms.contains module then
      return none
  c.statements.readModuleId? module

/-- The name of the module with the id `moduleId` in the layer of the connection `c`. -/
public def readModuleName? (c : LayerConn) (moduleId : ModuleId) : IO (Option Name) := do
  if let some n := (← c.moduleNames.get)[moduleId]? then
    return some n
  let some n ← c.statements.readModuleName? moduleId
    | return none
  c.moduleNames.modify (·.insert moduleId n)
  return some n

end LayerConn

/--
What the layered store of a reader (`Lean.Server.Storage.LayeredStore`) needs to know about the
layers of the reference index.
-/
public def layerOps : LayerOps LayerKind LayerConn ModuleId where
  isImmutable kind := kind == .base
  connect := LayerConn.connect
  connectionOf c := c.db
  startRequestSession := LayerConn.startRequestSession
  holds? := LayerConn.holds?

/-- The reader of the reference index. Safe to use from many threads. -/
public structure Reader where
  /--
  The layered store (`Lean.Server.Storage.LayeredStore`) over the layers of a reader of the
  reference index, in order of precedence. Its keys are the names of modules.
  -/
  layeredStore : LayeredStore LayerKind LayerConn ModuleId
  /--
  The task that closes the connections of a reader to its layers after a while without use, until
  `Reader.close`.
  -/
  idleTimer : ServerTask Unit

/--
A request session of a reader of the reference index: the state of one request. Not for concurrent
use, because the connections of a request session to its layers are not.
-/
public structure RequestSession where
  /--
  The request session of the layered store of a reader (`Lean.Server.Storage.RequestSession`), with
  the connections of one request to the layers of the reference index.
  -/
  layeredRequestSession : Storage.RequestSession LayerKind LayerConn ModuleId

/--
The owner of a module in a request session: the first layer that holds it, with the module's id
there.
-/
structure Owner where
  /--
  The index in `RequestSession.layers` of the layer that owns a module in a request session: the
  first layer that holds this module.
  -/
  layerIndex : Nat
  /--
  The connection of a request session to the layer that owns a module in this request session
  (`Owner.layerIndex`).
  -/
  conn : LayerConn
  /-- The id of a module in the layer that owns this module in a request session. -/
  moduleId : ModuleId

/-- An ident with a reference at a position, with the range of that reference. -/
public structure IdentAt where
  /-- An ident that has a reference at the position of a query (`RequestSession.findAt`). -/
  ident : RefIdent
  /--
  The range of the reference to the ident `IdentAt.ident` at the position of a query
  (`RequestSession.findAt`).
  -/
  range : Lsp.Range

/-- The references of `RequestSession.findReferences`. -/
public structure FoundReferences where
  /--
  The references to an ident that `RequestSession.findReferences` found, ordered by layer and
  module. In each module, the definition comes first and the usages follow in position order.
  -/
  locations : Array RefLocation
  /--
  Whether `RequestSession.findReferences` stopped at its limit of locations, so that
  `FoundReferences.locations` lacks some of the references.
  -/
  isTruncated : Bool
  /--
  Whether the request session of `RequestSession.findReferences` left out a layer that can hold
  some of the references that this function looks for (`RequestSession.isPartial`). Only a constant
  can have references in such a layer: the references of a local variable are only in the live
  layer, which holds this local variable.
  -/
  isPartial : Bool

/-- A reference that is not a definition, with its ident. -/
public structure OutgoingRef where
  /-- The ident that a reference of `RequestSession.findOutgoing` refers to. -/
  ident : RefIdent
  /--
  The range of a reference of `RequestSession.findOutgoing`, which refers to the ident
  `OutgoingRef.ident` and is not a definition.
  -/
  range : Lsp.Range

namespace Reader

/--
Logs the error `e` of the layer `spec` to stderr if it concerns a base file that exists. Most
library directories have no base file, and the errors of the mutable layers pass: for example, the
delta is missing until a watchdog creates it.
-/
public def logBaseFileError (spec : LayerSpec) (e : IO.Error) : IO Unit := do
  if spec.kind == .base then
    if ← spec.path.pathExists then
      IO.eprintln s!"cannot read the reference index {spec.path}: {e}"

/--
Creates a reader for `layers`, in order of precedence, and starts the task that closes connections
after a while without use (`LayeredStore.startIdleTimer`). `onError` gets the errors of layers that
cannot be used, of a missing or damaged base file once until its stat changes, and the damage that a
query finds in the delta or the live layer, in each request. The task is dedicated, so a compiled
program that returns from `main` waits for it: until `Reader.close` and the next wake-up of the
task, which comes up to 10 seconds later.
-/
public def new (layers : Array LayerSpec) (onError : LayerSpec → IO.Error → IO Unit)
    : BaseIO Reader := do
  let layeredStore ← LayeredStore.new layerOps layers onError
  return { layeredStore, idleTimer := ← layeredStore.startIdleTimer }

/--
Runs `act` in a new request session (`LayeredStore.withRequestSession`). A delta that is in its
first build counts as empty. A base file that cannot be read is skipped until its stat changes. A
cancel request stops the session with `RequestCancellation`.
-/
public def withRequestSession
    {Result : Type} (r : Reader) (act : RequestSession → CancellableM Result)
    : CancellableM Result :=
  r.layeredStore.withRequestSession fun s => act { layeredRequestSession := s }

section Testing

/-! Only tests use the declarations of this section. -/

/--
Stops the task that closes the idle connections of the reader `r`, and closes these idle
connections.
-/
public def close (r : Reader) : BaseIO Unit := do
  r.idleTimer.cancel
  r.layeredStore.closeIdle 0

end Testing

end Reader

namespace RequestSession

/--
Whether the request session `s` left out a layer that can hold data: the delta during its first
build, for example, or a base file that exists but is damaged, has another format, or failed to
open. The queries of `s` then miss the data of that layer. For a base file that the maintainer
rejects in the same way, the delta holds the data instead, but `s` cannot know this.
-/
public def isPartial (s : RequestSession) : Bool := !s.layeredRequestSession.skippedLayers.isEmpty

/-- The connections of the request session `s` to its layers, in order of precedence. -/
public def layers (s : RequestSession) : Array (OpenLayer LayerKind LayerConn) :=
  s.layeredRequestSession.layers

/--
The first layer of the request session `s`, in order of precedence, that holds `module`. Cached for
the time of `s`.
-/
def findOwner? (s : RequestSession) (module : Name) : IO (Option Owner) := do
  let some o ← s.layeredRequestSession.findOwner? module.toString
    | return none
  let some l := s.layeredRequestSession.layers[o.layerIndex]?
    | return none
  return some { layerIndex := o.layerIndex, conn := l.conn, moduleId := o.info }

/--
The name of the module with the id `moduleId` in the layer `layerIndex`, if this layer owns the
module. Otherwise, a layer with higher precedence holds the module, and queries drop the rows of
this layer for it (the row filter).
-/
public def findOwnedModuleName? (s : RequestSession) (layerIndex : Nat) (moduleId : ModuleId)
    : IO (Option Name) := do
  let some l := s.layeredRequestSession.layers[layerIndex]?
    | return none
  let some module ← l.conn.readModuleName? moduleId
    | return none
  return if ← s.layeredRequestSession.owns layerIndex module.toString then some module else none

/--
The idents with a reference in `module` whose range contains `pos`, also at its end: editors expect
this for a cursor right after an identifier. Definitions come first, then usages, each in position
order.
-/
public def findAt (s : RequestSession) (module : Name) (pos : Lsp.Position)
    : IO (Array IdentAt) := do
  let some o ← s.findOwner? module
    | return #[]
  let c := o.conn
  let hits :=
    (← c.statements.readRefsOnLine o.moduleId pos.line).filter fun row =>
      row.range.start ≤ pos && pos ≤ row.range.end
  let sorted :=
    hits.qsort fun a b => (a.isDef && !b.isDef) || (a.isDef == b.isDef && a.range < b.range)
  let mut result := #[]
  let mut seen : Std.HashSet IdentId := {}
  for { range, identId, .. } in sorted do
    if seen.contains identId then
      continue
    seen := seen.insert identId
    if let some ident ← c.statements.readRefIdent? identId then
      result := result.push { ident, range }
  return result

/-- The module that a `RefIdent` names. -/
def identModule (ident : RefIdent) : Name :=
  match ident with
  | .const m _ | .fvar m _ => m.toName

/--
`RequestSession.findReferences` in `IO`. Stops before the next layer after a cancel request of
`cancelTk`.
-/
def scanReferences
    (s : RequestSession) (ident : RefIdent) (isDefinitionIncluded : Bool) (limit : Nat)
    (keep : Name → IO Bool) (cancelTk : RequestCancellationToken)
    : IO FoundReferences := do
  let layerIndices ←
    match ident with
    | .const .. => pure (Array.range s.layeredRequestSession.layers.size)
    | .fvar .. =>
      match ← s.findOwner? (identModule ident) with
      | some o => pure #[o.layerIndex]
      | none => pure #[]
  let mut result : Array (Nat × RefLocation) := #[]
  let mut isTruncated := false
  let mut keepCache : Std.HashMap (Nat × ModuleId) (Option Name) := {}
  for layerIndex in layerIndices do
    if ← cancelTk.wasCancelledByCancelRequest then
      break
    let some l := s.layeredRequestSession.layers[layerIndex]?
      | continue
    let c := l.conn
    let some identId ← c.statements.readIdentId? ident
      | continue
    for { moduleId, read } in c.statements.readRefsOfIdent identId isDefinitionIncluded do
      let module? ←
        match keepCache[(layerIndex, moduleId)]? with
        | some m? => pure m?
        | none =>
          let m? ← (← s.findOwnedModuleName? layerIndex moduleId).filterM keep
          keepCache := keepCache.insert (layerIndex, moduleId) m?
          pure m?
      let some module := module?
        | continue
      if result.size ≥ limit then
        isTruncated := true
        break
      result := result.push (layerIndex, ← read module)
    if isTruncated then
      break
  let sorted :=
    result.qsort fun (i1, l1) (i2, l2) =>
      if i1 != i2 then
        i1 < i2
      else if l1.module != l2.module then
        Name.lt l1.module l2.module
      else if l1.isDef != l2.isDef then
        l1.isDef
      else
        l1.range < l2.range
  return {
    locations := sorted.map (·.2)
    isTruncated
    isPartial := s.isPartial && ident matches .const ..
  }

/--
The references to `ident` in all layers of the request session `s`, after the row filter
(`RequestSession.findOwnedModuleName?`). Stops after `limit` locations that `keep` accepts and then sets
`FoundReferences.isTruncated`. A local variable has references only in the layer that owns its
module. A cancel request ends it with `RequestCancellation`, also between layers.

The result is ordered by layer and module, and in each module the definition comes first and the
usages follow in position order.
-/
public def findReferences
    (s : RequestSession) (ident : RefIdent) (isDefinitionIncluded : Bool) (limit : Nat)
    (keep : Name → IO Bool)
    : CancellableM FoundReferences := do
  let found ← (scanReferences s ident isDefinitionIncluded limit keep (← read) : IO _)
  -- `scanReferences` stops before the next layer after a cancel request.
  CancellableM.checkCancelled
  return found

/-- The definition of `ident`: the owner of the module that `ident` names holds it. -/
public def findDefinition? (s : RequestSession) (ident : RefIdent) : IO (Option RefLocation) := do
  let module := identModule ident
  let some o ← s.findOwner? module
    | return none
  let some identId ← o.conn.statements.readIdentId? ident
    | return none
  o.conn.statements.readDefinition? identId o.moduleId module

/-- The references in `module` whose parent declaration is `parent` and that are not definitions. -/
public def findOutgoing (s : RequestSession) (module : Name) (parent : String)
    : IO (Array OutgoingRef) := do
  let some o ← s.findOwner? module
    | return #[]
  let c := o.conn
  let mut idents : Std.HashMap IdentId (Option RefIdent) := {}
  let mut result := #[]
  for { identId, range } in ← c.statements.readOutgoing o.moduleId parent do
    let ident? ←
      match idents[identId]? with
      | some i? => pure i?
      | none =>
        let i? ← c.statements.readRefIdent? identId
        idents := idents.insert identId i?
        pure i?
    if let some ident := ident? then
      result := result.push { ident, range }
  return result

/-- The direct imports of `module`, with merged flags. -/
public def findImports (s : RequestSession) (module : Name) : IO (Array ImportRow) := do
  let some o ← s.findOwner? module
    | return #[]
  o.conn.statements.readImports o.moduleId

/--
The modules that import `module` directly, after the row filter
(`RequestSession.findOwnedModuleName?`).
-/
public def findImporters (s : RequestSession) (module : Name) : IO (Array ImportRow) := do
  let mut result := #[]
  for h : layerIndex in [0:s.layers.size] do
    let c := s.layers[layerIndex].conn
    for { moduleId, isPrivate, isAll, metaKind } in ← c.statements.readImporters module do
      if let some importer ← s.findOwnedModuleName? layerIndex moduleId then
        result := result.push { module := importer, isPrivate, isAll, metaKind }
  return result

end RequestSession

end Lean.Server.ReferenceIndex
