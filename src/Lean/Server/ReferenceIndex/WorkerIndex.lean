/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Symbols
public import Lean.Server.ReferenceIndex.LiveLayer
public import Lean.Server.ReferenceIndex.Maintainer
public import Lean.Data.Lsp.Internal
public import Lean.Data.Lsp.InitShutdown
import Lean.Util.Path
import Lean.Server.Utils
import Lean.PrivateName
import Init.Data.ToString.Macro
import Init.Data.String.Legacy
import Init.Data.String.TakeDrop
import Init.Data.String.Search

/-!
# The reference index in file workers

In the `initialize` request of each file worker, the watchdog passes the paths of its live layer,
its delta and the base files of its library directories, and the ID of the worker. A file worker
reads these layers (`WorkerIndex`) for definition positions and auto-import (`queryModule`), and
writes the data of its open file into the live layer with a `LiveWriter`.
-/

namespace Lean.Server.ReferenceIndex
open Lean.Lsp

/-- The index of a file worker: the reader of the layers of its watchdog. -/
public structure WorkerIndex where
  /-- The reader with which a file worker reads the layers of the reference index. -/
  reader : Reader

/--
Sets up the reference index of a file worker from `opts?`, the options that the watchdog passed to
this file worker: the same layers as those of the watchdog (`Maintainer.layers`). Without options,
for example in a file worker that runs without a watchdog, the index has no layers.
-/
public def initWorkerIndex (opts? : Option WorkerIndexOptions) : IO WorkerIndex := do
  let layers : Array LayerSpec :=
    match opts? with
    | none => #[]
    | some opts =>
      #[{ kind := .live, path := opts.livePath }, { kind := .delta, path := opts.deltaPath }]
        ++ opts.basePaths.map ({ kind := .base, path := · })
  return { reader := ← Reader.new layers Reader.logBaseFileError }

/--
Runs `act` in a request session of `idx`, the reference index of a file worker
(`Reader.withRequestSession`).
-/
public def WorkerIndex.withRequestSession
    {Result : Type} (idx : WorkerIndex) (act : RequestSession → CancellableM Result)
    : CancellableM Result :=
  idx.reader.withRequestSession act

/--
The exact candidates for `x`, the unknown identifier of the auto-import query `q`, relative to the
open namespaces of `q`: `x` itself, `ns.x` for each open namespace `ns` unless `x` is in its
exception list, and the `from` name of each `open … renaming from → x`.
-/
def exactCandidates (q : LeanModuleQuery) : Array Name := Id.run do
  let x := q.identifier.toName
  let mut result := #[x]
  for o in q.openNamespaces do
    match o with
    | .allExcept ns exceptions =>
      if ! exceptions.contains x then
        result := result.push (ns ++ x)
    | .renamed «from» to =>
      if to == x then
        result := result.push «from»
  return result

/--
Answers an auto-import query in the module `currentModule`, without private names: all exact matches
by direct lookups, and then other names from the symbol index up to 10 results in total. Only
`currentModule` and the modules with a source file on the search path count.
-/
public def queryModule (s : RequestSession) (currentModule : Name) (q : LeanModuleQuery)
    : CancellableM LeanQueriedModule := do
  let cache ← IO.mkRef ({} : Std.HashMap Name Bool)
  let exact ←
    s.findDefinitionsNamed ((exactCandidates q).map (·.toString)) (isKept currentModule cache)
  let mut result : Array LeanIdentifier := #[]
  -- By module too: two modules can define the same name, and each is a possible import.
  let mut found : Std.HashSet (Name × Name) := {}
  for m in exact do
    if m.isPrivate then
      continue
    let decl := m.name.toName
    if ! found.contains (m.module, decl) then
      found := found.insert (m.module, decl)
      result := result.push { module := m.module, decl, isExactMatch := true }
  if result.size < 10 && !q.identifier.isEmpty then
    for m
        in ← s.findSymbols q.identifier (k := 10) (isPrivateIncluded := false)
          (keep := isKept currentModule cache) do
      if result.size ≥ 10 then
        break
      let decl := m.name.toName
      if ! found.contains (m.module, decl) then
        found := found.insert (m.module, decl)
        result := result.push { module := m.module, decl, isExactMatch := false }
  return result
where
  /--
  Whether the results of an auto-import query (`queryModule`) in `module` count. `cache` holds the
  answers for the modules that this query already asked for. The delta also holds the modules of
  library directories that only other watchdogs of the delta have on their search paths, and the
  artifacts of deleted modules. As in the other requests to the language server, a module counts if
  it has a source file. `currentModule` counts too, for its own declarations.
  -/
  isKept (currentModule : Name) (cache : IO.Ref (Std.HashMap Name Bool)) (module : Name)
      : IO Bool := do
    if module == currentModule then
      return true
    if let some isFound := (← cache.get)[module]? then
      return isFound
    let isFound := (← documentUriFromModule? module).isSome
    cache.modify (·.insert module isFound)
    return isFound

end Lean.Server.ReferenceIndex
