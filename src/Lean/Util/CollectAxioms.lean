/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.MonadEnv
import Lean.OriginalConstKind
public import Lean.CoreM
import Lean.Util.LakePath
import Lean.Util.Path
import Lean.Data.Json

namespace Lean

/-- Result of `collectAxiomsCore`. -/
public structure CollectedAxioms where
  /-- Axioms found in the loaded part of the constant's dependencies, sorted. -/
  axioms : Array Name := #[]
  /--
  Imported constants the constant depends on whose bodies are not loaded, sorted: under the module
  system, imported theorems and non-exposed definitions are represented as axioms. The axioms such
  constants depend on cannot be collected from the current environment.
  -/
  unresolved : Array Name := #[]
  deriving Inhabited

namespace CollectAxioms

structure Context where
  env : Environment
  /-- Do not inspect imported declarations other than axioms. -/
  localOnly : Bool := false

structure State where
  /-- Cache mapping constants to their final dependencies. -/
  seen       : NameMap CollectedAxioms := {}
  /-- Axioms accumulated for the current constant being processed. -/
  axioms     : NameSet := {}
  /-- Constants without loaded body accumulated for the current constant being processed. -/
  unresolved : NameSet := {}
  /-- Visit index of each constant on `stack`. -/
  index      : NameMap Nat := {}
  /--
  Visited constants whose dependency cycle has not been completed yet, in visit order. Their
  results are not final until the walk returns to the first constant of the cycle.
  -/
  stack      : Array Name := #[]
  /-- Lowest index of a constant on `stack` reached from the current constant. -/
  lowlink    : Nat := 0

abbrev M := ReaderT Context $ StateM State

def runM (env : Environment) (x : M α) (localOnly := false) : α :=
  x.run { env, localOnly } |>.run' {}

def insertArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

/--
Collect axioms reachable from constant `c`. Results are cached in `State.seen`.

When processing a constant not found in the cache, the function temporarily clears the
accumulators, recurses into the constant's dependencies, and merges the collected names back.
Dependency cycles (e.g., inductives ↔ constructors) are handled as in Tarjan's strongly connected
components algorithm: all constants of a cycle depend on the same axioms, which are known and
cached once the walk returns to the first constant of the cycle.
-/
partial def collect (c : Name) : M Unit := do
  let { env, localOnly } ← read
  let s ← get
  if let some r := s.seen.find? c then
    modify fun s => { s with
      axioms     := insertArray s.axioms r.axioms
      unresolved := insertArray s.unresolved r.unresolved
    }
    return
  if let some i := s.index.find? c then
    -- `c` is part of a cycle still being walked; its dependencies reach the accumulators of the
    -- cycle's first constant through the walk in progress.
    modify fun s => { s with lowlink := min s.lowlink i }
    return
  -- Recurse: temporarily clear the accumulators to isolate this constant's contribution.
  let savedAxioms := s.axioms
  let savedUnresolved := s.unresolved
  let savedLowlink := s.lowlink
  let idx := s.stack.size
  modify fun s => { s with
    axioms := {}, unresolved := {}, lowlink := idx
    index := s.index.insert c idx, stack := s.stack.push c
  }
  let collectExpr (e : Expr) : M Unit := e.getUsedConstants.forM collect
  -- Take constants from the kernel env, which may differ from the elab env for (async) errors.
  let info? := env.checked.get.find? c
  let info? :=
    if localOnly && (env.getModuleIdxFor? c).isSome && !(info? matches some (.axiomInfo _)) then
      none
    else info?
  match info? with
  | some (.axiomInfo v)  =>
      -- An imported axiom of another original kind is a declaration whose body is not loaded.
      -- Declarations of the current module rejected by the kernel are such axioms as well, but
      -- there is nothing further to resolve for them.
      if (env.getModuleIdxFor? c).isSome && !(getOriginalConstKind? env c matches some .axiom) then
        modify fun s => { s with unresolved := s.unresolved.insert c }
      else
        modify fun s => { s with axioms := s.axioms.insert c }
      collectExpr v.type
  | some (.defnInfo v)   => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v)    => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _)   => pure ()
  | some (.ctorInfo v)   => collectExpr v.type
  | some (.recInfo v)    => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM collect
  | none                 => pure ()
  let s ← get
  let result : CollectedAxioms := {
    axioms     := s.axioms.toArray.qsort Name.lt
    unresolved := s.unresolved.toArray.qsort Name.lt
  }
  if s.lowlink == idx then
    -- `c` is the first constant of its cycle (if any): the result is final for all its members.
    let members := s.stack.extract idx
    modify fun s => { s with
      seen  := members.foldl (init := s.seen) (·.insert · result)
      index := members.foldl (init := s.index) (·.erase ·)
      stack := s.stack.shrink idx
    }
  modify fun s => { s with
    axioms     := insertArray savedAxioms result.axioms
    unresolved := insertArray savedUnresolved result.unresolved
    lowlink    := min savedLowlink s.lowlink
  }

/-- Collect axioms for `c` and return its result from the cache. -/
def collectAndGet (c : Name) : M CollectedAxioms := do
  collect c
  let some r := (← get).seen.find? c | panic! s!"collectAndGet: '{c}' not in seen after collect"
  return r

/--
Collect the axioms of each constant in `cs` in one traversal: the cache is shared, so dependencies
common to several constants are walked only once.
-/
def collectMany (cs : Array Name) : M (Array CollectedAxioms) :=
  cs.mapM collectAndGet

end CollectAxioms

/--
Collects the axioms used by a constant as far as they can be determined from the current
environment, without consulting data of imported modules that is not loaded.

With `localOnly`, imported declarations other than axioms are not inspected at all, which avoids
walking the potentially large dependency closure in imported modules.
-/
public def collectAxiomsCore [Monad m] [MonadEnv m] (constName : Name) (localOnly := false) :
    m CollectedAxioms := do
  let env := (← getEnv).setExporting false
  return CollectAxioms.runM env (localOnly := localOnly) do
    CollectAxioms.collectAndGet constName

/--
Batched form of `collectAxiomsCore`: entry `i` of the result is `collectAxiomsCore consts[i]`. All
constants share one traversal, so the common part of their dependency closures is walked once in
total rather than once per constant.
-/
public def collectAxiomsCoreMany [Monad m] [MonadEnv m] (consts : Array Name)
    (localOnly := false) : m (Array CollectedAxioms) := do
  let env := (← getEnv).setExporting false
  return CollectAxioms.runM env (localOnly := localOnly) do
    CollectAxioms.collectMany consts

namespace CollectAxioms

/-- Request to `lake collect-axioms`. -/
public structure Request where
  /-- The direct imports of the requesting module. -/
  imports : Array Import
  searchPath : Array System.FilePath
  /-- The imported constants to collect the axioms of. -/
  consts : Array Name
  deriving ToJson, FromJson

/--
Implementation of `lake collect-axioms`: imports the modules of the request with all private data,
locating them via `importArts` and otherwise the search path, and returns the axioms of each
requested constant.
-/
public def handleRequest (req : Request) (importArts : NameMap ImportArtifacts) :
    IO (Array (Array Name)) := do
  searchPathRef.set req.searchPath.toList
  let env ← importModules req.imports {} (level := .private) (arts := importArts)
    (loadExts := false)
  return (runM env (collectMany req.consts)).map (·.axioms)

/-- Axioms of imported constants computed by `lake collect-axioms`, for the given imports. -/
builtin_initialize resolvedRef : IO.Ref (Array Import × NameMap (Array Name)) ←
  IO.mkRef (#[], {})

/--
Collects the axioms of imported constants whose bodies are not loaded by running
`lake collect-axioms` on the private data of the imported modules.
-/
def resolveImported (env : Environment) (fileName : String) (inServer : Bool)
    (consts : Array Name) : IO (NameMap (Array Name)) := do
  let imports := env.header.imports
  let (cachedImports, cached) ← resolvedRef.get
  -- `imports` should not change within a single worker process but let's just be safe in case of
  -- any other callers.
  let mut cached := if cachedImports == imports then cached else {}
  let missing := consts.filter (!cached.contains ·)
  unless missing.isEmpty do
    let req : Request := {
      imports
      searchPath := (← searchPathRef.get).toArray
      consts := missing
    }
    let out ← IO.Process.output (input? := (toJson req).compress ++ "\n") {
      cmd := (← determineLakePath).toString
      -- This query should neither build nor download anything.
      args := #["collect-axioms", fileName, "--no-build", "--no-cache"]
    }
    match out.exitCode with
    | 0 => pure ()
    | 3 => throw <| .userError <| "imports are out of date and must be rebuilt" ++
        if inServer then "; use the \"Restart File\" command in your editor." else ""
    | _ => throw <| .userError s!"`lake collect-axioms` failed:\n{out.stderr}\n\
        Use `lake check` to check the axioms used by the project instead."
    let results : Array (Array Name) ← IO.ofExcept <| Json.parse out.stdout >>= fromJson?
    unless results.size == missing.size do
      throw <| .userError "`lake collect-axioms` returned an unexpected number of results"
    for c in missing, axs in results do
      cached := cached.insert c axs
    resolvedRef.set (imports, cached)
  return cached

end CollectAxioms

/--
How `collectAxioms` handles imported declarations whose bodies are not loaded, such as imported
theorems under the module system.
-/
public inductive CollectAxioms.OnUnresolved where
  /-- Throw an error. -/
  | error
  /--
  Collect their axioms by running `lake collect-axioms`, which loads the private data of the
  imported modules in a separate process. This requires that data to be available and, in a Lake
  project, the imports to be up to date.

  The result may only be reported to the user, as `#print axioms` does, and must not influence
  elaboration: Lake does not rebuild a module when the proofs of its imports change, so anything
  derived from the result would not be invalidated.
  -/
  | interactive
  /-- Leave out their axioms. -/
  | ignore
  deriving Inhabited, BEq

/--
Completes the results of `collectAxiomsCoreMany consts` according to `onUnresolved`. All unresolved
constants are passed to a single `lake collect-axioms` run.
-/
def CollectAxioms.resolveMany [Monad m] [MonadEnv m] [MonadLog m] [MonadOptions m]
    [MonadLiftT IO m] (consts : Array Name) (results : Array CollectedAxioms)
    (onUnresolved : CollectAxioms.OnUnresolved) : m (Array (Array Name)) := do
  let some i := results.findIdx? (!·.unresolved.isEmpty) | return results.map (·.axioms)
  match onUnresolved with
  | .ignore => return results.map (·.axioms)
  | .error =>
    let unresolved := results[i]!.unresolved
    let shown := unresolved[:5].toArray.toList
    let more := if unresolved.size > 5 then s!" and {unresolved.size - 5} more" else ""
    (throw <| .userError s!"cannot collect the axioms of '{consts[i]!}': it depends on \
      imported declarations whose bodies are not loaded, {shown}{more}. Pass \
      `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for \
      display, or `onUnresolved := .ignore` to leave them out." : IO _)
  | .interactive =>
    let allUnresolved := results.foldl (init := ({} : NameSet)) fun acc r =>
      CollectAxioms.insertArray acc r.unresolved
    let env ← getEnv
    let fileName ← getFileName
    let inServer := Elab.inServer.get (← getOptions)
    let resolved ← (show IO _ from
      try
        CollectAxioms.resolveImported env fileName inServer allUnresolved.toArray
      catch e =>
        throw <| .userError s!"failed to collect the axioms of imported declarations: {e}")
    return results.map fun { axioms, unresolved } =>
      if unresolved.isEmpty then axioms else
        let all := unresolved.foldl (init := CollectAxioms.insertArray {} axioms) fun acc c =>
          CollectAxioms.insertArray acc (resolved.getD c #[])
        all.toArray.qsort Name.lt

/--
Collects all axioms transitively used by a constant.

Under the module system, the proofs and non-exposed bodies of imported declarations are not
loaded. `onUnresolved` determines what happens if the constant depends on such declarations.
-/
public def collectAxioms [Monad m] [MonadEnv m] [MonadLog m] [MonadOptions m] [MonadLiftT IO m]
    (constName : Name) (onUnresolved : CollectAxioms.OnUnresolved := .error) : m (Array Name) := do
  let results ← CollectAxioms.resolveMany #[constName] #[← collectAxiomsCore constName] onUnresolved
  return results[0]!

/--
Batched form of `collectAxioms`: entry `i` of the result holds the axioms used by `consts[i]`, with
any axiom in `except` removed. This is much faster than mapping `collectAxioms` over many
constants, which walks the shared part of their dependency closures again for every constant: here
the traversal is shared, as is the single `lake collect-axioms` run for `onUnresolved :=
.interactive`. With `onUnresolved := .error`, the error names the first constant that depends on
imported declarations whose bodies are not loaded.

Passing an allowlist as `except` leaves just the unexpected axioms of each constant, which for an
audit is usually none.
-/
public def collectAxiomsMany [Monad m] [MonadEnv m] [MonadLog m] [MonadOptions m]
    [MonadLiftT IO m] (consts : Array Name) (onUnresolved : CollectAxioms.OnUnresolved := .error)
    (except : NameSet := {}) : m (Array (Array Name)) := do
  let results ← CollectAxioms.resolveMany consts (← collectAxiomsCoreMany consts) onUnresolved
  if except.isEmpty then
    return results
  return results.map (·.filter (!except.contains ·))

end Lean
