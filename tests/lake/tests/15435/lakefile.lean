module
import Lake

/-! # Facet key resolution and synchronous fetching (#15435)

Exercise package-elided, package-named and module facet dependencies, and check
that Lake fetches facets of static targets directly rather than in an async job
continuation while still using continuations for dynamic custom targets.
-/
open Lake DSL

package test

lean_lib Lib

lean_exe a where
  root := `A

lean_lib NeedsElided where
  needs := #[`@/a:exe]

lean_lib NeedsNamed where
  needs := #[`@test/a:exe]

lean_lib NeedsModule where
  needs := #[`+Lib:c.o.noexport]

lean_lib NeedsDup where
  needs := #[`@/a:exe, `@/a:exe]

lean_lib Plugged where
  plugins := #[`@/Lib:shared]

lean_lib Linked where
  moreLinkLibs := #[`@/Lib:shared]

lean_lib Delayed where
  plugins := #[`@/delayed:shared]

lean_lib CycleA where
  needs := #[`@/CycleB:extraDep]

lean_lib CycleB where
  needs := #[`@/CycleA:extraDep]

/--
Fails unless `key` is already present in the build store.

The targets below run with `LEAN_NUM_THREADS=1`: the top-level fetch holds the
only worker and nothing after the facet fetch waits on a task, so a fetch
deferred to an async continuation cannot have run yet.
-/
def checkStored (key : BuildKey) : FetchM (Job Unit) := do
  let stored ← FetchM.ofFn fun _ _ _ store _ log => do
    return .ok ((← store.get).contains key) log
  unless stored do
    error s!"`{key}` was not fetched before the fetch function that names it returned"
  return .nil

target pluginsFetched : Unit := do
  let some lib ← findLeanLib? `Lib | error "library `Lib` not found"
  let some mod ← findModule? `Plugged.M1 | error "module `Plugged.M1` not found"
  discard mod.presetup.fetch
  checkStored lib.shared.key

target linkLibsFetched : Unit := do
  let some lib ← findLeanLib? `Lib | error "library `Lib` not found"
  let some mod ← findModule? `Linked | error "module `Linked` not found"
  discard mod.dynlib.fetch
  checkStored lib.shared.key

target needsFetched : Unit := do
  let some exe ← findLeanExe? `a | error "executable `a` not found"
  let some lib ← findLeanLib? `NeedsElided | error "library `NeedsElided` not found"
  discard lib.extraDep.fetch
  checkStored exe.exe.key

target buildKeyFetched : Unit := do
  let some lib ← findLeanLib? `Lib | error "library `Lib` not found"
  let some mod ← findModule? `Lib | error "module `Lib` not found"
  let libKey := lib.shared.key
  discard libKey.fetch
  discard <| checkStored libKey
  let modKey := mod.coExport.key
  discard modKey.fetch
  checkStored modKey

/-- A promise resolved by `delayedFetched` after `Delayed`'s `presetup` fetch returns. -/
target releasePromise : IO.Promise Unit := do
  return .pure (← IO.Promise.new)

/-- Produces `Lib` only after `releasePromise` is resolved. -/
target delayed : LeanLib := do
  let promise ← (← releasePromise.fetch).await
  let some lib ← findLeanLib? `Lib | error "library `Lib` not found"
  return .ofTask <| promise.result?.map fun _ => .ok lib {}

/-- Terminates only if `delayed:shared` is still fetched in an async continuation. -/
target delayedFetched : Unit := do
  let promise ← (← releasePromise.fetch).await
  let some mod ← findModule? `Delayed | error "module `Delayed` not found"
  let job ← mod.presetup.fetch
  promise.resolve ()
  return job.map fun _ => ()
