/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.System.IO
import Std.Sync.Mutex
import Init.System.Platform
import Init.Data.String.Search
import Lean.Data.Json

/-!
# PROTOTYPE: Build Sessions

A build session tells the `lean` processes of one build that they belong together: for the time
of the session, no `.olean` file that exists changes. Lake promises this for one build, in which
it builds each module at most once and before the modules that import it.

Lake only creates a directory, holds an exclusive lock on `session.lock` in it, and passes the
directory to its `lean` build steps in `LEAN_BUILD_SESSION`. What `lean` does with the session is
its own business; see `run_in_build_session` in `shell.cpp`.
-/

open System

namespace Lake
open Lean (Json)

/-- The directory and the held lock file of the build session of this process, if any. -/
builtin_initialize buildSession : Std.Mutex (Option (FilePath × IO.FS.Handle)) ←
  Std.Mutex.new none

/--
Returns the environment variables that make a `lean` process part of the build session of this
Lake process. The session is created on the first call.

There is a session only on Linux and only if `LAKE_LEAN_WORKER` is set to a positive number.
`1` lets `lean` use at most one worker per CPU; a larger number is the most workers it may use.
A worker starts when a build step first needs it.
-/
public def getBuildSessionEnv : IO (Array (String × Option String)) := do
  if System.Platform.isWindows || System.Platform.isOSX || System.Platform.isEmscripten then
    return #[]
  let some numWorkers := (← IO.getEnv "LAKE_LEAN_WORKER").bind (·.toNat?)
    | return #[]
  if numWorkers == 0 then
    return #[]
  let dir ← buildSession.atomically do
    if let some (dir, _) := (← get) then
      return dir
    let dir ← IO.FS.createTempDir
    let lock ← IO.FS.Handle.mk (dir / "session.lock") .write
    lock.lock (exclusive := true)
    set (some (dir, lock))
    return dir
  return #[("LEAN_BUILD_SESSION", some dir.toString),
    ("LEAN_BUILD_WORKERS", if numWorkers == 1 then none else some (toString numWorkers))]

/-- Waits until no worker socket is left in `dir`, for at most `fuel` polls of 5 ms. -/
def waitForWorkers (dir : FilePath) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← dir.readDir).any (·.path.extension == some "sock") then
      IO.sleep 5
      waitForWorkers dir fuel

/-- Ends the build session of this process and waits until its workers have exited. -/
public def endBuildSession : IO Unit := do
  let some (dir, lock) ← buildSession.atomically (modifyGet fun s => (s, none))
    | return
  -- The workers wait for this lock. Each removes its socket before it exits.
  lock.unlock
  waitForWorkers dir 2000
  -- for experiments: keep what the workers wrote to their standard error
  if let some logFile ← IO.getEnv "LAKE_LEAN_WORKER_LOG" then
    let mut log := ""
    for entry in (← dir.readDir) do
      if entry.path.extension == some "log" then
        log := log ++ (← IO.FS.readFile entry.path)
    IO.FS.writeFile logFile log
  /- `LAKE_LEAN_WORKER_STATS=<file>`: write what the workers held at the end of the session, for
     tools that measure a build. A worker's own size during the build depends on which requests
     it served when; what it holds at the end only grows with what the build imports. -/
  if let some statsFile ← IO.getEnv "LAKE_LEAN_WORKER_STATS" then
    let mut workers : Nat := 0
    let mut started : Nat := 0
    let mut requests : Nat := 0
    let mut sumKB : Nat := 0
    let mut maxKB : Nat := 0
    let mut lazyKB : Nat := 0
    for entry in (← dir.readDir) do
      if entry.path.extension == some "stats" then
        let .ok json := Json.parse (← IO.FS.readFile entry.path) | continue
        let get (k : String) : Nat := (json.getObjValAs? Nat k).toOption.getD 0
        started := started + 1
        requests := requests + get "requests"
        -- a worker that exited earlier because it was idle holds nothing at the end
        if (json.getObjValAs? Bool "atSessionEnd").toOption.getD true then
          workers := workers + 1
          sumKB := sumKB + get "heldKB"
          maxKB := max maxKB (get "heldKB")
          lazyKB := lazyKB + get "lazyFreeKB"
    IO.FS.writeFile statsFile <| (Json.mkObj [
      ("workers", .num workers), ("workersStarted", .num started), ("requests", .num requests), ("heldSumKB", .num sumKB),
      ("heldMaxKB", .num maxKB), ("lazyFreeSumKB", .num lazyKB)]).compress ++ "\n"
  IO.FS.removeDirAll dir

end Lake
