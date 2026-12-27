/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.System.IO
import Std.Sync.Mutex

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

/-- The directory and the held lock file of the build session of this process, if any. -/
builtin_initialize buildSession : Std.Mutex (Option (FilePath × IO.FS.Handle)) ←
  Std.Mutex.new none

/--
Returns the environment variables that make a `lean` process part of the build session of this
Lake process. The session is created on the first call. There is no session unless
`LAKE_LEAN_WORKER` is set, whose value is the number of workers `lean` should use.
-/
public def getBuildSessionEnv : IO (Array (String × Option String)) := do
  let some numWorkers ← IO.getEnv "LAKE_LEAN_WORKER"
    | return #[]
  let dir ← buildSession.atomically do
    if let some (dir, _) := (← get) then
      return dir
    let dir ← IO.FS.createTempDir
    let lock ← IO.FS.Handle.mk (dir / "session.lock") .write
    lock.lock (exclusive := true)
    set (some (dir, lock))
    return dir
  return #[("LEAN_BUILD_SESSION", some dir.toString), ("LEAN_BUILD_WORKERS", some numWorkers)]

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
  IO.FS.removeDirAll dir

end Lake
