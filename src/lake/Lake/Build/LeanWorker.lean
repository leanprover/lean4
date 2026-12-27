/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.System.IO
import Init.System.Promise
import Std.Sync.Mutex
import Std.Data.HashMap
import Lean.Data.Json

/-!
# PROTOTYPE: Shared Lean Build Process

A `LeanWorker` is a `lean --build-worker` process that elaborates many modules. All module builds
that use the same `lean` and `LEAN_PATH` share one worker, so each `.olean` file is opened and
mapped once per build instead of once per importing module.
-/

open System Lean

namespace Lake

instance : Nonempty IO.Process.Output := ⟨{ exitCode := 0, stdout := "", stderr := "" }⟩

/-- A running `lean --build-worker` process. -/
public structure LeanWorker where
  private mk ::
  /-- The request pipe; `none` after shutdown. -/
  private stdin : IO.Ref (Option IO.FS.Handle)
  /-- The requests without a response so far. -/
  private pending : IO.Ref (Std.HashMap Nat (IO.Promise IO.Process.Output))
  private nextId : IO.Ref Nat
  /-- Whether the response pipe has been closed. -/
  private dead : IO.Ref Bool
  /-- Waits for the process to exit. -/
  private wait : IO UInt32

structure LeanWorkerResponse where
  id : Nat
  exitCode : Nat
  stdout : String
  stderr : String
  deriving FromJson

/-- The running workers by `lean` path and `LEAN_PATH`. -/
builtin_initialize leanWorkers : Std.Mutex (Std.HashMap String (Array LeanWorker)) ←
  Std.Mutex.new {}

/-- Resolves the requests of `w` with the responses read from `stdout` until the pipe is closed. -/
partial def LeanWorker.readLoop (w : LeanWorker) (stdout : IO.FS.Handle) : IO Unit := do
  let line ← stdout.getLine
  if line.isEmpty then
    return
  if let .ok (resp : LeanWorkerResponse) := Json.parse line >>= fromJson? then
    let promise? ← w.pending.modifyGet fun pending => (pending[resp.id]?, pending.erase resp.id)
    if let some promise := promise? then
      promise.resolve {
        exitCode := resp.exitCode.toUInt32, stdout := resp.stdout, stderr := resp.stderr
      }
  w.readLoop stdout

/-- Fails all requests of `w` that have no response. -/
def LeanWorker.failPending (w : LeanWorker) : BaseIO Unit := do
  w.dead.set true
  let pending ← w.pending.swap {}
  for (_, promise) in pending do
    promise.resolve {
      exitCode := 255, stdout := "", stderr := "the Lean build worker exited unexpectedly"
    }

/--
Returns a worker for `lean` and `leanPath`. Up to `maxWorkers` workers are started, one per call;
after that, the worker with the fewest requests in flight is returned.
-/
public def getLeanWorker (lean : FilePath) (leanPath : String) (maxWorkers : Nat := 1)
    (args : Array String := #[]) : IO LeanWorker :=
  leanWorkers.atomically do
    let key := s!"{lean}\n{leanPath}"
    let workers := (← get).getD key #[]
    if workers.size ≥ maxWorkers then
      let mut best? : Option (LeanWorker × Nat) := none
      for w in workers do
        let load := (← w.pending.get).size
        if best?.all (load < ·.2) then
          best? := some (w, load)
      if let some (w, _) := best? then
        return w
    let child ← IO.Process.spawn {
      cmd := lean.toString
      args := #["--build-worker"] ++ args
      env := #[("LEAN_PATH", leanPath)]
      stdin := .piped, stdout := .piped, stderr := .inherit
    }
    let (stdin, child) ← child.takeStdin
    let w : LeanWorker := {
      stdin := ← IO.mkRef (some stdin)
      pending := ← IO.mkRef {}
      nextId := ← IO.mkRef 0
      dead := ← IO.mkRef false
      wait := child.wait
    }
    discard <| IO.asTask (prio := .dedicated) do
      try w.readLoop child.stdout finally w.failPending
    modify (·.insert key (workers.push w))
    return w

/-- Runs `lean` with the given command line in the worker and waits for the result. -/
public def LeanWorker.request (w : LeanWorker) (args : Array String) : IO IO.Process.Output := do
  let id ← w.nextId.modifyGet fun id => (id, id + 1)
  let promise ← IO.Promise.new
  w.pending.modify (·.insert id promise)
  let some stdin ← w.stdin.get
    | throw <| .userError "the Lean build worker has been shut down"
  if (← w.dead.get) then
    throw <| .userError "the Lean build worker exited unexpectedly"
  -- one call, so that the stream lock keeps concurrent requests apart
  stdin.putStr ((Json.mkObj [("id", toJson id), ("args", toJson args)]).compress ++ "\n")
  stdin.flush
  let some out ← IO.wait promise.result?
    | throw <| .userError "the Lean build worker dropped a request"
  return out

/-- Closes the request pipes of all workers and waits for them to exit. -/
public def shutdownLeanWorkers : IO Unit := do
  let workers ← leanWorkers.atomically (modifyGet fun workers => (workers, {}))
  -- dropping the last reference closes the pipe, which ends the worker's request loop
  for (_, ws) in workers do
    for w in ws do
      w.stdin.set none
  for (_, ws) in workers do
    for w in ws do
      discard <| w.wait

end Lake
