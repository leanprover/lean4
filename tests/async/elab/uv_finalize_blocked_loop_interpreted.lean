import Std.Internal.UV

/-!
An interpreted program whose `main` returns while a blocked `(sync := true)` continuation keeps the
event loop thread busy must still end with its exit code (#16701). Finalization gives up on that
thread, so the tasks of the program are still running when `lean` ends, and `lean` must not finalize
what they use.

Each case runs in a child `lean --run` process whose `main` returns 7:

* `resumes`: the continuation returns 3.5 s later, after the wait for the loop thread has ended, and
  the loop thread then resolves the promise of a second timer, which runs a task.
* `waiter`: the continuation never returns, and a task waits for a timer that stays pending.
* `busy`: the continuation never returns, and a task keeps starting other tasks.

A child that has not exited after 15 s is killed.
-/

def childSource : String := r#"
import Std.Internal.UV
import Std.Sync.Mutex

open Std.Internal.UV

/-- Blocks the event loop thread from the continuation of a timer, for `ms` or for good. -/
def blockLoop (ms : Option UInt32) : IO Unit := do
  let m ← Std.BaseMutex.new
  m.lock
  let started ← IO.Promise.new
  let fired ← (← Timer.mk 10 false).nextResult
  discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
    started.resolve ()
    match ms with
    | some ms => IO.sleep ms
    | none => m.lock
  discard <| IO.wait started.result?

def main : List String → IO UInt32
  | ["resumes"] => do
    -- Due while the loop thread is blocked, so that it fires as soon as the continuation returns.
    let second ← (← Timer.mk 20 false).nextResult
    discard <| IO.mapTask (t := second.result?) fun _ => pure ()
    blockLoop (some 3500)
    return 7
  | ["waiter"] => do
    let pending ← (← Timer.mk 60000 false).nextResult
    discard <| IO.asTask (prio := .dedicated) do discard <| IO.wait pending.result?
    blockLoop none
    return 7
  | ["busy"] => do
    discard <| IO.asTask (prio := .dedicated) do
      repeat
        discard <| IO.asTask (prio := .dedicated) (pure ())
        IO.sleep 1
    blockLoop none
    return 7
  | args => throw <| .userError s!"unknown arguments {args}"
"#

def waitBounded (mode : String) (proc : IO.Process.Child {}) : IO String := do
  let start ← IO.monoMsNow
  repeat
    if let some code ← proc.tryWait then
      return s!"{mode}: exit code {code}"
    if (← IO.monoMsNow) - start > 15000 then
      proc.kill
      discard <| proc.wait
      return s!"{mode}: no exit within 15 s"
    IO.sleep 10
  unreachable!

#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "child.lean"
    IO.FS.writeFile file childSource
    let lean := (← IO.appPath).toString
    let modes := #["resumes", "waiter", "busy"]
    let procs ← modes.mapM fun mode =>
      IO.Process.spawn { cmd := lean, args := #["--run", file.toString, mode] }
    let results ← (modes.zip procs).mapM fun (mode, proc) => waitBounded mode proc
    unless results == modes.map (s!"{·}: exit code 7") do
      throw <| IO.userError (", ".intercalate results.toList)
