import Std.Internal.UV

/-!
An interpreted program whose `main` returns while a blocked `(sync := true)` continuation keeps the
event loop thread busy must still end with its exit code (#16701). Finalization gives up on that
thread once no task runs, so a task that the loop thread starts afterwards may still run when `lean`
ends, and `lean` must not finalize what it uses.

Each case runs in a child `lean --run` process whose `main` returns 7:

* `resumes`: the continuation returns 3.5 s later, about when finalization gives up on the loop
  thread, which then resolves the promise of a second timer, which runs a task.
* `blocked`: the continuation never returns.
* `stdin`: the continuation blocks reading standard input, whose lock `exit()` would wait for. What
  `main` printed must still arrive.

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
  | ["blocked"] => do
    blockLoop none
    return 7
  | ["stdin"] => do
    let started ← IO.Promise.new
    let fired ← (← Timer.mk 10 false).nextResult
    discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
      started.resolve ()
      discard <| (← IO.getStdin).getLine
    discard <| IO.wait started.result?
    IO.print "printed"
    return 7
  | args => throw <| .userError s!"unknown arguments {args}"
"#

def waitBounded (mode : String) (proc : IO.Process.Child cfg) : IO String := do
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
    let modes := #["resumes", "blocked", "stdin"]
    -- Standard input stays open, so that a read of it never returns.
    let procs : Array (IO.Process.Child { stdin := .piped, stdout := .piped }) ← modes.mapM fun mode =>
      IO.Process.spawn { cmd := lean, args := #["--run", file.toString, mode], stdin := .piped, stdout := .piped }
    let results ← (modes.zip procs).mapM fun (mode, proc) => do
      return s!"{← waitBounded mode proc}, output {repr (← proc.stdout.readToEnd)}"
    unless results == modes.map (fun mode => s!"{mode}: exit code 7, output {repr (if mode == "stdin" then "printed" else "")}") do
      throw <| IO.userError (", ".intercalate results.toList)
