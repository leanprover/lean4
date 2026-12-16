import Std.Internal.UV

open Std.Internal.UV

/-!
`Child.wait` and `Child.exitCode` must agree when a child exits before `main` returns but the
event loop may not have reaped it yet (#16701). Shutdown may cancel both pending waits.
An exit code already observed by the event loop must remain available.

A task waits for a child that exits after 100 ms, while a `(sync := true)` continuation keeps the
event loop thread busy from the start until 150 ms after `main` returns.
-/

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then
    IO.sleep 100
    return 3
  let exited ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  discard exited.wait
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  let exitCode ← child.exitCode
  discard <| IO.asTask (prio := .dedicated) do
    let waited ← child.wait.toBaseIO
    let result ← IO.wait exitCode
    match waited, result with
    | .ok 3, .ok 3 => IO.println "wait and exitCode agree"
    | .error e, .error e' =>
      if e.isCanceled && e'.isCanceled then IO.println "wait and exitCode agree"
      else IO.println s!"unexpected errors: {e}, {e'}"
    | _, _ => IO.println s!"unexpected results: {waited}, {result}"
    IO.println s!"previously observed exit: {← exited.wait}"
    (← IO.getStdout).flush
  let started ← IO.Promise.new
  let fired ← (← Timer.mk 1 false).next
  discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
    started.resolve ()
    IO.sleep 400
  discard <| IO.wait started.result?
  IO.sleep 250
  return 0
