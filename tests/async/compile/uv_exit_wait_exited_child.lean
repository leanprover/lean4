import Std.Internal.UV

open Std.Internal.UV

/-!
A `Child.wait` that started before `main` returned must report the exit code of a child that exited
before the program started finishing, even if the event loop thread had not reaped it yet (#16701).

A task waits for a child that exits after 100 ms, while a `(sync := true)` continuation keeps the
event loop thread busy from the start until 150 ms after `main` returns.
-/

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then
    IO.sleep 100
    return 3
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  discard <| IO.asTask (prio := .dedicated) do
    match ← child.wait.toBaseIO with
    | .ok code => IO.println s!"wait: exit code {code}"
    | .error e => IO.println s!"wait: {e}"
    (← IO.getStdout).flush
  let started ← IO.Promise.new
  let fired ← (← Timer.mk 1 false).next
  discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
    started.resolve ()
    IO.sleep 400
  discard <| IO.wait started.result?
  IO.sleep 250
  return 0
