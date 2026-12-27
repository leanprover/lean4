import Std.Internal.UV

open Std.Internal.UV

/-!
Two pending `Child.exitCode` tasks must agree when a child exits before `main` returns but the
event loop may not have reaped it yet (#16701). Shutdown may cancel both tasks.
`Child.wait` must still return an exit code already observed by the event loop.

The child waits for input until a timer continuation starts keeping the event loop busy.
The parent waits for EOF on the child's output before returning from `main`.
-/

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then return 3
  if args == ["blocked"] then
    discard (← IO.getStdin).getLine
    return 3
  let exited ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  discard exited.wait
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #["blocked"], stdin := .piped, stdout := .piped }
  -- Register both waits before shutdown, even if the worker starts after `main` returns.
  let first ← child.exitCode
  let second ← child.exitCode
  discard <| IO.asTask (prio := .dedicated) do
    let a ← IO.wait first
    let b ← IO.wait second
    match a, b with
    | .ok 3, .ok 3 =>
      if (← child.wait) == 3 then IO.println "exit tasks agree"
      else IO.println "unexpected exit code from Child.wait"
    | .error e, .error e' =>
      if e.isCanceled && e'.isCanceled then IO.println "exit tasks agree"
      else IO.println s!"unexpected errors: {e}, {e'}"
    | _, _ => IO.println s!"unexpected results: {a}, {b}"
    IO.println s!"previously observed exit: {← exited.wait}"
    (← IO.getStdout).flush
  let started ← IO.Promise.new
  let fired ← (← Timer.mk 1 false).next
  discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
    started.resolve ()
    IO.sleep 150
  discard <| IO.wait started.result?
  child.stdin.putStrLn ""
  child.stdin.flush
  discard child.stdout.readToEnd
  return 0
