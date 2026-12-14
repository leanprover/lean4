import Std.Internal.UV

/-!
Tests that `IO.Process.output` fails on the event loop thread rather than blocking it forever, since
it waits for the child that it spawns and a child's exit is only detected on that thread.
-/

open IO.Process

/--
Runs `act` on the event loop thread, as a synchronous continuation of a timer. Fails if `act` blocks
that thread.
-/
def onLoopThread (act : IO α) : IO (Except IO.Error α) := do
  let caller ← IO.getTID
  for _ in [0:100] do
    let timer ← Std.Internal.UV.Timer.mk 10 false
    let task ← IO.mapTask (sync := true) (t := (← timer.next).result!) fun _ => do
      -- The continuation runs on the calling thread instead if the timer has already fired.
      if (← IO.getTID) == caller then return none
      return some (← act.toBaseIO)
    for _ in [0:1000] do
      if ← IO.hasFinished task then break
      IO.sleep 10
    unless ← IO.hasFinished task do
      throw <| IO.userError "the event loop thread is blocked"
    if let some result ← IO.ofExcept task.get then
      return result
  throw <| IO.userError "the timer always fired before its continuation was added"

-- `output` waits for the child that it spawns.
#eval show IO Unit from do
  match ← onLoopThread (output { cmd := "sh", args := #["-c", "exit 0"] }) with
  | .ok out => throw <| IO.userError s!"`output` returned {out.exitCode}"
  | .error _ => pure ()
