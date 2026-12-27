/-!
A compiled program can spawn and poll a child before the task manager starts, then request its
exit task and wait for it in `main`.
-/

open IO.Process

initialize running : IO.Ref (Option (Child { stdin := .piped })) ← IO.mkRef none

initialize
  let child ← spawn { cmd := "sh", args := #["-c", "read line; exit 6"], stdin := .piped }
  if (← child.tryWait).isSome then
    throw <| IO.userError "the blocked child exited during initialization"
  running.set (some child)

def main : IO Unit := do
  let some child ← running.get | throw <| IO.userError "no child"
  let exitCode ← child.exitCode
  IO.println s!"running: {← child.tryWait}, finished: {← IO.hasFinished exitCode}"
  child.stdin.putStrLn ""
  child.stdin.flush
  IO.println s!"exited: {← child.wait}, {← IO.ofExcept (← IO.wait exitCode)}, {← child.tryWait}"
