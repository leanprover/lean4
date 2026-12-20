/-!
With one worker, `Child.wait` must let the pool start another worker to run the task that
unblocks the child. `process_wait_pool.lean.init.sh` sets the pool size.
-/

open IO.Process

def main : IO Unit := do
  let child ← spawn { cmd := "sh", args := #["-c", "read line"], stdin := .piped }
  let waiter ← IO.asTask do
    let writer ← IO.asTask do
      child.stdin.putStrLn "done"
      child.stdin.flush
    let code ← child.wait
    IO.ofExcept writer.get
    return code
  for _ in [:500] do
    if ← IO.hasFinished waiter then
      let code ← IO.ofExcept waiter.get
      unless code == 0 do throw <| IO.userError s!"child exited with {code}"
      return
    IO.sleep 10
  child.kill
  throw <| IO.userError "the writer could not run while the worker waited for the child"
