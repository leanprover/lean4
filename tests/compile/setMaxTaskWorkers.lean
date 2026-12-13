module

/-!
`IO.setMaxTaskWorkers` limits the number of threads running tasks. Tasks still all complete, also
with a single worker and when a task waits for other tasks. Once a task has been spawned, the limit
cannot be changed anymore.
-/

def sumTasks (n : Nat) : IO Nat := do
  let tasks := (List.range n).map fun i => Task.spawn fun _ => i + 1
  let outer := Task.spawn fun _ => tasks.foldl (· + ·.get) 0
  return outer.get

public def main : IO Unit := do
  IO.setMaxTaskWorkers 8
  IO.setMaxTaskWorkers 1
  IO.println (← sumTasks 100)
  try
    IO.setMaxTaskWorkers 8
  catch e =>
    IO.println s!"error: {e}"
  IO.println (← sumTasks 100)
