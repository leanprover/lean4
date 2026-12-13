/-!
`IO.setMaxTaskWorkers` limits the number of threads running tasks. Tasks still all complete, also
with a single worker and when a task waits for other tasks.
-/

def sumTasks (n : Nat) : IO Nat := do
  let tasks := (List.range n).map fun i => Task.spawn fun _ => i + 1
  let outer := Task.spawn fun _ => tasks.foldl (· + ·.get) 0
  return outer.get

/-- info: 5050 -/
#guard_msgs in
#eval show IO Nat from do
  IO.setMaxTaskWorkers 1
  sumTasks 100

/-- info: 5050 -/
#guard_msgs in
#eval show IO Nat from do
  IO.setMaxTaskWorkers 3
  sumTasks 100
