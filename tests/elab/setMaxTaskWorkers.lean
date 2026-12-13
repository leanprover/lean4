/-!
`IO.setMaxTaskWorkers` limits the number of threads running tasks. Tasks still all complete, also
with a single worker, when a task waits for other tasks, and when the limit is changed while tasks
are queued or blocked.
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

/-- info: 5050 -/
#guard_msgs in
#eval show IO Nat from do
  let p : IO.Promise Nat ← IO.Promise.new
  let started ← (List.range 2).mapM fun _ => IO.Promise.new (α := Unit)
  let blocked ← started.mapM fun s => IO.asTask do
    s.resolve ()
    return p.result!.get
  for s in started do
    discard <| IO.wait s.result!
  -- Makes it likely that both tasks are blocked on `p` when the limit changes; the test passes
  -- either way.
  IO.sleep 100
  IO.setMaxTaskWorkers 2
  p.resolve 1
  for t in blocked do
    discard <| IO.wait t
  sumTasks 100

/-- info: 5050 -/
#guard_msgs in
#eval show IO Nat from do
  IO.setMaxTaskWorkers 1
  let tasks := (List.range 100).map fun i => Task.spawn fun _ => i + 1
  IO.setMaxTaskWorkers 8
  return tasks.foldl (· + ·.get) 0
