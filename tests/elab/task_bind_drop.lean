/-!
A `bind` task may lose its last reference while a worker suspends it on the task that its function
returned. That must free the returned task once, neither leaking it nor using it afterwards.
-/

/-- Takes time proportional to `n`. -/
@[noinline] def spin (n : Nat) : BaseIO Unit := do
  for i in [0:n] do
    if i == 1000000000 then IO.sleep 1

/--
Drops a `bind` task about when it suspends, in half of the rounds on a task that is about to finish.
Returns a task that finishes once the inner task is freed.
-/
def round (i : Nat) : IO (Task (Option Unit)) := do
  let go ← IO.Promise.new (α := Unit)
  let pending ← IO.Promise.new (α := Unit)
  let held ← IO.Promise.new (α := Unit)
  -- Drops `held` when it is freed.
  let inner := pending.result?.map fun _ => held
  let t := go.result?.bind fun _ => inner
  go.resolve ()
  if i % 2 == 0 then pending.resolve ()
  spin (i % 400)
  discard <| IO.getTaskState t
  pending.resolve ()
  return held.result?

#eval show IO Unit from do
  let mut freed := #[]
  for i in [0:3000] do
    freed := freed.push (← round i)
  for _ in [0:2000] do
    if ← freed.allM fun t => return (← IO.getTaskState t) == .finished then return
    IO.sleep 10
  let leaked ← freed.filterM fun t => return (← IO.getTaskState t) != .finished
  throw <| IO.userError s!"{leaked.size} of {freed.size} inner tasks were never freed"
