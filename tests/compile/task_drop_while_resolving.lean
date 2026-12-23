/-!
Regression test for dropping tasks via a deletion cascade while their worker threads resolve them.
Previously, `task_manager::resolve_core` read `t->m_rc` via `lean_is_never_freed`, racing with
`set_next(t, todo)` overwriting the object header before `deactivate_task` acquired the task
manager mutex.
-/

private def spin (n : Nat) : Array Nat :=
  Id.run do
    let mut acc := 0
    for i in [:n] do
      acc := acc + i
    return #[acc, acc + 1]

def main : IO Unit := do
  for iter in [:200] do
    let mut arr : Array (Task (Array Nat)) := Array.mkEmpty 520
    -- Index 0 ensures `todo` is non-null when the spawned tasks are pushed onto the worklist.
    arr := arr.push (Task.pure #[iter, iter + 1, iter + 2])
    for j in [:16] do
      let work := (iter % 8) * 200 + j * 100
      arr := arr.push (Task.spawn fun _ => spin work)
    -- Bury the spawned tasks deep on the LIFO deletion worklist so `set_next` clobbers their
    -- headers well before `deactivate_task` pops them.
    for j in [:500] do
      arr := arr.push (Task.pure #[j, j + 1, j + 2, j + 3])
    if arr.size == 0 then
      IO.println "unreachable"
