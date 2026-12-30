module

/-!
Threads that wait for different tasks at the same time. When a task finishes, the runtime only wakes up
the threads that wait for it, and the ones in `IO.waitAny`. A lost wake-up makes this test hang.
-/

def rounds : Nat := 200

/-- Several threads wait for each promise, while many unrelated tasks finish. -/
def manyWaiters : IO Unit := do
  for r in [0:rounds] do
    let ps ← (List.range 8).mapM fun _ => (IO.Promise.new : BaseIO (IO.Promise Nat))
    let waiters ← ps.mapM fun p => (List.range 3).mapM fun _ =>
      IO.asTask (prio := .dedicated) (IO.wait p.result!)
    let noise := (List.range 50).map fun i => Task.spawn fun _ => i + r
    for (p, i) in ps.reverse.zip (List.range 8).reverse do
      p.resolve (i + r)
    for (ws, i) in waiters.zip (List.range 8) do
      for w in ws do
        let v ← IO.ofExcept w.get
        unless v == i + r do
          throw <| IO.userError s!"unexpected value {v}"
    unless (noise.map Task.get).sum == (List.range 50).sum + 50 * r do
      throw <| IO.userError "unexpected sum"

/-- `IO.waitAny` must notice each task, also while other threads wait for one of them. -/
def waitAny : IO Unit := do
  for r in [0:rounds] do
    let p1 ← IO.Promise.new (α := Nat)
    let p2 ← IO.Promise.new (α := Nat)
    let any ← IO.asTask (prio := .dedicated) (IO.waitAny [p1.result!, p2.result!] (by simp))
    let one ← IO.asTask (prio := .dedicated) (IO.wait p1.result!)
    p2.resolve r
    let v ← IO.ofExcept any.get
    unless v == r do
      throw <| IO.userError s!"unexpected value {v}"
    p1.resolve (r + 1)
    let v ← IO.ofExcept one.get
    unless v == r + 1 do
      throw <| IO.userError s!"unexpected value {v}"

/--
A task `t` with two synchronous continuations. The second one needs `h`, whose evaluation is waiting for `t` on
another thread. The runtime must wake up that thread before it runs the continuations.
-/
def syncContinuation : IO Unit := do
  for r in [0:rounds] do
    let p ← IO.Promise.new (α := Nat)
    let t := p.result!
    let h : Thunk Nat := Thunk.mk fun _ => t.get + 1
    let evaluating ← IO.asTask (prio := .dedicated) (do
      let v ← IO.lazyPure fun _ => h.get
      if v == 0 then throw <| IO.userError "unexpected value"
      return v)
    IO.sleep 1
    let c ← IO.mapTask (sync := true) (fun _ => do
      let v ← IO.lazyPure fun _ => h.get
      if v == 0 then throw <| IO.userError "unexpected value"
      return v) t
    let b ← IO.mapTask (sync := true) (fun v => return v) t
    p.resolve r
    unless (← IO.ofExcept (← IO.wait c)) == r + 1 && (← IO.ofExcept (← IO.wait b)) == r &&
        (← IO.ofExcept (← IO.wait evaluating)) == r + 1 do
      throw <| IO.userError "unexpected value"

/-- Continuations that run while the task finishes, and tasks that wait for other tasks. -/
def nested : IO Unit := do
  for r in [0:rounds] do
    let t := Task.spawn fun _ => r
    let s := t.map (sync := true) (· + 1)
    let u := s.bind fun x => Task.spawn fun _ => x + t.get
    unless u.get == 2 * r + 1 do
      throw <| IO.userError "unexpected value"

public def main : IO Unit := do
  manyWaiters
  waitAny
  syncContinuation
  nested
