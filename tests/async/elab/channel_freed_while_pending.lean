import Std.Sync.Channel

/-!
A pending `recv` or `send` must not keep its `Std.CloseableChannel` alive. Otherwise the channel and
the task form a reference cycle, which leaks both and leaves the task pending forever. If the last
other reference to the channel goes away, `recv` resolves to `none` and `send` to an error.
-/

open Std

def waitFor (what : String) (task : Task α) : IO α := do
  for _ in [0:500] do
    if ← IO.hasFinished task then
      return task.get
    IO.sleep 10
  throw <| .userError s!"{what}: still pending, so the channel leaked"

def pendingRecv (capacity : Option Nat) : BaseIO (Task (Option Nat)) := do
  let ch ← CloseableChannel.new capacity
  ch.recv

/-- Also returns a task that finishes once the values in the buffer of the channel are freed. -/
def pendingSend (capacity : Nat) :
    BaseIO (Task (Except CloseableChannel.Error Unit) × Task (Option Unit)) := do
  let ch ← CloseableChannel.new (α := IO.Promise Unit) (some capacity)
  let value ← IO.Promise.new
  for _ in [0:capacity] do
    discard <| ch.send value
  return (← ch.send value, value.result?)

#eval show IO Unit from do
  for capacity in [none, some 0, some 1, some 2] do
    if let some n ← waitFor s!"recv {capacity}" (← pendingRecv capacity) then
      throw <| .userError s!"recv {capacity}: received {n}, which nobody sent"
  for capacity in [0, 1, 2] do
    let (sent, freed) ← pendingSend capacity
    if let .ok () ← waitFor s!"send {capacity}" sent then
      throw <| .userError s!"send {capacity}: succeeded although nobody received the value"
    discard <| waitFor s!"values {capacity}" freed
