import Std.Sync.Channel

/-!
Regression test for #17619: a `recv` or `send` that is still pending when the last other reference to
its `Std.Channel` goes away never finishes, instead of panicking and producing a value nobody sent.
-/

open Std

def pendingRecv (capacity : Option Nat) (received : IO.Ref (Option Nat)) : IO Unit := do
  let ch ← Channel.new (α := Nat) capacity
  discard <| IO.mapTask (t := ← ch.recv) fun n => received.set (some n)

def pendingSend (sent : IO.Ref Bool) : IO Unit := do
  let ch ← Channel.new (α := Nat) (some 0)
  discard <| IO.mapTask (t := ← ch.send 1) fun _ => sent.set true

#eval show IO Unit from do
  for capacity in [none, some 0, some 1] do
    let received ← IO.mkRef none
    pendingRecv capacity received
    IO.sleep 50
    if let some n ← received.get then
      throw <| .userError s!"capacity {capacity}: received {n}, which nobody sent"
  let sent ← IO.mkRef false
  pendingSend sent
  IO.sleep 50
  if ← sent.get then
    throw <| .userError "a send that nobody received finished"
