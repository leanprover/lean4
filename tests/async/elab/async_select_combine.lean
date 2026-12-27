import Std.Async
import Std.Sync.Channel

open Std.Async
open Std (CloseableChannel)

def testLateFire : IO (Option Nat) := do
  let ch ← CloseableChannel.new (α := Nat)
  discard <| IO.asTask (prio := .dedicated) do
    IO.sleep 50
    ch.send 1
  let sel ← Selectable.combine #[.case ch.recvSelector fun n? => return n?]
  Async.block do
    Selectable.one #[.case sel fun n? => return n?]

/-- info: some 1 -/
#guard_msgs in
#eval testLateFire

def testReady : IO (Option Nat) := do
  let ch ← CloseableChannel.new (α := Nat)
  ch.sync.send 1
  let sel ← Selectable.combine #[.case ch.recvSelector fun n? => return n?]
  Async.block do
    Selectable.one #[.case sel fun n? => return n?]

/-- info: some 1 -/
#guard_msgs in
#eval testReady

/--
An error thrown by the `cont` of a nested `combine`, which has consumed its value, propagates even
when another selector is ready. Counts the runs in which the nested value was consumed but no error
was reported, through `Selectable.one` and `Selectable.tryOne`.
-/
def testNestedContError : IO Nat := do
  let mut lost := 0
  for useTryOne in [false, true] do
    for _ in [0:300] do
      let inner ← Std.Channel.new (α := Nat)
      discard <| inner.send 1
      let nested ← Selectable.combine #[.case inner.recvSelector fun (_ : Nat) =>
        (throw (.userError "cont failed") : Async Nat)]
      let sibling ← Std.Channel.new (α := Nat)
      discard <| sibling.send 2
      let selectables := #[.case nested pure, .case sibling.recvSelector pure]
      let r ← if useTryOne then
          (do discard <| Selectable.tryOne selectables : Async Unit).block.toBaseIO
        else
          (do discard <| Selectable.one selectables : Async Unit).block.toBaseIO
      if r matches .ok _ then
        if (← inner.tryRecv).isNone then
          lost := lost + 1
  return lost

/-- info: 0 -/
#guard_msgs in
#eval testNestedContError
