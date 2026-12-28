import Std.Internal.UV.Timer

open Std.Internal.UV

/-!
Regression test for #17618: `Runtime.markPersistent` on a timer whose promise another thread replaces
and frees at the same time must not read the freed promise.
-/

def main : IO Unit := do
  let current ← IO.mkRef (none : Option Timer)
  let worker ← IO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      if let some timer ← current.get then
        discard timer.nextResult
        timer.cancel
  for i in [0:2000] do
    let timer ← Timer.mk 60000 false
    current.set timer
    for _ in [0:(i % 64) * 5 + 20] do discard current.get
    discard <| Runtime.markPersistent timer
    current.set none
    timer.stop
  IO.cancel worker
  IO.ofExcept (← IO.wait worker)
  IO.println "done"
