import Std.Async
import Std.Sync

open Std Async

/-!
A task that computes until `ContextAsync.isCancelled` holds must stop as soon as the program starts
finishing (#16701). Its context is cancelled only once a timer that the end of the program cancels
has failed, as `Std.Http.Server` does, and that failure waits for computing tasks.

The child's `main` returns while one task waits for a 60 s timer and then cancels the context, and
another spins until its context is cancelled. The parent checks that the child ends well before the
2 s grace period does, and kills a child that has not exited after 10 s.
-/

def child : IO UInt32 := do
  let ctx ← CancellationContext.new
  discard <| (do
      try Async.sleep 60000 catch _ => pure ()
      ctx.cancel .shutdown : Async Unit).asTask
  let started ← IO.Promise.new
  let spin : ContextAsync Unit := do
    started.resolve ()
    while !(← ContextAsync.isCancelled) do
      pure ()
  discard <| (spin.runIn ctx).asTask
  discard <| IO.wait started.result?
  -- Long enough for the timer to start.
  IO.sleep 100
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then
    return ← child
  let start ← IO.monoMsNow
  let proc ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  let mut exit := none
  while exit.isNone && (← IO.monoMsNow) - start < 10000 do
    IO.sleep 10
    exit ← proc.tryWait
  let some code := exit
    | proc.kill; discard <| proc.wait; IO.println "no exit within 10 s"; return 0
  IO.println s!"exit code {code}, within 1.5 s: {decide ((← IO.monoMsNow) - start < 1500)}"
  return 0
