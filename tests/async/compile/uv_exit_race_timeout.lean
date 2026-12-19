import Std.Async
import Std.Sync

open Std Async

/-!
A timeout written with `Async.race`, `ContextAsync.race` or `Selectable.one` over a timer must not
fail while its other side is about to complete, when `main` returns while it runs (#16701). The task
that computes keeps the program running until it is done anyway, so the canceled timer must not win.

Each case runs in a child, whose `main` returns 7 while a task races a 60 s timer against work that
completes 300 ms after `main` returned, on a task that keeps the program running meanwhile. Each race
should return the work's result. The parent sorts the child's lines and kills a child that has not
exited after 10 s.
-/

/-- Completes 300 ms after `main` returned. -/
def work : IO String := do
  while !(← IO.checkCanceled) do
    IO.sleep 1
  IO.sleep 300
  return "work"

def report (name : String) (t : AsyncTask String) : BaseIO Unit :=
  discard <| IO.mapTask (t := t) fun r => do
    IO.println <| match r with
      | .ok v => s!"{name}: {v}"
      | .error e => s!"{name}: error {e}"
    (← IO.getStdout).flush

def child : IO UInt32 := do
  let timeout : Async String := do Async.sleep 60000; return "timeout"
  report "Async.race" (← (Async.race timeout (work : Async String)).asTask)
  report "ContextAsync.race"
    (← (ContextAsync.race (timeout : ContextAsync String) (work : ContextAsync String)).run.asTask)
  let ch ← CloseableChannel.new (α := String)
  discard <| IO.asTask do discard <| ch.send (← work)
  let sleep ← Async.block (Selector.sleep 60000)
  report "Selectable.one" (← (Selectable.one #[
    .case ch.recvSelector (fun v => pure (v.getD "closed")),
    .case sleep (fun _ => pure "timeout")]).asTask)
  -- Long enough for the races to start their timers.
  IO.sleep 100
  return 7

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then
    return ← child
  let proc ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"], stdout := .piped }
  let out ← IO.asTask proc.stdout.readToEnd
  let start ← IO.monoMsNow
  let mut exit := none
  while exit.isNone && (← IO.monoMsNow) - start < 10000 do
    IO.sleep 10
    exit ← proc.tryWait
  let some code := exit
    | proc.kill; discard <| proc.wait; IO.println "no exit within 10 s"; return 0
  let lines := (← IO.ofExcept out.get).splitOn "\n" |>.filter (· ≠ "") |>.toArray.qsort (· < ·)
  for line in lines do
    IO.println line
  IO.println s!"exit code {code}"
  return 0
