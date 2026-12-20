import Std.Async
import Std.Sync
import Std.Internal.UV

open Std Async

/-!
Once `main` has returned, a select over a selector that is ready and a timer or signal selector must
still return the ready one, although the timer and signal selectors' `tryFn` throws the canceled
error then (#16701). `Selectable.tryOne` returns `some` if any selector is ready, and
`Selectable.one` returns at once when one is.

Each case runs in a child: `main` fills a channel with 100 values, closes it, creates a `Sleep` of one
minute (or a `Signal.Waiter` for `SIGINT`) and returns 7, while a task drains the channel with a
select over the channel and that selector, once the program is finishing. The task should get all
100 values. The parent kills a child that has not exited after 10 s.
-/

/-- Waits until `main` has returned and the event loop refuses new operations. -/
def waitFinishing : IO Unit := do
  while !(← IO.checkCanceled) do
    IO.sleep 1
  let start ← IO.monoMsNow
  while (← IO.monoMsNow) - start < 1000 do
    match ← (Internal.UV.Timer.mk 1000 false).toBaseIO with
    | .ok timer => timer.stop; IO.sleep 1
    | .error _ => return

def values := 100

def drain (ch : CloseableChannel Nat) (other : Selector Unit) (poll : Bool) : Async Nat := do
  waitFinishing
  let mut got := 0
  repeat
    let r ← if poll then
        Selectable.tryOne #[.case ch.recvSelector pure, .case other fun _ => pure none]
      else
        some <$> Selectable.one #[.case ch.recvSelector pure, .case other fun _ => pure none]
    match r with
    | some (some _) => got := got + 1
    | _ => break
  return got

def child (which : String) (poll : Bool) : IO UInt32 := do
  let ch ← CloseableChannel.new (α := Nat)
  for i in [0:values] do
    discard <| ch.send i
  discard <| ch.close.toBaseIO
  let other ← if which == "sleep" then
      (·.selector) <$> Async.block (Sleep.mk 60000)
    else
      (·.selector) <$> Signal.Waiter.mk .sigint false
  let task ← (drain ch other poll).asTask
  discard <| IO.mapTask (t := task) fun r => do
    IO.println <| match r with
      | .ok got => s!"got {got} of {values}"
      | .error e => s!"error {e}"
    (← IO.getStdout).flush
  return 7

def runChild (args : Array String) : IO String := do
  let proc ← IO.Process.spawn { cmd := (← IO.appPath).toString, args, stdout := .piped }
  let out ← IO.asTask proc.stdout.readToEnd
  let start ← IO.monoMsNow
  let mut exit := none
  while exit.isNone && (← IO.monoMsNow) - start < 10000 do
    IO.sleep 10
    exit ← proc.tryWait
  let some code := exit | proc.kill; discard <| proc.wait; return "no exit within 10 s"
  let out ← IO.ofExcept out.get
  return s!"{out.trimAscii}, exit code {code}"

def main (args : List String) : IO UInt32 := do
  match args with
  | [which, mode] => child which (mode == "tryOne")
  | _ =>
    for which in ["sleep", "signal"] do
      for mode in ["one", "tryOne"] do
        IO.println s!"{which} {mode}: {← runChild #[which, mode]}"
    return 0
