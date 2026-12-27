import Std.Internal.UV

open Std.Internal.UV Std.Net

/-!
With a single worker (`LEAN_NUM_THREADS=1`), the continuations of the operations that finalization
cancels when `main` returns must still run, also those that start a task and wait for it (#16701),
and the program must end with its exit code.

The child's `main` returns 7 while an `accept` has a `(sync := true)` continuation and a pool
continuation that starts a task and waits for it, and while a 60 s timer's `next` promise has a pool
continuation. Each continuation prints a line; the parent sorts them, since they may run in any
order. The child runs 30 times, since a hang shows up in only some runs; the parent kills a child
that has not exited after 10 s.
-/

def child : IO Unit := do
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let accepted ← server.accept
  discard <| IO.mapTask (sync := true) (t := accepted.result?) fun _ => IO.println "sync continuation ran"
  discard <| IO.mapTask (t := accepted.result?) fun _ => do
    IO.println "continuation ran"
    let t ← IO.asTask (IO.println "nested task ran")
    discard <| IO.wait t
  let fired ← (← Timer.mk 60000 false).next
  discard <| IO.mapTask (t := fired.result?) fun _ => IO.println "timer continuation ran"

def runOnce (self : String) : IO String := do
  let proc ← IO.Process.spawn {
    cmd := self, args := #["child"], env := #[("LEAN_NUM_THREADS", some "1")], stdout := .piped }
  let out ← IO.asTask (prio := .dedicated) proc.stdout.readToEnd
  let start ← IO.monoMsNow
  repeat
    if let some code ← proc.tryWait then
      let lines := (← IO.ofExcept out.get).splitOn "\n" |>.filter (!·.isEmpty) |>.toArray.qsort (· < ·)
      return s!"exit code {code}, {", ".intercalate lines.toList}"
    if (← IO.monoMsNow) - start > 10000 then
      proc.kill
      discard <| proc.wait
      return "no exit within 10 s"
    IO.sleep 10
  unreachable!

def main (args : List String) : IO UInt32 := do
  if args == ["child"] then
    child
    return 7
  let self := (← IO.appPath).toString
  let mut results : Array (String × Nat) := #[]
  for _ in [0:30] do
    let r ← runOnce self
    results := match results.findIdx? (·.1 == r) with
      | some i => results.modify i fun (r, n) => (r, n + 1)
      | none => results.push (r, 1)
  for (r, n) in results do
    IO.println s!"{n} of 30 runs: {r}"
  return 0
