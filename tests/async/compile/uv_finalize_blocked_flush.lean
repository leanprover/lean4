import Std.Internal.UV

open Std.Internal.UV Std.Net

/-!
`main` returning must not hang when a `(sync := true)` continuation blocks the event loop thread
during the flush of pending writes (#16701): a task that waits on a timer must still finish, as the
finalization stopped that timer before the flush.

The child's `main` returns while a task waits on a timer and a send to a peer that never reads is
pending. During the flush the peer is closed, which fails the send, and the send's continuation
blocks the loop thread for 6 s: longer than the finalization waits for that thread (the 2 s flush
plus 1 s), and longer than the process then takes to end. The parent kills a child that has not
exited after 15 s.
-/

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

def child : IO Unit := do
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let accepted ← server.accept
  let client ← TCP.Socket.new
  discard <| IO.ofExcept (← await (← client.connect (← server.getSockName)))
  let peer ← IO.ofExcept (← await accepted)
  -- Stays pending, since the peer never reads. Built from one piece: a 64 MiB array takes the thread
  -- sanitizer most of the 15 s.
  let piece := ByteArray.mk (Array.replicate (1024 * 1024) 1)
  let send ← client.send (Array.replicate 64 piece)
  discard <| IO.mapTask (sync := true) (t := send.result?) fun _ => IO.sleep 6000
  let timer ← (← Timer.mk 200 false).nextResult
  discard <| IO.asTask (prio := .dedicated) do
    -- `main` has returned by now, so this fails the send during the flush.
    IO.sleep 500
    peer.close
    discard <| await timer

def main (args : List String) : IO Unit := do
  unless args.isEmpty do
    child
    return
  let proc ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child"] }
  let start ← IO.monoMsNow
  repeat
    if let some code ← proc.tryWait then
      IO.println s!"exit code {code}"
      return
    if (← IO.monoMsNow) - start > 15000 then
      proc.kill
      IO.println "no exit within 15 s"
      return
    IO.sleep 10
