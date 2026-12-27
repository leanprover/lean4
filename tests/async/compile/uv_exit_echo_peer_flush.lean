import Std.Internal.UV

open Std.Internal.UV Std.Net

/-!
When `main` returns, a send to a peer that echoes what it reads must still be flushed within the
grace period (#16701). Finalization stops reading the socket, so the echoes would fill its receive
buffer, the peer would block on its own send and stop reading, and the flush would stall.

A child connects, starts a reader thread, sends 64 MiB, shuts down its side and returns from `main`.
The parent echoes everything back. The child must end well before the 2 s grace period does, and the
parent must get most of the data: the end of it may be lost, since the child's socket is closed with
echoes it has not read, which resets the connection. The parent kills a child that has not exited
after 10 s.

The data goes in 1 MiB pieces: Windows accepts a whole write, however large, while its send buffer has
room, so one large write would complete before `main` returns and leave nothing to flush.
-/

def pieces : Nat := 64

def size : Nat := pieces * 1024 * 1024

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

def addr (port : UInt16) : SocketAddress := .v4 (.mk (.ofParts 127 0 0 1) port)

partial def readAll (s : TCP.Socket) : IO Unit := do
  if let .ok (some _) ← await (← s.recv? 65536) then readAll s

def child (port : UInt16) : IO Unit := do
  let s ← TCP.Socket.new
  discard <| IO.ofExcept (← await (← s.connect (addr port)))
  discard <| IO.asTask (prio := .dedicated) (readAll s)
  let piece := ByteArray.mk (Array.replicate (1024 * 1024) 5)
  for _ in [0:pieces] do
    discard <| s.send #[piece]
  discard <| s.shutdown

/-- Echoes until the end of the stream or an error, and returns how many bytes it got. -/
partial def echo (s : TCP.Socket) (got : Nat := 0) : IO Nat := do
  match ← await (← s.recv? 65536) with
  | .ok (some b) =>
    match ← await (← s.send #[b]) with
    | .ok _ => echo s (got + b.size)
    | .error _ => return got + b.size
  | _ => return got

def main (args : List String) : IO Unit := do
  if let ["child", port] := args then
    return ← child port.toNat!.toUInt16
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 8
  let .v4 a ← server.getSockName | throw <| .userError "not an IPv4 address"
  let start ← IO.monoMsNow
  let proc ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child", toString a.port] }
  let peer ← IO.ofExcept (← await (← server.accept))
  let waiter ← IO.asTask (prio := .dedicated) do
    let code ← proc.wait
    return (code, (← IO.monoMsNow) - start)
  discard <| IO.asTask (prio := .dedicated) do
    let mut waited := 0
    while waited < 10000 && !(← IO.hasFinished waiter) do
      IO.sleep 10
      waited := waited + 10
    unless (← IO.hasFinished waiter) do proc.kill
  let got ← echo peer
  let (code, exitedAt) ← IO.ofExcept (← IO.wait waiter)
  IO.println s!"peer got most of the {size} bytes: {decide (2 * got ≥ size)}"
  IO.println s!"child exited with {code} before the grace period ended: {decide (exitedAt < 1500)}"
  peer.close
  server.close
