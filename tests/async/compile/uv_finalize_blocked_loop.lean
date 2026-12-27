import Std.Internal.UV
import Std.Sync.Mutex

open Std.Internal.UV Std.Net

/-!
`main` returning must end the program even while a blocked `(sync := true)` continuation keeps the
event loop thread busy (#16701), after a bounded wait for it, as `IO.Process.exit` does. Each case
runs in a child process whose `main` returns 7:

* `loop`: the continuation of a timer blocks the event loop thread on a mutex that is never released.
* `flush`: the flush of `main`'s finalization runs the continuation of a send to the parent, which
  blocks the same way.
* `stdin`: the continuation blocks reading standard input, whose lock `exit()` would wait for. What
  `main` printed must still arrive.

The parent kills a child that has not exited after 10 s.
-/

def size : Nat := 8 * 1024 * 1024

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

def child : List String → IO Unit
  | ["loop"] => do
    let m ← Std.BaseMutex.new
    m.lock
    let started ← IO.Promise.new
    let fired ← (← Timer.mk 10 false).nextResult
    discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
      started.resolve ()
      m.lock
    discard <| IO.wait started.result?
  | ["flush", port] => do
    let m ← Std.BaseMutex.new
    m.lock
    let client ← TCP.Socket.new
    discard <| IO.ofExcept (← await (← client.connect (.v4 (.mk (.ofParts 127 0 0 1) port.toNat!.toUInt16))))
    let send ← client.send #[ByteArray.mk (Array.replicate size 1)]
    -- A send that is already done (Windows accepts a whole write while its send buffer has room) runs
    -- the continuation here, where it must not block `main`.
    let returning ← IO.mkRef false
    discard <| IO.mapTask (sync := true) (fun _ => do if (← returning.get) then m.lock) send.result?
    returning.set true
  | ["stdin"] => do
    let started ← IO.Promise.new
    let fired ← (← Timer.mk 10 false).nextResult
    discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ => do
      started.resolve ()
      discard <| (← IO.getStdin).getLine
    discard <| IO.wait started.result?
    IO.print "printed"
  | args => throw <| .userError s!"unknown arguments {args}"

/-- Reads until the connection ends, slowly at first so that the send is still pending when the child's
`main` returns. -/
partial def receive (socket : TCP.Socket) (count : Nat := 0) : IO Unit := do
  if let .ok (some bytes) ← await (← socket.recv? 65536) then
    if count < size / 2 then IO.sleep 1
    receive socket (count + bytes.size)

def waitBounded (mode : String) (proc : IO.Process.Child cfg) : IO Unit := do
  let start ← IO.monoMsNow
  repeat
    if let some code ← proc.tryWait then
      IO.println s!"{mode}: exit code {code}"
      return
    if (← IO.monoMsNow) - start > 10000 then
      proc.kill
      IO.println s!"{mode}: no exit within 10 s"
      return
    IO.sleep 10

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    child args
    return 7
  let self := (← IO.appPath).toString
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let .v4 addr ← server.getSockName | throw <| .userError "not IPv4"
  let accepted ← server.accept
  let loop ← IO.Process.spawn { cmd := self, args := #["loop"] }
  let flush ← IO.Process.spawn { cmd := self, args := #["flush", toString addr.port] }
  let peer ← IO.ofExcept (← await accepted)
  let reader ← IO.asTask (prio := .dedicated) (receive peer)
  waitBounded "loop" loop
  waitBounded "flush" flush
  -- Keeps standard input open, so that the read never returns.
  let stdin ← IO.Process.spawn { cmd := self, args := #["stdin"], stdin := .piped, stdout := .piped }
  waitBounded "stdin" stdin
  IO.println s!"stdin: output {← stdin.stdout.readToEnd}"
  discard <| IO.wait reader
  peer.close
  server.close
  return 0
