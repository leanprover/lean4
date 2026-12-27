import Std.Async.Basic
import Std.Internal.UV

open Std Async Internal.UV Net

/-!
When `main` returns or `IO.Process.exit` is called with a large send pending,
the receiver should get every byte (#16701). The sender waits for the send to finish before
closing the socket, even if shutdown cancels the child wait.
-/

def size : Nat := 16 * 1024 * 1024

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

def outcome (r : Except IO.Error α) : String :=
  match r with
  | .ok _ => "succeeded"
  | .error e => if e.isCanceled then "canceled" else toString e

def sender (port : UInt16) (exit : Bool) : IO Unit := do
  let client ← TCP.Socket.new
  discard <| AsyncTask.ofPromise (← client.connect (.v4 (.mk (.ofParts 127 0 0 1) port))) |>.block
  -- Without its own stdout, it would keep the parent's read of this process's output from ending.
  let child ← IO.Process.spawn { cmd := "sleep", args := #["5"], stdout := .null }
  let send ← client.send #[ByteArray.mk (Array.replicate size 1)]
  discard <| IO.asTask (prio := .dedicated) do
    unless exit do
      while ← Loop.alive do IO.sleep 1
      IO.println s!"tryWait: {outcome (← child.tryWait.toBaseIO)}"
    let wait ← child.wait.toBaseIO
    let sent ← await send
    client.close
    -- Nothing printed after `IO.Process.exit` is sure to appear: it does not wait for other threads.
    unless exit do
      IO.println s!"wait: {outcome wait}"
      IO.println s!"send: {outcome sent}"
  if exit then
    IO.Process.exit 0

def receive (socket : TCP.Socket) : IO Nat := do
  -- Keep the send pending when shutdown starts, but leave time for it to finish.
  IO.sleep 300
  let mut count := 0
  repeat
    match ← IO.ofExcept (← await (← socket.recv? 65536)) with
    | some bytes => count := count + bytes.size
    | none => break
  return count

def run (how : String) : IO Unit := do
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let .v4 addr ← server.getSockName | throw <| .userError "not IPv4"
  let accepted ← server.accept
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #[how, toString addr.port], stdout := .piped }
  let peer ← IO.ofExcept (← await accepted)
  let count ← receive peer
  let output ← child.stdout.readToEnd
  let code ← child.wait
  IO.println s!"{how}:"
  IO.print output
  IO.println s!"received all {size} bytes: {count == size}, exit code {code}"
  peer.close
  server.close

def main (args : List String) : IO Unit := do
  match args with
  | ["return", port] => sender port.toNat!.toUInt16 false
  | ["exit", port] => sender port.toNat!.toUInt16 true
  | _ =>
    run "return"
    run "exit"
