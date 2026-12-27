import Std.Internal.UV

open Std.Internal.UV Std.Net

/-!
`IO.Process.exit` must exit with its code even when a write that completes during its grace period
has a `(sync := true)` continuation that blocks (#16701). The continuation must not run on the exiting
thread, where it would block the exit itself, but on the event loop's, whose lock the exit waits for
with a bound.

A child `lean` process exits with code 6 while a send to this process is pending, whose continuation
takes a mutex that another thread holds. This process reads only once the child is exiting, so that
the send completes during the grace period. A child that has not exited after 10 s is killed.
-/

def childSource : String := r#"
import Std.Internal.UV
import Std.Sync.Mutex

open Std.Internal.UV Std.Net

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

/-- Whether `p` is still pending after `ms`. -/
def pendingAfter (p : IO.Promise α) (ms : Nat) : IO Bool := do
  let start ← IO.monoMsNow
  while !(← IO.hasFinished p.result?) && (← IO.monoMsNow) - start < ms do
    IO.sleep 10
  return !(← IO.hasFinished p.result?)

/-- Windows accepts a whole write, however large, while its send buffer has room, so pieces are
written until one stays pending. A continuation added to a finished write would block `main`
instead. -/
def sendUntilPending (socket : TCP.Socket) : IO (IO.Promise (Except IO.Error Unit)) := do
  let piece := ByteArray.mk (Array.replicate (1024 * 1024) 1)
  for _ in [0:256] do
    let send ← socket.send #[piece]
    if ← pendingAfter send 300 then
      return send
  throw <| .userError "a peer that does not read took 256 MiB; no write stayed pending"

def main (args : List String) : IO Unit := do
  let [port] := args | throw <| .userError s!"unknown arguments {args}"
  let client ← TCP.Socket.new
  let addr := SocketAddress.v4 (.mk (.ofParts 127 0 0 1) port.toNat!.toUInt16)
  discard <| IO.ofExcept (← await (← client.connect addr))
  let send ← sendUntilPending client
  -- Held by another thread, since locking a mutex twice on one thread is undefined behavior. It is
  -- released only long after the parent has given up, so that a blocked child does not stay around.
  let m ← Std.BaseMutex.new
  let locked ← IO.Promise.new
  discard <| IO.asTask (prio := .dedicated) do
    m.lock
    locked.resolve ()
    IO.sleep 30000
    m.unlock
  discard <| IO.wait locked.result?
  discard <| IO.mapTask (sync := true) (fun _ => m.lock) send.result?
  IO.println "exiting"
  (← IO.getStdout).flush
  IO.Process.exit 6
"#

def await (p : IO.Promise (Except IO.Error α)) : IO (Except IO.Error α) := do
  return (← IO.wait p.result?).getD (.error (.userError "dropped"))

/-- Reads until the connection ends. -/
partial def drain (socket : TCP.Socket) : IO Unit := do
  if let .ok (some _) ← await (← socket.recv? 65536) then
    drain socket

/-- Runs the child and returns how it ended. -/
def run (file : System.FilePath) : IO String := do
  let server ← TCP.Socket.new
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let .v4 addr ← server.getSockName | throw <| .userError "not IPv4"
  let accepted ← server.accept
  let proc ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #["--run", file.toString, toString addr.port],
    stdout := .piped }
  -- The child prints this line right before it exits. Anything else is an error message.
  let line ← proc.stdout.getLine
  unless line.startsWith "exiting" do
    let output := line ++ (← proc.stdout.readToEnd)
    return s!"exit code {← proc.wait} before `IO.Process.exit`: {output}"
  let peer ← IO.ofExcept (← await accepted)
  -- Long enough for the child to reach the flush, which then lasts for 2 s.
  IO.sleep 300
  let reader ← IO.asTask (prio := .dedicated) (drain peer)
  let start ← IO.monoMsNow
  let mut code := none
  while code.isNone && (← IO.monoMsNow) - start < 10000 do
    IO.sleep 10
    code ← proc.tryWait
  if code.isNone then
    proc.kill
    discard <| proc.wait
  discard <| IO.wait reader
  peer.close
  server.close
  return match code with
    | some code => s!"exit code {code}"
    | none => "no exit within 10 s"

#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "child.lean"
    IO.FS.writeFile file childSource
    let result ← run file
    unless result == "exit code 6" do
      throw <| IO.userError result
