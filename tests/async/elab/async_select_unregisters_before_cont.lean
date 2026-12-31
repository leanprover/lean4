import Std.Async

/-!
Regression test for #17605: `Selectable.one` unregisters every selector before it runs the winner's
`cont`, which can therefore use the sources of the selectors that lost.
-/

open Std Async Net

#eval show IO Unit from do
  let trace ← IO.mkRef #[]
  let token ← CancellationToken.new
  let loser : Selector Unit := {
    tryFn := pure none
    registerFn := fun _ => trace.modify (·.push "register")
    unregisterFn := trace.modify (·.push "unregister")
  }
  let selected ← (Selectable.one #[
    .case loser pure,
    .case token.selector fun _ => trace.modify (·.push "cont")]).toIO
  IO.sleep 50
  token.cancel
  selected.block
  -- The loser is not registered at all if the winner is found first.
  let events := (← trace.get).filter (· != "register")
  unless events == #["unregister", "cont"] do
    throw <| .userError s!"unexpected order: {events}"

#eval show IO Unit from do
  let server ← TCP.Socket.Server.mk
  server.bind <| SocketAddressV4.mk (.ofParts 127 0 0 1) 0
  server.listen 1
  let token ← CancellationToken.new
  let selected ← (Selectable.one #[
    .case server.acceptSelector fun _ => throw <| .userError "nobody had connected yet",
    .case token.selector fun _ => do discard <| server.accept]).toIO
  IO.sleep 50
  token.cancel
  let client ← TCP.Socket.Client.mk
  (client.connect (← server.getSockName)).block
  selected.block
