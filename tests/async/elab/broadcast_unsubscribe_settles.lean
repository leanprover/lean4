import Std.Sync.Broadcast
import Std.Async

/-!
Regression test for #17602: `Broadcast.Receiver.unsubscribe` settles what depends on the receiver. The
last one to go releases every blocked `send`, a pending `recv` or selector of the receiver yields
`none`, and so does a selector created afterwards. Other receivers keep waiting.
-/

open Std Async

/-- The result of `t`, or an error if it does not finish. -/
def finish (what : String) (t : Task α) : IO α := do
  for _ in [0:500] do
    if ← IO.hasFinished t then return t.get
    IO.sleep 10
  throw <| .userError s!"{what} did not finish"

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| .userError msg

def select (r : Broadcast.Receiver Nat) : IO (AsyncTask (Option Nat)) :=
  (Selectable.one #[.case r.recvSelector pure]).toIO

#eval show IO Unit from do
  let ch ← Broadcast.new (α := Nat) 1
  let r ← ch.subscribe
  discard <| IO.ofExcept (← finish "first send" (← ch.send 1))
  let blocked ← (List.range 3).mapM fun i => ch.send i
  r.unsubscribe
  for t in blocked do
    check ((← IO.ofExcept (← finish "blocked send" t)) == 0) "a send reached a receiver that left"

#eval show IO Unit from do
  let ch ← Broadcast.new (α := Nat) 2
  let leaving ← ch.subscribe
  let staying ← ch.subscribe
  let recv ← leaving.recv
  let selected ← select leaving
  let other ← staying.recv
  -- Until the selector has registered.
  IO.sleep 50
  leaving.unsubscribe
  check (← finish "pending recv" recv).isNone "the pending recv yielded a message"
  check (← IO.ofExcept (← finish "pending selector" selected)).isNone
    "the pending selector yielded a message"
  check (← IO.ofExcept (← finish "later selector" (← select leaving))).isNone
    "the selector of an unsubscribed receiver yielded a message"
  check (!(← IO.hasFinished other)) "unsubscribing one receiver settled the recv of another"
  discard <| ch.send 42
  check ((← finish "recv of the other receiver" other) == some 42) "the other receiver lost a message"
