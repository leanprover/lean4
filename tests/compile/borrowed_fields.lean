module

/-!
Check lifetime and exclusivity of borrowed constructor fields. Exercise a callee
that retains its argument beyond the lifetime of the original borrowed parent.
-/

structure Context where
  left : Array Nat
  next : Nat
  right : String
  active : Bool

@[noinline] def keepIf (c : @& Context) (keep : Bool) : Option Context :=
  if keep then some c else none

@[noinline] def visit (c : @& Context) (keep : Bool) : Option Context :=
  keepIf {c with next := c.next + 1} keep

@[noinline] def branch (c : @& Context) (keep : Bool) : Option Context :=
  let next := { c with next := c.next + 2 }
  if keep then keepIf next true else keepIf next false

@[noinline] def delayed (x : Nat) (keep : Bool) : Option Context :=
  let c := { left := #[x, x + 1], next := 2^100 + x, right := toString x, active := true : Context }
  visit c keep

public def main (args : List String) : IO Unit := do
  let x := args.length + 20
  if (delayed x false).isSome then throw <| IO.userError "retained on false"
  let some c := delayed x true | throw <| IO.userError "dropped retained context"
  unless c.left == #[x, x+1] && c.right == toString x && c.next == 2^100 + x + 1 && c.active do
    throw <| IO.userError "corrupt result"
  let some d := branch c true | throw <| IO.userError "lost branch"
  unless d.next == c.next + 2 && d.left.push 2 == #[x, x+1, 2] && c.left == #[x, x+1] do
    throw <| IO.userError "corrupt shared fields"
  if (branch c false).isSome then throw <| IO.userError "unexpected result"
