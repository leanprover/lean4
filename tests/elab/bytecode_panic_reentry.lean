/-!
An index out of bounds panics, and the panic message goes to the current `stderr` stream, which can be
interpreted code. Checks that this code does not overwrite the variables of the bytecode function that
panics.
-/

@[noinline] def count (n : Nat) (s : String) : Nat :=
  let a := n % 100 + 1
  let b := a * 3
  let c := b + a
  let d := c * b
  [a, b, c, d, d + c].foldl (· + ·) s.length

def stream (r : IO.Ref Nat) : IO.FS.Stream where
  flush := pure ()
  read _ := pure .empty
  write _ := pure ()
  getLine := pure ""
  putStr s := do r.set (count (← r.get) s)
  isTty := pure false

@[noinline] def getOutOfBounds (xs : Array Nat) (i a b c d : Nat) : Nat :=
  let p := a * 7
  let q := b * 11
  let r := c * 13
  let s := d * 17
  let y := xs[i]!
  p + q + r + s + y + a + b + c + d

@[noinline] def nested (n : Nat) (xs : Array Nat) (i : Nat) : Nat :=
  match n with
  | 0 => let k := xs.size; getOutOfBounds xs i (k - 1) k (k + 1) (k + 2)
  | n + 1 => nested n xs i + 1

/--
info: 166
167
168
-/
#guard_msgs in
#eval show IO Unit from do
  let r ← IO.mkRef 0
  let calls ← IO.mkRef 0
  for _ in *...3 do
    let v ← IO.withStderr (stream r) do
      let c ← calls.get
      return nested (20 + c) #[c, c] (c + 100)
    calls.modify (· + 1)
    IO.println s!"{v}"
