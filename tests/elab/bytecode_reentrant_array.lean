/-!
An array operation can run bytecode. In `upd`, `Array.set!` drops the last reference to a promise.
This runs the synchronous continuation `cont` on the value stack of the caller, and its frames must
not overlap the variables of `upd`.
-/

@[noinline] def fill (n : Nat) (a b c d e f g h : Nat) : Nat :=
  if n = 0 then a + b + c + d + e + f + g + h else fill (n - 1) (b+1) (c+1) (d+1) (e+1) (f+1) (g+1) (h+1) (a+1)
@[noinline] def cont (r : IO.Ref Nat) : Option Unit → BaseIO Unit := fun _ => r.set (fill 100 1 2 3 4 5 6 7 8)
@[noinline] def mk (r : IO.Ref Nat) : BaseIO (Array (Option (IO.Promise Unit))) := do
  let p ← IO.Promise.new
  discard <| BaseIO.mapTask (sync := true) (cont r) p.result?
  return #[some p]
@[noinline] def upd (ps : Array (Option (IO.Promise Unit))) (a b c : Nat) : Array Nat :=
  let x := a + 1; let y := b + x; let z := c + y
  let ps := ps.set! 0 none
  #[a, b, c, x, y, z, ps.size]
@[noinline] def test (r : IO.Ref Nat) (a b c : Nat) : BaseIO (Array Nat) := do
  let ps ← mk r
  let n ← r.get
  return upd ps (a + n) b c

/-- info: #[10, 20, 30, 11, 31, 61, 1] 836 -/
#guard_msgs in
#eval show IO Unit from do let r ← IO.mkRef 0; let v ← test r 10 20 30; IO.println s!"{v} {← r.get}"
