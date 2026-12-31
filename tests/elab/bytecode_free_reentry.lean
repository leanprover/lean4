/-!
The release of an object can run interpreted code: the last reference to a promise runs its
`sync := true` continuations. Checks that such a continuation does not overwrite the variables of the
bytecode function that releases the object.
-/

@[noinline] def fill (n : Nat) (a b c d e f g h : Nat) : Nat :=
  if n = 0 then a + b + c + d + e + f + g + h
  else fill (n - 1) (b + 1) (c + 1) (d + 1) (e + 1) (f + 1) (g + 1) (h + 1) (a + 1)

@[noinline] def cont (r : IO.Ref Nat) (x : Option Nat) : BaseIO Unit :=
  r.set (fill 100 (x.getD 7) 2 3 4 5 6 7 8)

/-- a promise whose release calls `cont r none` -/
@[noinline] def mkPromise (r : IO.Ref Nat) : IO (IO.Promise Nat) := do
  let p ← IO.Promise.new
  discard <| BaseIO.mapTask (sync := true) (cont r) p.result?
  return p

@[noinline] def byDec (p : IO.Promise Nat) (a b : Nat) : Nat × Option (IO.Promise Nat) :=
  if a > 100 then (b, some p) else (a * 1000 + b, none)

/-- `byDec` in the frame of a call from bytecode -/
@[noinline] def byCall (p : IO.Promise Nat) (a b : Nat) : Nat :=
  let c := a + b
  (byDec p a b).1 + c

@[noinline] def byField (xs : IO.Promise Nat × Nat) (a b : Nat) : Nat × Nat :=
  let (_, n) := xs
  (a * 1000 + b, n)

@[noinline] def bySet (xs : Array (Option (IO.Promise Nat))) (i : Nat) (a b : Nat) :
    Array (Option (IO.Promise Nat)) × Nat :=
  (xs.set! i none, a * 1000 + b)

@[noinline] def byUSet (xs : Array (Option (IO.Promise Nat))) (i : USize) (h : i.toNat < xs.size)
    (a b : Nat) : Array (Option (IO.Promise Nat)) × Nat :=
  (xs.uset i none h, a * 1000 + b)

def test (f : IO.Promise Nat → Nat) : IO Unit := do
  let r ← IO.mkRef 0
  let n := f (← mkPromise r)
  IO.println s!"{n} {← r.get}"

/--
info: 5006 842
5017 842
5006 842
5006 842
5006 842
-/
#guard_msgs in
#eval do
  test fun p => (byDec p 5 6).1
  test fun p => byCall p 5 6
  test fun p => (byField (p, 1) 5 6).1
  test fun p => (bySet #[some p] 0 5 6).2
  test fun p => (byUSet #[some p] 0 (by simp) 5 6).2
