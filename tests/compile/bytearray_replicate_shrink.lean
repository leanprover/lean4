/-!
Tests `ByteArray.replicate` and `ByteArray.shrink`: an unshared array is shrunk in place, a shared
one is copied.
-/

@[noinline] def shrink (a : ByteArray) (n : Nat) : ByteArray := a.shrink n

/-- The bytes `1, ..., n`. Called with a run-time `n`, so that the result is not a shared constant. -/
@[noinline] def mk (n : Nat) : ByteArray := ByteArray.mk ((Array.range n).map (·.toUInt8 + 1))

@[noinline] unsafe def addr (a : @& ByteArray) : USize := ptrAddrUnsafe a

unsafe def main (args : List String) : IO Unit := do
  let n := args.length + 5
  IO.println (ByteArray.replicate n 7)
  IO.println (ByteArray.replicate (n - 5) 7)
  -- the last size is not a scalar
  for k in [2, 9, 5, 0, 2 ^ 64 + n] do
    let a := mk n
    let p := addr a
    let b := shrink a k
    IO.println s!"shrink {k}: {b}, in place: {addr b == p}"
  let a := mk n
  let b := shrink a 3
  IO.println s!"shrink shared: {b} {a}, copied: {addr b != addr a}"
