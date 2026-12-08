/-!
Tests overlapping `ByteArray` stores of different widths within one function: the inlined C stores
must not be reordered, as compilers may do for stores through different types.
-/

/-- The little-endian bytes of `v` written over `a` at offset `i`, one byte at a time. -/
def setSpec (a : ByteArray) (i : Nat) (width : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut a := a
  for k in [0:width] do
    a := a.set! (i + k) (v >>> (8 * k).toUInt64).toUInt8
  return a

/-- Overlapping stores of all widths, from widest to narrowest and back. -/
@[noinline] def mixed (a : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut a := a
  if h : 16 ≤ a.size then
    a := a.usetUInt64LE 1 v (by simp; omega)
    if h : 16 ≤ a.size then
      a := a.usetUInt32LE 3 (v >>> 8).toUInt32 (by simp; omega)
      if h : 16 ≤ a.size then
        a := a.usetUInt16LE 4 (v >>> 16).toUInt16 (by simp; omega)
        a := a.set! 5 (v >>> 24).toUInt8
        if h : 16 ≤ a.size then
          a := a.usetUInt64LE 2 (v + 1) (by simp; omega)
          if h : 16 ≤ a.size then
            a := a.usetUInt32LE 7 (v >>> 32).toUInt32 (by simp; omega)
  return a

def mixedSpec (a : ByteArray) (v : UInt64) : ByteArray :=
  let a := setSpec a 1 8 v
  let a := setSpec a 3 4 (v >>> 8)
  let a := setSpec a 4 2 (v >>> 16)
  let a := a.set! 5 (v >>> 24).toUInt8
  let a := setSpec a 2 8 (v + 1)
  setSpec a 7 4 (v >>> 32)

/-- `n` zero bytes. Called with a run-time `n`, so that the result is not a shared constant. -/
@[noinline] def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def main (args : List String) : IO Unit := do
  for v in [0x0123456789abcdef, 0xfedcba9876543210, 0x1111222233334444] do
    let a := mixed (zeros (args.length + 16)) v
    IO.println s!"{a.toList} {a.toList == (mixedSpec (zeros 16) v).toList}"
