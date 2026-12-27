/-!
Tests the big-endian `ByteArray.ugetUIntWBE`/`usetUIntWBE` accessors and the `Nat`-indexed
`getUIntWE`/`setUIntWE` and `getUIntWE!`/`setUIntWE!` accessors, for both byte orders: values at
unaligned offsets, round trips, updates of shared arrays, which must copy, and out-of-bounds
`!` accesses, which must panic, both for indices that fit into a scalar `Nat` and for indices that
do not.
-/

def bytes : ByteArray :=
  ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc]⟩

/-- `n` bytes `0, 1, 2, …`. Called with a run-time `n`, so that the result is not a shared constant. -/
@[noinline] def iota (n : Nat) : ByteArray := ByteArray.mk ((Array.range n).map (·.toUInt8))

@[noinline] def big (n : Nat) : Nat := 2 ^ (64 + n)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

@[noinline] def uget16 (a : @& ByteArray) (i : Nat) : UInt16 :=
  if h : i.toUSize.toNat + 2 ≤ a.size then a.ugetUInt16BE i.toUSize h else 0
@[noinline] def uget32 (a : @& ByteArray) (i : Nat) : UInt32 :=
  if h : i.toUSize.toNat + 4 ≤ a.size then a.ugetUInt32BE i.toUSize h else 0
@[noinline] def uget64 (a : @& ByteArray) (i : Nat) : UInt64 :=
  if h : i.toUSize.toNat + 8 ≤ a.size then a.ugetUInt64BE i.toUSize h else 0

@[noinline] def uset16 (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray :=
  if h : i.toUSize.toNat + 2 ≤ a.size then a.usetUInt16BE i.toUSize v h else a
@[noinline] def uset32 (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  if h : i.toUSize.toNat + 4 ≤ a.size then a.usetUInt32BE i.toUSize v h else a
@[noinline] def uset64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i.toUSize.toNat + 8 ≤ a.size then a.usetUInt64BE i.toUSize v h else a

@[noinline] def get32LE (a : @& ByteArray) (i : Nat) : UInt32 :=
  if h : i + 4 ≤ a.size then a.getUInt32LE i h else 0
@[noinline] def get32BE (a : @& ByteArray) (i : Nat) : UInt32 :=
  if h : i + 4 ≤ a.size then a.getUInt32BE i h else 0
@[noinline] def set64LE (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.size then a.setUInt64LE i v h else a
@[noinline] def set64BE (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.size then a.setUInt64BE i v h else a

def main (args : List String) : IO Unit := do
  let n := args.length
  IO.eprintln "-- big-endian, USize-indexed loads"
  for i in [0:3] do
    IO.eprintln s!"uget BE {i}: {hex (uget16 bytes i).toNat} {hex (uget32 bytes i).toNat} {hex (uget64 bytes i).toNat}"
  IO.eprintln "-- Nat-indexed loads agree with the USize-indexed ones"
  for i in [0:9] do
    let ok := get32LE bytes i ==
        (if h : i.toUSize.toNat + 4 ≤ bytes.size then bytes.ugetUInt32LE i.toUSize h else 0) &&
      get32BE bytes i == uget32 bytes i &&
      bytes.getUInt16LE! i == (if h : i + 2 ≤ bytes.size then bytes.getUInt16LE i h else 0) &&
      bytes.getUInt16BE! i == uget16 bytes i &&
      bytes.getUInt32LE! i == get32LE bytes i && bytes.getUInt32BE! i == get32BE bytes i
    IO.eprintln s!"get {i}: {hex (get32BE bytes i).toNat} {ok}"
  for i in [0:5] do
    IO.eprintln s!"get64 {i}: {hex (bytes.getUInt64LE! i).toNat} {hex (bytes.getUInt64BE! i).toNat} {bytes.getUInt64BE! i == uget64 bytes i}"
  IO.eprintln "-- big-endian stores lay out the most significant byte first"
  IO.eprintln (uset16 (iota (8 + n)) 1 0xa1b2).data
  IO.eprintln (uset32 (iota (8 + n)) 1 0xa1b2c3d4).data
  IO.eprintln (uset64 (iota (10 + n)) 1 0xa1b2c3d4e5f60718).data
  IO.eprintln ((iota (8 + n)).setUInt32BE! 3 0xa1b2c3d4).data
  IO.eprintln ((iota (8 + n)).setUInt32LE! 3 0xa1b2c3d4).data
  IO.eprintln ((iota (4 + n)).setUInt16LE! 2 0xa1b2 |>.setUInt16BE! 0 0xa1b2).data
  IO.eprintln "-- round trips"
  let mut ok := true
  for i in [0:5] do
    let a := iota (12 + n)
    let v : UInt64 := 0x0123456789abcdef + i.toUInt64
    ok := ok && (set64LE a i v).getUInt64LE! i == v && (set64BE a i v).getUInt64BE! i == v
    ok := ok && uget64 (uset64 a i v) i == v
    ok := ok && (a.setUInt32BE! i v.toUInt32).getUInt32BE! i == v.toUInt32
    ok := ok && (a.setUInt32LE! i v.toUInt32).getUInt32LE! i == v.toUInt32
    ok := ok && (a.setUInt16BE! i v.toUInt16).getUInt16BE! i == v.toUInt16
    ok := ok && (a.setUInt16LE! i v.toUInt16).getUInt16LE! i == v.toUInt16
    -- the same value stored in the other order reads back byte-swapped
    ok := ok && (set64LE a i v).getUInt64BE! i == (0xefcdab8967452301 : UInt64) + (i.toUInt64 <<< 56)
  IO.eprintln s!"round trips: {ok}"
  IO.eprintln "-- updates of shared arrays copy"
  let a := iota (8 + n)
  let b := a.setUInt32BE! 0 0xffffffff
  let c := uset64 a 0 0
  IO.eprintln s!"{a.data} {b.data} {c.data}"
  IO.eprintln "-- out of bounds"
  IO.eprintln "getUInt32LE! small out of bounds"
  IO.eprintln (bytes.getUInt32LE! (n + 9))
  IO.eprintln "getUInt64BE! big out of bounds"
  IO.eprintln (bytes.getUInt64BE! (big n))
  IO.eprintln "getUInt16BE! at the end"
  IO.eprintln (bytes.getUInt16BE! (n + 11))
  IO.eprintln "setUInt32BE! small out of bounds"
  IO.eprintln ((iota (6 + n)).setUInt32BE! (n + 3) 0xffffffff).data
  IO.eprintln "setUInt64LE! big out of bounds"
  IO.eprintln ((iota (6 + n)).setUInt64LE! (big n) 0).data
