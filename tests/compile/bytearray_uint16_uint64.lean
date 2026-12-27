/-!
Tests `ByteArray.ugetUInt16LE`, `ByteArray.usetUInt16LE`, `ByteArray.ugetUInt64LE` and
`ByteArray.usetUInt64LE`: unaligned offsets, updates of shared arrays, which must copy, and updates
of unshared arrays, which must happen in place.
-/

def bytes : ByteArray :=
  ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc]⟩

def getSpec16 (a : ByteArray) (i : Nat) : UInt16 :=
  (a.get! i).toUInt16 ||| (a.get! (i+1)).toUInt16 <<< 8

def getSpec64 (a : ByteArray) (i : Nat) : UInt64 :=
  (a.get! i).toUInt64 ||| (a.get! (i+1)).toUInt64 <<< 8 |||
  (a.get! (i+2)).toUInt64 <<< 16 ||| (a.get! (i+3)).toUInt64 <<< 24 |||
  (a.get! (i+4)).toUInt64 <<< 32 ||| (a.get! (i+5)).toUInt64 <<< 40 |||
  (a.get! (i+6)).toUInt64 <<< 48 ||| (a.get! (i+7)).toUInt64 <<< 56

@[noinline] def get16 (a : @& ByteArray) (i : Nat) : UInt16 :=
  if h : i.toUSize.toNat + 2 ≤ a.size then a.ugetUInt16LE i.toUSize h else 0

@[noinline] def set16 (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray :=
  if h : i.toUSize.toNat + 2 ≤ a.size then a.usetUInt16LE i.toUSize v h else a

@[noinline] def get64 (a : @& ByteArray) (i : Nat) : UInt64 :=
  if h : i.toUSize.toNat + 8 ≤ a.size then a.ugetUInt64LE i.toUSize h else 0

@[noinline] def set64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i.toUSize.toNat + 8 ≤ a.size then a.usetUInt64LE i.toUSize v h else a

/-- Writes `v + k` at byte offset `off + 2 * k` for `k < n`. -/
@[noinline] def fill16 (a : ByteArray) (off n : Nat) (v : UInt16) : ByteArray := Id.run do
  let mut a := a
  for k in [0:n] do
    let i := off + 2 * k
    if h : i.toUSize.toNat + 2 ≤ a.size then
      a := a.usetUInt16LE i.toUSize (v + k.toUInt16) h
  return a

/-- Writes `v + k` at byte offset `off + 8 * k` for `k < n`. -/
@[noinline] def fill64 (a : ByteArray) (off n : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut a := a
  for k in [0:n] do
    let i := off + 8 * k
    if h : i.toUSize.toNat + 8 ≤ a.size then
      a := a.usetUInt64LE i.toUSize (v + k.toUInt64) h
  return a

/-- `n` zero bytes. Called with a run-time `n`, so that the result is not a shared constant. -/
@[noinline] def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

@[noinline] unsafe def addr (a : @& ByteArray) : USize := ptrAddrUnsafe a

def hex (v : Nat) : String := String.ofList (Nat.toDigits 16 v)

unsafe def main (args : List String) : IO Unit := do
  let n := args.length + 19
  for i in [0:5] do
    IO.println s!"get16 {i}: {hex (get16 bytes i).toNat} {get16 bytes i == getSpec16 bytes i}"
  for i in [0:5] do
    IO.println s!"get64 {i}: {hex (get64 bytes i).toNat} {get64 bytes i == getSpec64 bytes i}"
  -- `bytes` is shared, so these must copy
  let b := set16 bytes 1 0xaabb
  IO.println s!"set16: {b} {bytes}"
  let b := set64 bytes 3 0x0102030405060708
  IO.println s!"set64: {b} {bytes}"
  -- shared on entry: the first update copies, the remaining ones update the copy in place
  let z := zeros n
  let f := fill16 z 1 4 0x0102
  IO.println s!"fill16 shared: {f} {z}, copied: {addr f != addr z}"
  IO.println s!"read back: {(List.range 4).all fun k => getSpec16 f (1 + 2 * k) == 0x0102 + k.toUInt16}"
  let f := fill64 z 1 2 0x0102030405060708
  IO.println s!"fill64 shared: {f} {z}, copied: {addr f != addr z}"
  IO.println s!"read back: {(List.range 2).all fun k => getSpec64 f (1 + 8 * k) == 0x0102030405060708 + k.toUInt64}"
  let z := zeros n
  let p := addr z
  let e := fill16 z 3 4 0xfffe
  IO.println s!"fill16 exclusive: {e}, in place: {addr e == p}"
  -- a different size, so that this array is not shared with the previous one
  let z := zeros (n + 1)
  let p := addr z
  let e := fill64 z 2 2 0xfffffffffffffffe
  IO.println s!"fill64 exclusive: {e}, in place: {addr e == p}"
