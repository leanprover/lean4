/-!
Tests the big-endian and `Nat`-indexed wide accessors of `ByteArray` in the interpreter, and that
the lemmas about them apply.
-/

def bytes : ByteArray := ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99]⟩

#guard bytes.getUInt16LE! 1 == 0x3322
#guard bytes.getUInt16BE! 1 == 0x2233
#guard bytes.getUInt32LE! 1 == 0x55443322
#guard bytes.getUInt32BE! 1 == 0x22334455
#guard bytes.getUInt64LE! 1 == 0x9988776655443322
#guard bytes.getUInt64BE! 1 == 0x2233445566778899
#guard bytes.getUInt64BE 1 (by decide) == 0x2233445566778899
#guard (if h : (5 : USize).toNat + 4 ≤ bytes.size then bytes.ugetUInt32BE 5 h else 0) == 0x66778899
#guard (bytes.setUInt32BE! 2 0xa1b2c3d4).data == #[0x11, 0x22, 0xa1, 0xb2, 0xc3, 0xd4, 0x77, 0x88, 0x99]
#guard (bytes.setUInt32LE! 2 0xa1b2c3d4).data == #[0x11, 0x22, 0xd4, 0xc3, 0xb2, 0xa1, 0x77, 0x88, 0x99]
#guard (if h : (7 : USize).toNat + 2 ≤ bytes.size then (bytes.usetUInt16BE 7 0xa1b2 h).data else #[]) ==
  #[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0xa1, 0xb2]
#guard (bytes.setUInt64BE 1 0x0102030405060708 (by decide)).getUInt64LE! 1 == 0x0807060504030201

open ByteArray

example (a : ByteArray) (i : USize) (v : UInt32) (h : i.toNat + 4 ≤ a.size) h' :
    (a.usetUInt32BE i v h).ugetUInt32BE i h' = v := by
  simp

example (a : ByteArray) (i : Nat) (v : UInt16) (h : i + 2 ≤ a.size) :
    (a.setUInt16LE! i v).getUInt16LE! i = v :=
  getUInt16LE!_setUInt16LE!_self h

example (a : ByteArray) (v : UInt64) (h : 16 ≤ a.size) :
    (a.setUInt64BE 0 v (by omega)).getUInt64BE 8 (by simp; omega) = a.getUInt64BE 8 (by omega) :=
  getUInt64BE_setUInt64BE_of_disjoint (by omega)

example (a : ByteArray) (v : UInt32) :
    (a.setUInt32LE! 8 v).getUInt32LE! 0 = a.getUInt32LE! 0 :=
  getUInt32LE!_setUInt32LE!_of_disjoint (by omega)

example (a : ByteArray) (v : UInt64) (i : Nat) : (a.setUInt64LE! i v).size = a.size := by
  simp

example (a : ByteArray) (h : a.size < 4) : a.getUInt32BE! 1 = 0 :=
  getUInt32BE!_eq_zero_of_size_lt (by omega)
