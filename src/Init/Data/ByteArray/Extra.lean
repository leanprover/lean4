/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import Init.Data.ByteArray.Basic
import Init.Data.String.Defs
import Init.Data.UInt.Basic
import Init.Omega

set_option doc.verso true

/--
Interprets a {name}`ByteArray` of size 8 as a little-endian {name}`UInt64`.

Panics if the array's size is not 8.
-/
public def ByteArray.toUInt64LE! (bs : ByteArray) : UInt64 :=
  assert! bs.size == 8
  (bs.get! 7).toUInt64 <<< 0x38 |||
  (bs.get! 6).toUInt64 <<< 0x30 |||
  (bs.get! 5).toUInt64 <<< 0x28 |||
  (bs.get! 4).toUInt64 <<< 0x20 |||
  (bs.get! 3).toUInt64 <<< 0x18 |||
  (bs.get! 2).toUInt64 <<< 0x10 |||
  (bs.get! 1).toUInt64 <<< 0x8  |||
  (bs.get! 0).toUInt64

/--
Interprets a {name}`ByteArray` of size 8 as a big-endian {name}`UInt64`.

Panics if the array's size is not 8.
-/
public def ByteArray.toUInt64BE! (bs : ByteArray) : UInt64 :=
  assert! bs.size == 8
  (bs.get! 0).toUInt64 <<< 0x38 |||
  (bs.get! 1).toUInt64 <<< 0x30 |||
  (bs.get! 2).toUInt64 <<< 0x28 |||
  (bs.get! 3).toUInt64 <<< 0x20 |||
  (bs.get! 4).toUInt64 <<< 0x18 |||
  (bs.get! 5).toUInt64 <<< 0x10 |||
  (bs.get! 6).toUInt64 <<< 0x8  |||
  (bs.get! 7).toUInt64

/--
Reads the {name}`nbytes` bytes starting at byte offset {name}`i` as a bitvector, in little-endian
order: the byte at offset {name}`i` supplies the least significant eight bits.

This is the model for the fixed-width accessors such as `ByteArray.getUInt32LE`.
-/
public def ByteArray.getBitVecLE (a : ByteArray) (i : Nat) (nbytes : Nat)
    (h : i + nbytes ≤ a.size := by get_elem_tactic) : BitVec (8 * nbytes) :=
  go 0 (Nat.zero_le _) 0#0
where
  go (k : Nat) (hk : k ≤ nbytes) (acc : BitVec (8 * k)) : BitVec (8 * nbytes) :=
    if hk' : k < nbytes then
      go (k + 1) hk' ((a[i + k].toBitVec ++ acc).cast (by omega))
    else
      acc.cast (by omega)

/--
Reads the {name}`nbytes` bytes starting at byte offset {name}`i` as a bitvector, in big-endian
order: the byte at offset {name}`i` supplies the most significant eight bits.

This is the model for the fixed-width accessors such as `ByteArray.getUInt32BE`.
-/
public def ByteArray.getBitVecBE (a : ByteArray) (i : Nat) (nbytes : Nat)
    (h : i + nbytes ≤ a.size := by get_elem_tactic) : BitVec (8 * nbytes) :=
  go 0 (Nat.zero_le _) 0#0
where
  go (k : Nat) (hk : k ≤ nbytes) (acc : BitVec (8 * k)) : BitVec (8 * nbytes) :=
    if hk' : k < nbytes then
      go (k + 1) hk' ((acc ++ a[i + k].toBitVec).cast (by omega))
    else
      acc.cast (by omega)

/--
Stores {name}`v` in little-endian order in the {name}`nbytes` bytes starting at byte offset
{name}`i`.

This is the model for the fixed-width accessors such as `ByteArray.setUInt32LE`.
-/
public def ByteArray.setBitVecLE (a : ByteArray) (i : Nat) (nbytes : Nat) (v : BitVec (8 * nbytes))
    (h : i + nbytes ≤ a.size := by get_elem_tactic) : ByteArray :=
  go 0 (Nat.zero_le _) a h
where
  go (k : Nat) (hk : k ≤ nbytes) (acc : ByteArray) (h : i + nbytes ≤ acc.size) : ByteArray :=
    if hk' : k < nbytes then
      go (k + 1) hk' (acc.set (i + k) ⟨v.extractLsb' (8 * k) 8⟩ (by omega))
        (by simp only [← ByteArray.size_data, ByteArray.set, Array.size_set] at h ⊢; exact h)
    else
      acc

/--
Stores {name}`v` in big-endian order in the {name}`nbytes` bytes starting at byte offset
{name}`i`.

This is the model for the fixed-width accessors such as `ByteArray.setUInt32BE`.
-/
public def ByteArray.setBitVecBE (a : ByteArray) (i : Nat) (nbytes : Nat) (v : BitVec (8 * nbytes))
    (h : i + nbytes ≤ a.size := by get_elem_tactic) : ByteArray :=
  go 0 (Nat.zero_le _) a h
where
  go (k : Nat) (hk : k ≤ nbytes) (acc : ByteArray) (h : i + nbytes ≤ acc.size) : ByteArray :=
    if hk' : k < nbytes then
      go (k + 1) hk' (acc.set (i + k) ⟨v.extractLsb' (8 * (nbytes - k - 1)) 8⟩ (by omega))
        (by simp only [← ByteArray.size_data, ByteArray.set, Array.size_set] at h ⊢; exact h)
    else
      acc

theorem ByteArray.setBitVecLE.size_go {a : ByteArray} {i n v k hk acc h} :
    (setBitVecLE.go a i n v k hk acc h).size = acc.size := by
  fun_induction setBitVecLE.go <;> simp_all [← size_data, ByteArray.set]

@[simp] public theorem ByteArray.size_setBitVecLE {a : ByteArray} {i nbytes : Nat}
    {v : BitVec (8 * nbytes)} {h} :
    (a.setBitVecLE i nbytes v h).size = a.size := by
  rw [setBitVecLE, setBitVecLE.size_go]

theorem ByteArray.setBitVecBE.size_go {a : ByteArray} {i n v k hk acc h} :
    (setBitVecBE.go a i n v k hk acc h).size = acc.size := by
  fun_induction setBitVecBE.go <;> simp_all [← size_data, ByteArray.set]

@[simp] public theorem ByteArray.size_setBitVecBE {a : ByteArray} {i nbytes : Nat}
    {v : BitVec (8 * nbytes)} {h} :
    (a.setBitVecBE i nbytes v h).size = a.size := by
  rw [setBitVecBE, setBitVecBE.size_go]

/--
Reads the little-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four.
-/
@[extern "lean_byte_array_uget_uint32_le"]
public def ByteArray.ugetUInt32LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  UInt32.ofBitVec (a.getBitVecLE i.toNat 4 h)

/--
Stores {name}`v` in little-endian order in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint32_le"]
public def ByteArray.usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i.toNat 4 v.toBitVec h

/--
Returns an array of {name}`n` bytes, each equal to {name}`v`.
-/
@[extern "lean_byte_array_replicate"]
public def ByteArray.replicate (n : @& Nat) (v : UInt8) : ByteArray :=
  ⟨Array.replicate n v⟩

/--
Returns the first {name}`n` bytes of {name}`a`, or {name}`a` itself if it has at most {name}`n`
bytes.

If there are no other references to the array, it is shrunk in-place without copying.
-/
@[extern "lean_byte_array_shrink"]
public def ByteArray.shrink (a : ByteArray) (n : @& Nat) : ByteArray :=
  a.extract 0 n

/--
Reads the little-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two.
-/
@[extern "lean_byte_array_uget_uint16_le"]
public def ByteArray.ugetUInt16LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  UInt16.ofBitVec (a.getBitVecLE i.toNat 2 h)

/--
Stores {name}`v` in little-endian order in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint16_le"]
public def ByteArray.usetUInt16LE (a : ByteArray) (i : USize) (v : UInt16)
    (h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i.toNat 2 v.toBitVec h

/--
Reads the little-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight.
-/
@[extern "lean_byte_array_uget_uint64_le"]
public def ByteArray.ugetUInt64LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  UInt64.ofBitVec (a.getBitVecLE i.toNat 8 h)

/--
Stores {name}`v` in little-endian order in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint64_le"]
public def ByteArray.usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i.toNat 8 v.toBitVec h

/--
Reads the little-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt16LE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint16_le"]
public def ByteArray.getUInt16LE (a : @& ByteArray) (i : @& Nat)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  UInt16.ofBitVec (a.getBitVecLE i 2 h)

/--
Stores {name}`v` in little-endian order in the two bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint16_le"]
public def ByteArray.setUInt16LE (a : ByteArray) (i : @& Nat) (v : UInt16)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i 2 v.toBitVec h

/--
Reads the little-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt16LE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt16LE! (a : ByteArray) (i : Nat) : UInt16 :=
  if h : i + 2 ≤ a.size then a.getUInt16LE i h else outOfBounds

/--
Stores {name}`v` in little-endian order in the two bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt16LE! (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray :=
  if h : i + 2 ≤ a.size then a.setUInt16LE i v h else @outOfBounds _ ⟨a⟩

/--
Reads the little-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt32LE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint32_le"]
public def ByteArray.getUInt32LE (a : @& ByteArray) (i : @& Nat)
    (h : i + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  UInt32.ofBitVec (a.getBitVecLE i 4 h)

/--
Stores {name}`v` in little-endian order in the four bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint32_le"]
public def ByteArray.setUInt32LE (a : ByteArray) (i : @& Nat) (v : UInt32)
    (h : i + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i 4 v.toBitVec h

/--
Reads the little-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt32LE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt32LE! (a : ByteArray) (i : Nat) : UInt32 :=
  if h : i + 4 ≤ a.size then a.getUInt32LE i h else outOfBounds

/--
Stores {name}`v` in little-endian order in the four bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt32LE! (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  if h : i + 4 ≤ a.size then a.setUInt32LE i v h else @outOfBounds _ ⟨a⟩

/--
Reads the little-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt64LE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint64_le"]
public def ByteArray.getUInt64LE (a : @& ByteArray) (i : @& Nat)
    (h : i + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  UInt64.ofBitVec (a.getBitVecLE i 8 h)

/--
Stores {name}`v` in little-endian order in the eight bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint64_le"]
public def ByteArray.setUInt64LE (a : ByteArray) (i : @& Nat) (v : UInt64)
    (h : i + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecLE i 8 v.toBitVec h

/--
Reads the little-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt64LE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt64LE! (a : ByteArray) (i : Nat) : UInt64 :=
  if h : i + 8 ≤ a.size then a.getUInt64LE i h else outOfBounds

/--
Stores {name}`v` in little-endian order in the eight bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt64LE! (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.size then a.setUInt64LE i v h else @outOfBounds _ ⟨a⟩

/--
Reads the big-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two.
-/
@[extern "lean_byte_array_uget_uint16_be"]
public def ByteArray.ugetUInt16BE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  UInt16.ofBitVec (a.getBitVecBE i.toNat 2 h)

/--
Stores {name}`v` in big-endian order in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint16_be"]
public def ByteArray.usetUInt16BE (a : ByteArray) (i : USize) (v : UInt16)
    (h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i.toNat 2 v.toBitVec h

/--
Reads the big-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt16BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint16_be"]
public def ByteArray.getUInt16BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  UInt16.ofBitVec (a.getBitVecBE i 2 h)

/--
Stores {name}`v` in big-endian order in the two bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint16_be"]
public def ByteArray.setUInt16BE (a : ByteArray) (i : @& Nat) (v : UInt16)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i 2 v.toBitVec h

/--
Reads the big-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt16BE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt16BE! (a : ByteArray) (i : Nat) : UInt16 :=
  if h : i + 2 ≤ a.size then a.getUInt16BE i h else outOfBounds

/--
Stores {name}`v` in big-endian order in the two bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt16BE! (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray :=
  if h : i + 2 ≤ a.size then a.setUInt16BE i v h else @outOfBounds _ ⟨a⟩

/--
Reads the big-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four.
-/
@[extern "lean_byte_array_uget_uint32_be"]
public def ByteArray.ugetUInt32BE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  UInt32.ofBitVec (a.getBitVecBE i.toNat 4 h)

/--
Stores {name}`v` in big-endian order in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint32_be"]
public def ByteArray.usetUInt32BE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i.toNat 4 v.toBitVec h

/--
Reads the big-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt32BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint32_be"]
public def ByteArray.getUInt32BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  UInt32.ofBitVec (a.getBitVecBE i 4 h)

/--
Stores {name}`v` in big-endian order in the four bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint32_be"]
public def ByteArray.setUInt32BE (a : ByteArray) (i : @& Nat) (v : UInt32)
    (h : i + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i 4 v.toBitVec h

/--
Reads the big-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt32BE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt32BE! (a : ByteArray) (i : Nat) : UInt32 :=
  if h : i + 4 ≤ a.size then a.getUInt32BE i h else outOfBounds

/--
Stores {name}`v` in big-endian order in the four bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt32BE! (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  if h : i + 4 ≤ a.size then a.setUInt32BE i v h else @outOfBounds _ ⟨a⟩

/--
Reads the big-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight.
-/
@[extern "lean_byte_array_uget_uint64_be"]
public def ByteArray.ugetUInt64BE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  UInt64.ofBitVec (a.getBitVecBE i.toNat 8 h)

/--
Stores {name}`v` in big-endian order in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint64_be"]
public def ByteArray.usetUInt64BE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i.toNat 8 v.toBitVec h

/--
Reads the big-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt64BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint64_be"]
public def ByteArray.getUInt64BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  UInt64.ofBitVec (a.getBitVecBE i 8 h)

/--
Stores {name}`v` in big-endian order in the eight bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint64_be"]
public def ByteArray.setUInt64BE (a : ByteArray) (i : @& Nat) (v : UInt64)
    (h : i + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.setBitVecBE i 8 v.toBitVec h

/--
Reads the big-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.
Panics if these bytes are not all in bounds; {name}`ByteArray.getUInt64BE` instead takes a proof
that they are.
-/
public def ByteArray.getUInt64BE! (a : ByteArray) (i : Nat) : UInt64 :=
  if h : i + 8 ≤ a.size then a.getUInt64BE i h else outOfBounds

/--
Stores {name}`v` in big-endian order in the eight bytes starting at byte offset {name}`i`. Panics,
leaving the array unchanged, if these bytes are not all in bounds.

The array is modified in-place if there are no other references to it.
-/
public def ByteArray.setUInt64BE! (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.size then a.setUInt64BE i v h else @outOfBounds _ ⟨a⟩
