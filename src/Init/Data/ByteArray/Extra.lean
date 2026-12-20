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
Reads the little-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four.
-/
@[extern "lean_byte_array_uget_uint32_le"]
public def ByteArray.ugetUInt32LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  have hk {k} (hk : k < 4) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt32 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt32 <<< 8 |||
  (a[i.toNat + 2]'(hk (by decide))).toUInt32 <<< 16 |||
  (a[i.toNat + 3]'(hk (by decide))).toUInt32 <<< 24

/--
Stores {name}`v` in little-endian order in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint32_le"]
public def ByteArray.usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (_h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8
    |>.set! (i.toNat + 2) (v >>> 16).toUInt8 |>.set! (i.toNat + 3) (v >>> 24).toUInt8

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
  have hk {k} (hk : k < 2) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt16 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt16 <<< 8

/--
Stores {name}`v` in little-endian order in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint16_le"]
public def ByteArray.usetUInt16LE (a : ByteArray) (i : USize) (v : UInt16)
    (_h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8

/--
Reads the little-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight.
-/
@[extern "lean_byte_array_uget_uint64_le"]
public def ByteArray.ugetUInt64LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  have hk {k} (hk : k < 8) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt64 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt64 <<< 8 |||
  (a[i.toNat + 2]'(hk (by decide))).toUInt64 <<< 16 |||
  (a[i.toNat + 3]'(hk (by decide))).toUInt64 <<< 24 |||
  (a[i.toNat + 4]'(hk (by decide))).toUInt64 <<< 32 |||
  (a[i.toNat + 5]'(hk (by decide))).toUInt64 <<< 40 |||
  (a[i.toNat + 6]'(hk (by decide))).toUInt64 <<< 48 |||
  (a[i.toNat + 7]'(hk (by decide))).toUInt64 <<< 56

/--
Stores {name}`v` in little-endian order in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint64_le"]
public def ByteArray.usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (_h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8
    |>.set! (i.toNat + 2) (v >>> 16).toUInt8 |>.set! (i.toNat + 3) (v >>> 24).toUInt8
    |>.set! (i.toNat + 4) (v >>> 32).toUInt8 |>.set! (i.toNat + 5) (v >>> 40).toUInt8
    |>.set! (i.toNat + 6) (v >>> 48).toUInt8 |>.set! (i.toNat + 7) (v >>> 56).toUInt8

/--
Reads the little-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt16LE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint16_le"]
public def ByteArray.getUInt16LE (a : @& ByteArray) (i : @& Nat)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  have hk {k} (hk : k < 2) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt16 |||
  (a[i + 1]'(hk (by decide))).toUInt16 <<< 8

/--
Stores {name}`v` in little-endian order in the two bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint16_le"]
public def ByteArray.setUInt16LE (a : ByteArray) (i : @& Nat) (v : UInt16)
    (_h : i + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i v.toUInt8 |>.set! (i + 1) (v >>> 8).toUInt8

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
  have hk {k} (hk : k < 4) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt32 |||
  (a[i + 1]'(hk (by decide))).toUInt32 <<< 8 |||
  (a[i + 2]'(hk (by decide))).toUInt32 <<< 16 |||
  (a[i + 3]'(hk (by decide))).toUInt32 <<< 24

/--
Stores {name}`v` in little-endian order in the four bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint32_le"]
public def ByteArray.setUInt32LE (a : ByteArray) (i : @& Nat) (v : UInt32)
    (_h : i + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i v.toUInt8 |>.set! (i + 1) (v >>> 8).toUInt8
    |>.set! (i + 2) (v >>> 16).toUInt8 |>.set! (i + 3) (v >>> 24).toUInt8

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
  have hk {k} (hk : k < 8) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt64 |||
  (a[i + 1]'(hk (by decide))).toUInt64 <<< 8 |||
  (a[i + 2]'(hk (by decide))).toUInt64 <<< 16 |||
  (a[i + 3]'(hk (by decide))).toUInt64 <<< 24 |||
  (a[i + 4]'(hk (by decide))).toUInt64 <<< 32 |||
  (a[i + 5]'(hk (by decide))).toUInt64 <<< 40 |||
  (a[i + 6]'(hk (by decide))).toUInt64 <<< 48 |||
  (a[i + 7]'(hk (by decide))).toUInt64 <<< 56

/--
Stores {name}`v` in little-endian order in the eight bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint64_le"]
public def ByteArray.setUInt64LE (a : ByteArray) (i : @& Nat) (v : UInt64)
    (_h : i + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i v.toUInt8 |>.set! (i + 1) (v >>> 8).toUInt8
    |>.set! (i + 2) (v >>> 16).toUInt8 |>.set! (i + 3) (v >>> 24).toUInt8
    |>.set! (i + 4) (v >>> 32).toUInt8 |>.set! (i + 5) (v >>> 40).toUInt8
    |>.set! (i + 6) (v >>> 48).toUInt8 |>.set! (i + 7) (v >>> 56).toUInt8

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
  have hk {k} (hk : k < 2) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt16 <<< 8 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt16

/--
Stores {name}`v` in big-endian order in the two bytes starting at byte offset {name}`i`.

The offset need not be a multiple of two. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint16_be"]
public def ByteArray.usetUInt16BE (a : ByteArray) (i : USize) (v : UInt16)
    (_h : i.toNat + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat (v >>> 8).toUInt8 |>.set! (i.toNat + 1) v.toUInt8

/--
Reads the big-endian {name}`UInt16` stored in the two bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt16BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint16_be"]
public def ByteArray.getUInt16BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 2 ≤ a.size := by get_elem_tactic) : UInt16 :=
  have hk {k} (hk : k < 2) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt16 <<< 8 |||
  (a[i + 1]'(hk (by decide))).toUInt16

/--
Stores {name}`v` in big-endian order in the two bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint16_be"]
public def ByteArray.setUInt16BE (a : ByteArray) (i : @& Nat) (v : UInt16)
    (_h : i + 2 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i (v >>> 8).toUInt8 |>.set! (i + 1) v.toUInt8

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
  have hk {k} (hk : k < 4) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt32 <<< 24 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt32 <<< 16 |||
  (a[i.toNat + 2]'(hk (by decide))).toUInt32 <<< 8 |||
  (a[i.toNat + 3]'(hk (by decide))).toUInt32

/--
Stores {name}`v` in big-endian order in the four bytes starting at byte offset {name}`i`.

The offset need not be a multiple of four. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint32_be"]
public def ByteArray.usetUInt32BE (a : ByteArray) (i : USize) (v : UInt32)
    (_h : i.toNat + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat (v >>> 24).toUInt8 |>.set! (i.toNat + 1) (v >>> 16).toUInt8
    |>.set! (i.toNat + 2) (v >>> 8).toUInt8 |>.set! (i.toNat + 3) v.toUInt8

/--
Reads the big-endian {name}`UInt32` stored in the four bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt32BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint32_be"]
public def ByteArray.getUInt32BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 4 ≤ a.size := by get_elem_tactic) : UInt32 :=
  have hk {k} (hk : k < 4) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt32 <<< 24 |||
  (a[i + 1]'(hk (by decide))).toUInt32 <<< 16 |||
  (a[i + 2]'(hk (by decide))).toUInt32 <<< 8 |||
  (a[i + 3]'(hk (by decide))).toUInt32

/--
Stores {name}`v` in big-endian order in the four bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint32_be"]
public def ByteArray.setUInt32BE (a : ByteArray) (i : @& Nat) (v : UInt32)
    (_h : i + 4 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i (v >>> 24).toUInt8 |>.set! (i + 1) (v >>> 16).toUInt8
    |>.set! (i + 2) (v >>> 8).toUInt8 |>.set! (i + 3) v.toUInt8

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
  have hk {k} (hk : k < 8) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt64 <<< 56 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt64 <<< 48 |||
  (a[i.toNat + 2]'(hk (by decide))).toUInt64 <<< 40 |||
  (a[i.toNat + 3]'(hk (by decide))).toUInt64 <<< 32 |||
  (a[i.toNat + 4]'(hk (by decide))).toUInt64 <<< 24 |||
  (a[i.toNat + 5]'(hk (by decide))).toUInt64 <<< 16 |||
  (a[i.toNat + 6]'(hk (by decide))).toUInt64 <<< 8 |||
  (a[i.toNat + 7]'(hk (by decide))).toUInt64

/--
Stores {name}`v` in big-endian order in the eight bytes starting at byte offset {name}`i`.

The offset need not be a multiple of eight. The array is modified in-place if there are no other
references to it.
-/
@[extern "lean_byte_array_uset_uint64_be"]
public def ByteArray.usetUInt64BE (a : ByteArray) (i : USize) (v : UInt64)
    (_h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat (v >>> 56).toUInt8 |>.set! (i.toNat + 1) (v >>> 48).toUInt8
    |>.set! (i.toNat + 2) (v >>> 40).toUInt8 |>.set! (i.toNat + 3) (v >>> 32).toUInt8
    |>.set! (i.toNat + 4) (v >>> 24).toUInt8 |>.set! (i.toNat + 5) (v >>> 16).toUInt8
    |>.set! (i.toNat + 6) (v >>> 8).toUInt8 |>.set! (i.toNat + 7) v.toUInt8

/--
Reads the big-endian {name}`UInt64` stored in the eight bytes starting at byte offset {name}`i`.
Callers must prove that these bytes are in bounds.

Use {name}`ByteArray.ugetUInt64BE` for a more efficient alternative.
-/
@[extern "lean_byte_array_fget_uint64_be"]
public def ByteArray.getUInt64BE (a : @& ByteArray) (i : @& Nat)
    (h : i + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  have hk {k} (hk : k < 8) : i + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i + 0]'(hk (by decide))).toUInt64 <<< 56 |||
  (a[i + 1]'(hk (by decide))).toUInt64 <<< 48 |||
  (a[i + 2]'(hk (by decide))).toUInt64 <<< 40 |||
  (a[i + 3]'(hk (by decide))).toUInt64 <<< 32 |||
  (a[i + 4]'(hk (by decide))).toUInt64 <<< 24 |||
  (a[i + 5]'(hk (by decide))).toUInt64 <<< 16 |||
  (a[i + 6]'(hk (by decide))).toUInt64 <<< 8 |||
  (a[i + 7]'(hk (by decide))).toUInt64

/--
Stores {name}`v` in big-endian order in the eight bytes starting at byte offset {name}`i`. Callers
must prove that these bytes are in bounds.

The array is modified in-place if there are no other references to it.
-/
@[extern "lean_byte_array_fset_uint64_be"]
public def ByteArray.setUInt64BE (a : ByteArray) (i : @& Nat) (v : UInt64)
    (_h : i + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i (v >>> 56).toUInt8 |>.set! (i + 1) (v >>> 48).toUInt8
    |>.set! (i + 2) (v >>> 40).toUInt8 |>.set! (i + 3) (v >>> 32).toUInt8
    |>.set! (i + 4) (v >>> 24).toUInt8 |>.set! (i + 5) (v >>> 16).toUInt8
    |>.set! (i + 6) (v >>> 8).toUInt8 |>.set! (i + 7) v.toUInt8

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
