/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import Init.Data.ByteArray.Wide.Lemmas
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import Lean.Kernel.LAsm.ByteInterp.BvBitTactics

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteArray
open _root_.ByteArray

@[simp] public theorem size_replicate (n : Nat) (v : UInt8) :
    (ByteArray.replicate n v).size = n :=
  Array.size_replicate

public theorem getElem_replicate (n : Nat) (v : UInt8) (i : Nat)
    (hi : i < (ByteArray.replicate n v).size) :
    (ByteArray.replicate n v)[i]'hi = v :=
  Array.getElem_replicate hi

@[simp]
public theorem size_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) : (a.usetUInt32LE i v h).size = a.size := by
  simp

@[simp]
public theorem size_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) : (a.usetUInt64LE i v h).size = a.size := by
  simp

public theorem ugetUInt32LE_eq_bytes (a : ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size) :
    a.ugetUInt32LE i h =
      a[i.toNat].toUInt32 |||
        (a[i.toNat + 1].toUInt32 <<< 8) |||
        (a[i.toNat + 2].toUInt32 <<< 16) |||
        (a[i.toNat + 3].toUInt32 <<< 24) := by
  apply UInt32.eq_of_toBitVec_eq
  ext k hk
  simp only [ugetUInt32LE, UInt32.toBitVec_ofBitVec, getElem_getBitVecLE (nbytes := 4) hk,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat,
    BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.shiftLeft_eq']
  grind

public theorem ugetUInt64LE_eq_bytes (a : ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size) :
    a.ugetUInt64LE i h =
      a[i.toNat].toUInt64 |||
        (a[i.toNat + 1].toUInt64 <<< 8) |||
        (a[i.toNat + 2].toUInt64 <<< 16) |||
        (a[i.toNat + 3].toUInt64 <<< 24) |||
        (a[i.toNat + 4].toUInt64 <<< 32) |||
        (a[i.toNat + 5].toUInt64 <<< 40) |||
        (a[i.toNat + 6].toUInt64 <<< 48) |||
        (a[i.toNat + 7].toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  ext k hk
  simp only [ugetUInt64LE, UInt64.toBitVec_ofBitVec, getElem_getBitVecLE (nbytes := 8) hk,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.shiftLeft_eq']
  grind

public theorem getElem_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size) :
    (a.usetUInt32LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 4 then
        (v >>> UInt32.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← size_usetUInt32LE a i v h]; exact hj) := by
  dsimp only [usetUInt32LE] at hj ⊢
  rw [getElem_setBitVecLE]
  split
  · next hin =>
    apply UInt8.eq_of_toBitVec_eq; ext k hk
    simp [BitVec.getElem_extractLsb', UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      Nat.mul_comm, Nat.add_comm, Nat.mod_eq_of_lt (by omega : 8 * (j - i.toNat) < 32)]
  · rfl

public theorem getElem_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size) :
    (a.usetUInt64LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 8 then
        (v >>> UInt64.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← size_usetUInt64LE a i v h]; exact hj) := by
  dsimp only [usetUInt64LE] at hj ⊢
  rw [getElem_setBitVecLE]
  split
  · next hin =>
    apply UInt8.eq_of_toBitVec_eq; ext k hk
    simp [BitVec.getElem_extractLsb', UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      Nat.mul_comm, Nat.add_comm, Nat.mod_eq_of_lt (by omega : 8 * (j - i.toNat) < 64)]
  · rfl

@[simp] public theorem ugetUInt64LE_usetUInt64LE_self (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) :
    (a.usetUInt64LE i v h).ugetUInt64LE i (by rw [size_usetUInt64LE]; exact h) = v := by
  simp

end Lean.Kernel.LAsm.ByteArray

namespace Lean.Kernel.LAsm.ByteInterp

@[expose, inline] public def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.replicate n 0

@[simp] public theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n :=
  ByteArray.size_replicate n 0

public theorem ugetUInt64LE_usetUInt64LE_disj (a : ByteArray) (i j : USize) (v : UInt64)
    (hi : i.toNat + 8 ≤ a.size) (hj : j.toNat + 8 ≤ a.size)
    (hdisj : j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat) :
    (a.usetUInt64LE i v hi).ugetUInt64LE j (by rw [ByteArray.size_usetUInt64LE]; exact hj) =
      a.ugetUInt64LE j hj := by
  have hb (k : Nat) (hk : k < a.size) (hno : ¬(i.toNat ≤ k ∧ k < i.toNat + 8)) :
      (a.usetUInt64LE i v hi)[k]'(by rw [ByteArray.size_usetUInt64LE]; exact hk) = a[k]'hk := by
    rw [ByteArray.getElem_usetUInt64LE, ite_eq_right hno]
  simp (disch := omega) only [ByteArray.ugetUInt64LE_eq_bytes, hb]

public theorem ugetUInt64LE_append_left (a b : ByteArray) (i : USize) (hi : i.toNat + 8 ≤ a.size) :
    (a ++ b).ugetUInt64LE i (by rw [ByteArray.size_append]; omega) = a.ugetUInt64LE i hi := by
  simp (disch := omega) only [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.getElem_append_left]

public theorem ugetUInt64LE_byte (w : ByteArray) (off : USize) (h : off.toNat + 8 ≤ w.size)
    (k : Fin 8) :
    (w.ugetUInt64LE off h >>> UInt64.ofNat (k.val * 8)).toUInt8 =
      w[off.toNat + k.val]'(by omega) := by
  rw [ByteArray.ugetUInt64LE_eq_bytes w off h]
  rcases k with ⟨kv, hkv⟩
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply UInt8.eq_of_toBitVec_eq; simp only [Nat.zero_mul, Nat.add_zero]; bv_bit_grind)

end Lean.Kernel.LAsm.ByteInterp
