/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Kim Morrison
-/
module

prelude
public import Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Extra
import Init.ByCases
import Init.Data.ByteArray.Lemmas
import Init.Data.Array.Lemmas
import Init.Data.UInt
import Init.Data.BitVec
public import Init.Data.BitVec.Basic
import Init.Omega

/-!
# Lemmas about the wide fixed-width accessors of `ByteArray`

The read and write lemmas are proved once, for the bitvector model `getBitVecLE`/`getBitVecBE` and
`setBitVecLE`/`setBitVecBE` that the fixed-width accessors are defined through, and transferred to
each width and byte order.

The `USize`-indexed accessors `ugetUIntWE`/`usetUIntWE` are rewritten by `simp` to the `Nat`-indexed
`getUIntWE`/`setUIntWE`, about which the lemmas are stated, and the panicking `getUIntWE!`/`setUIntWE!`
agree with these in bounds. A store changes exactly the bytes of its own window, so a load reads back
the stored value, and loads and byte reads outside the window are unaffected.
-/

public section

namespace ByteArray

/-! ### The bitvector model -/

private theorem getBitVecLE.getElem_go {a : ByteArray} {i n h k hk acc j hj} :
    (getBitVecLE.go a i n h k hk acc)[j]'hj =
      if h : j < 8 * k then acc[j] else a[i + j / 8].toBitVec[j % 8] := by
  fun_induction getBitVecLE.go with
  | case1 k _ acc hk ih =>
    rw [ih]; split
    · simp only [BitVec.getElem_cast, BitVec.getElem_append]
      split
      · rfl
      · congr <;> omega
    · rw [dite_eq_right (by omega)]
  | case2 => rw [dite_eq_left (by omega), BitVec.getElem_cast]

theorem getElem_getBitVecLE {a : ByteArray} {i nbytes : Nat} {h} {j : Nat} (hj : j < 8 * nbytes) :
    (a.getBitVecLE i nbytes h)[j] = a[i + j / 8].toBitVec[j % 8] := by
  simp [getBitVecLE, getBitVecLE.getElem_go]

private theorem getBitVecBE.getMsbD_go {a : ByteArray} {i n h k hk acc j} (hj : j < 8 * n) :
    (getBitVecBE.go a i n h k hk acc).getMsbD j =
      if j < 8 * k then acc.getMsbD j else a[i + j / 8].toBitVec.getMsbD (j % 8) := by
  fun_induction getBitVecBE.go with
  | case1 k _ acc hk ih =>
    rw [ih]; split
    · simp only [BitVec.getMsbD_cast, BitVec.getMsbD_append, ← Nat.not_lt, ite_not]
      split
      · rfl
      · congr <;> omega
    · rw [ite_eq_right (by omega)]
  | case2 => rw [ite_eq_left (by omega), BitVec.getMsbD_cast]

theorem getElem_getBitVecBE {a : ByteArray} {i nbytes : Nat} {h} {j : Nat} (hj : j < 8 * nbytes) :
    (a.getBitVecBE i nbytes h)[j] = a[i + nbytes - j / 8 - 1].toBitVec[j % 8] := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_eq_getMsbD, getBitVecBE,
    getBitVecBE.getMsbD_go (by omega), ite_eq_right (by omega), decide_eq_true hj, Bool.true_and,
    BitVec.getMsbD_eq_getLsbD, decide_eq_true (by omega), Bool.true_and,
    BitVec.getLsbD_eq_getElem (by omega)]
  congr <;> omega

private theorem getElem_set_aux {a : ByteArray} {i : Nat} {v : UInt8} {h} {j : Nat} {hj} :
    (a.set i v h)[j]'hj =
      if i = j then v else a[j]'(by simpa [ByteArray.set, ← size_data] using hj) := by
  simp only [ByteArray.set, getElem_eq_getElem_data, Array.getElem_set]

private theorem setBitVecLE.getElem_go {a : ByteArray} {i n v k hk acc h j hj} :
    (setBitVecLE.go a i n v k hk acc h)[j]'hj =
      if i + k ≤ j ∧ j < i + n then UInt8.ofBitVec (v.extractLsb' (8 * (j - i)) 8)
      else acc[j]'(by simpa [size_go] using hj) := by
  fun_induction setBitVecLE.go with
  | case1 k _ acc h hk ih =>
    unfold go
    simp only [hk, ↓reduceDIte, ih]
    split
    · rw [ite_eq_left (by omega)]
    split
    · simp [show j = i + k by omega, getElem_set_aux]
    · rw [getElem_set_aux, ite_eq_right (by omega)]
  | case2 k hk acc h hk' =>
    unfold go
    simp only [hk', ↓reduceDIte, right_eq_ite_iff, and_imp]
    intros; omega

theorem getElem_setBitVecLE {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)} {h} {j : Nat}
    (hj : j < (a.setBitVecLE i nbytes v h).size) :
    (a.setBitVecLE i nbytes v h)[j] =
      if i ≤ j ∧ j < i + nbytes then UInt8.ofBitVec (v.extractLsb' (8 * (j - i)) 8)
      else a[j]'(by simpa using hj) := by
  simp [setBitVecLE, setBitVecLE.getElem_go]

private theorem setBitVecBE.getElem_go {a : ByteArray} {i n v k hk acc h j hj} :
    (setBitVecBE.go a i n v k hk acc h)[j]'hj =
      if i + k ≤ j ∧ j < i + n then UInt8.ofBitVec (v.extractLsb' (8 * (i + n - j - 1)) 8)
      else acc[j]'(by simpa [size_go] using hj) := by
  fun_induction setBitVecBE.go with
  | case1 k _ acc h hk ih =>
    unfold go
    simp only [hk, ↓reduceDIte, ih]
    split
    · rw [ite_eq_left (by omega)]
    split
    · simp [show j = i + k by omega, getElem_set_aux]; congr 2; omega
    · rw [getElem_set_aux, ite_eq_right (by omega)]
  | case2 k hk acc h hk' =>
    unfold go
    simp only [hk', ↓reduceDIte, right_eq_ite_iff, and_imp]
    intros; omega

theorem getElem_setBitVecBE {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)} {h} {j : Nat}
    (hj : j < (a.setBitVecBE i nbytes v h).size) :
    (a.setBitVecBE i nbytes v h)[j] =
      if i ≤ j ∧ j < i + nbytes then UInt8.ofBitVec (v.extractLsb' (8 * (i + nbytes - j - 1)) 8)
      else a[j]'(by simpa using hj) := by
  simp [setBitVecBE, setBitVecBE.getElem_go]

theorem getBitVecLE_setBitVecLE_self {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h h'} : (a.setBitVecLE i nbytes v h).getBitVecLE i nbytes h' = v := by
  ext j hj
  rw [getElem_getBitVecLE hj, getElem_setBitVecLE, ite_eq_left (by omega)]
  simp [Nat.div_add_mod, hj]

theorem getBitVecBE_setBitVecBE_self {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h h'} : (a.setBitVecBE i nbytes v h).getBitVecBE i nbytes h' = v := by
  ext j hj
  rw [getElem_getBitVecBE hj, getElem_setBitVecBE, ite_eq_left (by omega)]
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  congr 1; omega

theorem getElem_setBitVecLE_of_outside {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h} {j : Nat} {hj} (hd : j < i ∨ i + nbytes ≤ j) :
    (a.setBitVecLE i nbytes v h)[j]'hj = a[j]'(by simpa using hj) := by
  rw [getElem_setBitVecLE, ite_eq_right (by omega)]

theorem getElem_setBitVecBE_of_outside {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h} {j : Nat} {hj} (hd : j < i ∨ i + nbytes ≤ j) :
    (a.setBitVecBE i nbytes v h)[j]'hj = a[j]'(by simpa using hj) := by
  rw [getElem_setBitVecBE, ite_eq_right (by omega)]

theorem getElem!_setBitVecLE_of_outside {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h} {j : Nat} (hd : j < i ∨ i + nbytes ≤ j) : (a.setBitVecLE i nbytes v h)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.setBitVecLE i nbytes v h) j (by simpa using hj), getElem!_pos a j hj,
      getElem_setBitVecLE_of_outside hd]
  · rw [getElem!_neg (a.setBitVecLE i nbytes v h) j (by simpa using hj), getElem!_neg a j hj]

theorem getElem!_setBitVecBE_of_outside {a : ByteArray} {i nbytes : Nat} {v : BitVec (8 * nbytes)}
    {h} {j : Nat} (hd : j < i ∨ i + nbytes ≤ j) : (a.setBitVecBE i nbytes v h)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.setBitVecBE i nbytes v h) j (by simpa using hj), getElem!_pos a j hj,
      getElem_setBitVecBE_of_outside hd]
  · rw [getElem!_neg (a.setBitVecBE i nbytes v h) j (by simpa using hj), getElem!_neg a j hj]

theorem getBitVecLE_setBitVecLE_of_disjoint {a : ByteArray} {i₁ i₂ n₁ n₂ : Nat}
    {v : BitVec (8 * n₁)} {h₁ h₂} (hd : i₂ + n₂ ≤ i₁ ∨ i₁ + n₁ ≤ i₂) :
    (a.setBitVecLE i₁ n₁ v h₁).getBitVecLE i₂ n₂ h₂ = a.getBitVecLE i₂ n₂ (by simpa using h₂) := by
  ext j hj
  rw [getElem_getBitVecLE hj, getElem_getBitVecLE hj, getElem_setBitVecLE_of_outside (by omega)]

theorem getBitVecBE_setBitVecBE_of_disjoint {a : ByteArray} {i₁ i₂ n₁ n₂ : Nat}
    {v : BitVec (8 * n₁)} {h₁ h₂} (hd : i₂ + n₂ ≤ i₁ ∨ i₁ + n₁ ≤ i₂) :
    (a.setBitVecBE i₁ n₁ v h₁).getBitVecBE i₂ n₂ h₂ = a.getBitVecBE i₂ n₂ (by simpa using h₂) := by
  ext j hj
  rw [getElem_getBitVecBE hj, getElem_getBitVecBE hj, getElem_setBitVecBE_of_outside (by omega)]

/-! ### `UInt16`, little-endian -/

@[simp] theorem ugetUInt16LE_eq_getUInt16LE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt16LE i h = a.getUInt16LE i.toNat h := by
  simp only [ugetUInt16LE, getUInt16LE]

@[simp] theorem usetUInt16LE_eq_setUInt16LE {a : ByteArray} {i : USize} {v : UInt16} {h} :
    a.usetUInt16LE i v h = a.setUInt16LE i.toNat v h := by
  simp only [usetUInt16LE, setUInt16LE]

theorem getUInt16LE!_eq_getUInt16LE {a : ByteArray} {i : Nat} (h : i + 2 ≤ a.size) :
    a.getUInt16LE! i = a.getUInt16LE i h := dite_eq_left h

theorem setUInt16LE!_eq_setUInt16LE {a : ByteArray} {i : Nat} {v : UInt16} (h : i + 2 ≤ a.size) :
    a.setUInt16LE! i v = a.setUInt16LE i v h := dite_eq_left h

theorem getUInt16LE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 2) :
    a.getUInt16LE! i = 0 := by
  unfold getUInt16LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt16LE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt16}
    (h : a.size < i + 2) :
    a.setUInt16LE! i v = a := by
  unfold setUInt16LE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt16LE {a : ByteArray} {i : Nat} {v : UInt16} {h} :
    (a.setUInt16LE i v h).size = a.size := by
  simp [setUInt16LE]

@[simp] theorem size_setUInt16LE! {a : ByteArray} {i : Nat} {v : UInt16} :
    (a.setUInt16LE! i v).size = a.size := by
  unfold setUInt16LE!; split
  · exact size_setUInt16LE
  · rfl

@[simp] theorem getUInt16LE_setUInt16LE_self {a : ByteArray} {i : Nat} {v : UInt16} {h h'} :
    (a.setUInt16LE i v h).getUInt16LE i h' = v := by
  simp [getUInt16LE, setUInt16LE, getBitVecLE_setBitVecLE_self]

theorem getUInt16LE!_setUInt16LE!_self {a : ByteArray} {i : Nat} {v : UInt16}
    (h : i + 2 ≤ a.size) :
    (a.setUInt16LE! i v).getUInt16LE! i = v := by
  rw [setUInt16LE!_eq_setUInt16LE h, getUInt16LE!_eq_getUInt16LE (by simpa using h),
    getUInt16LE_setUInt16LE_self]

theorem getElem_setUInt16LE_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 2 ≤ j) :
    (a.setUInt16LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt16LE]; exact getElem_setBitVecLE_of_outside hd

theorem getElem!_setUInt16LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {j : Nat}
    (hd : j < i ∨ i + 2 ≤ j) : (a.setUInt16LE! i v)[j]! = a[j]! := by
  unfold setUInt16LE!; split
  · exact getElem!_setBitVecLE_of_outside hd
  · rfl

theorem getUInt16LE_setUInt16LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16} {h₁ h₂}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16LE i₁ v h₁).getUInt16LE i₂ h₂ = a.getUInt16LE i₂ (by simpa using h₂) := by
  simp only [getUInt16LE, setUInt16LE, getBitVecLE_setBitVecLE_of_disjoint hd]

theorem getUInt16LE!_setUInt16LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16LE! i₁ v).getUInt16LE! i₂ = a.getUInt16LE! i₂ := by
  by_cases h₁ : i₁ + 2 ≤ a.size
  · rw [setUInt16LE!_eq_setUInt16LE h₁]
    by_cases h₂ : i₂ + 2 ≤ a.size
    · rw [getUInt16LE!_eq_getUInt16LE (by simpa using h₂), getUInt16LE!_eq_getUInt16LE h₂,
        getUInt16LE_setUInt16LE_of_disjoint hd]
    · rw [getUInt16LE!_eq_zero_of_size_lt (by simp; omega),
        getUInt16LE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt16LE!_eq_self_of_size_lt (by omega)]

/-! ### `UInt16`, big-endian -/

@[simp] theorem ugetUInt16BE_eq_getUInt16BE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt16BE i h = a.getUInt16BE i.toNat h := by
  simp only [ugetUInt16BE, getUInt16BE]

@[simp] theorem usetUInt16BE_eq_setUInt16BE {a : ByteArray} {i : USize} {v : UInt16} {h} :
    a.usetUInt16BE i v h = a.setUInt16BE i.toNat v h := by
  simp only [usetUInt16BE, setUInt16BE]

theorem getUInt16BE!_eq_getUInt16BE {a : ByteArray} {i : Nat} (h : i + 2 ≤ a.size) :
    a.getUInt16BE! i = a.getUInt16BE i h := dite_eq_left h

theorem setUInt16BE!_eq_setUInt16BE {a : ByteArray} {i : Nat} {v : UInt16} (h : i + 2 ≤ a.size) :
    a.setUInt16BE! i v = a.setUInt16BE i v h := dite_eq_left h

theorem getUInt16BE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 2) :
    a.getUInt16BE! i = 0 := by
  unfold getUInt16BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt16BE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt16}
    (h : a.size < i + 2) :
    a.setUInt16BE! i v = a := by
  unfold setUInt16BE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt16BE {a : ByteArray} {i : Nat} {v : UInt16} {h} :
    (a.setUInt16BE i v h).size = a.size := by
  simp [setUInt16BE]

@[simp] theorem size_setUInt16BE! {a : ByteArray} {i : Nat} {v : UInt16} :
    (a.setUInt16BE! i v).size = a.size := by
  unfold setUInt16BE!; split
  · exact size_setUInt16BE
  · rfl

@[simp] theorem getUInt16BE_setUInt16BE_self {a : ByteArray} {i : Nat} {v : UInt16} {h h'} :
    (a.setUInt16BE i v h).getUInt16BE i h' = v := by
  simp [getUInt16BE, setUInt16BE, getBitVecBE_setBitVecBE_self]

theorem getUInt16BE!_setUInt16BE!_self {a : ByteArray} {i : Nat} {v : UInt16}
    (h : i + 2 ≤ a.size) :
    (a.setUInt16BE! i v).getUInt16BE! i = v := by
  rw [setUInt16BE!_eq_setUInt16BE h, getUInt16BE!_eq_getUInt16BE (by simpa using h),
    getUInt16BE_setUInt16BE_self]

theorem getElem_setUInt16BE_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 2 ≤ j) :
    (a.setUInt16BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt16BE]; exact getElem_setBitVecBE_of_outside hd

theorem getElem!_setUInt16BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {j : Nat}
    (hd : j < i ∨ i + 2 ≤ j) : (a.setUInt16BE! i v)[j]! = a[j]! := by
  unfold setUInt16BE!; split
  · exact getElem!_setBitVecBE_of_outside hd
  · rfl

theorem getUInt16BE_setUInt16BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16} {h₁ h₂}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16BE i₁ v h₁).getUInt16BE i₂ h₂ = a.getUInt16BE i₂ (by simpa using h₂) := by
  simp only [getUInt16BE, setUInt16BE, getBitVecBE_setBitVecBE_of_disjoint hd]

theorem getUInt16BE!_setUInt16BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16BE! i₁ v).getUInt16BE! i₂ = a.getUInt16BE! i₂ := by
  by_cases h₁ : i₁ + 2 ≤ a.size
  · rw [setUInt16BE!_eq_setUInt16BE h₁]
    by_cases h₂ : i₂ + 2 ≤ a.size
    · rw [getUInt16BE!_eq_getUInt16BE (by simpa using h₂), getUInt16BE!_eq_getUInt16BE h₂,
        getUInt16BE_setUInt16BE_of_disjoint hd]
    · rw [getUInt16BE!_eq_zero_of_size_lt (by simp; omega),
        getUInt16BE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt16BE!_eq_self_of_size_lt (by omega)]

/-! ### `UInt32`, little-endian -/

@[simp] theorem ugetUInt32LE_eq_getUInt32LE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt32LE i h = a.getUInt32LE i.toNat h := by
  simp only [ugetUInt32LE, getUInt32LE]

@[simp] theorem usetUInt32LE_eq_setUInt32LE {a : ByteArray} {i : USize} {v : UInt32} {h} :
    a.usetUInt32LE i v h = a.setUInt32LE i.toNat v h := by
  simp only [usetUInt32LE, setUInt32LE]

theorem getUInt32LE!_eq_getUInt32LE {a : ByteArray} {i : Nat} (h : i + 4 ≤ a.size) :
    a.getUInt32LE! i = a.getUInt32LE i h := dite_eq_left h

theorem setUInt32LE!_eq_setUInt32LE {a : ByteArray} {i : Nat} {v : UInt32} (h : i + 4 ≤ a.size) :
    a.setUInt32LE! i v = a.setUInt32LE i v h := dite_eq_left h

theorem getUInt32LE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 4) :
    a.getUInt32LE! i = 0 := by
  unfold getUInt32LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt32LE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt32}
    (h : a.size < i + 4) :
    a.setUInt32LE! i v = a := by
  unfold setUInt32LE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt32LE {a : ByteArray} {i : Nat} {v : UInt32} {h} :
    (a.setUInt32LE i v h).size = a.size := by
  simp [setUInt32LE]

@[simp] theorem size_setUInt32LE! {a : ByteArray} {i : Nat} {v : UInt32} :
    (a.setUInt32LE! i v).size = a.size := by
  unfold setUInt32LE!; split
  · exact size_setUInt32LE
  · rfl

@[simp] theorem getUInt32LE_setUInt32LE_self {a : ByteArray} {i : Nat} {v : UInt32} {h h'} :
    (a.setUInt32LE i v h).getUInt32LE i h' = v := by
  simp [getUInt32LE, setUInt32LE, getBitVecLE_setBitVecLE_self]

theorem getUInt32LE!_setUInt32LE!_self {a : ByteArray} {i : Nat} {v : UInt32}
    (h : i + 4 ≤ a.size) :
    (a.setUInt32LE! i v).getUInt32LE! i = v := by
  rw [setUInt32LE!_eq_setUInt32LE h, getUInt32LE!_eq_getUInt32LE (by simpa using h),
    getUInt32LE_setUInt32LE_self]

theorem getElem_setUInt32LE_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 4 ≤ j) :
    (a.setUInt32LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt32LE]; exact getElem_setBitVecLE_of_outside hd

theorem getElem!_setUInt32LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {j : Nat}
    (hd : j < i ∨ i + 4 ≤ j) : (a.setUInt32LE! i v)[j]! = a[j]! := by
  unfold setUInt32LE!; split
  · exact getElem!_setBitVecLE_of_outside hd
  · rfl

theorem getUInt32LE_setUInt32LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32} {h₁ h₂}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32LE i₁ v h₁).getUInt32LE i₂ h₂ = a.getUInt32LE i₂ (by simpa using h₂) := by
  simp only [getUInt32LE, setUInt32LE, getBitVecLE_setBitVecLE_of_disjoint hd]

theorem getUInt32LE!_setUInt32LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32LE! i₁ v).getUInt32LE! i₂ = a.getUInt32LE! i₂ := by
  by_cases h₁ : i₁ + 4 ≤ a.size
  · rw [setUInt32LE!_eq_setUInt32LE h₁]
    by_cases h₂ : i₂ + 4 ≤ a.size
    · rw [getUInt32LE!_eq_getUInt32LE (by simpa using h₂), getUInt32LE!_eq_getUInt32LE h₂,
        getUInt32LE_setUInt32LE_of_disjoint hd]
    · rw [getUInt32LE!_eq_zero_of_size_lt (by simp; omega),
        getUInt32LE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt32LE!_eq_self_of_size_lt (by omega)]

/-! ### `UInt32`, big-endian -/

@[simp] theorem ugetUInt32BE_eq_getUInt32BE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt32BE i h = a.getUInt32BE i.toNat h := by
  simp only [ugetUInt32BE, getUInt32BE]

@[simp] theorem usetUInt32BE_eq_setUInt32BE {a : ByteArray} {i : USize} {v : UInt32} {h} :
    a.usetUInt32BE i v h = a.setUInt32BE i.toNat v h := by
  simp only [usetUInt32BE, setUInt32BE]

theorem getUInt32BE!_eq_getUInt32BE {a : ByteArray} {i : Nat} (h : i + 4 ≤ a.size) :
    a.getUInt32BE! i = a.getUInt32BE i h := dite_eq_left h

theorem setUInt32BE!_eq_setUInt32BE {a : ByteArray} {i : Nat} {v : UInt32} (h : i + 4 ≤ a.size) :
    a.setUInt32BE! i v = a.setUInt32BE i v h := dite_eq_left h

theorem getUInt32BE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 4) :
    a.getUInt32BE! i = 0 := by
  unfold getUInt32BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt32BE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt32}
    (h : a.size < i + 4) :
    a.setUInt32BE! i v = a := by
  unfold setUInt32BE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt32BE {a : ByteArray} {i : Nat} {v : UInt32} {h} :
    (a.setUInt32BE i v h).size = a.size := by
  simp [setUInt32BE]

@[simp] theorem size_setUInt32BE! {a : ByteArray} {i : Nat} {v : UInt32} :
    (a.setUInt32BE! i v).size = a.size := by
  unfold setUInt32BE!; split
  · exact size_setUInt32BE
  · rfl

@[simp] theorem getUInt32BE_setUInt32BE_self {a : ByteArray} {i : Nat} {v : UInt32} {h h'} :
    (a.setUInt32BE i v h).getUInt32BE i h' = v := by
  simp [getUInt32BE, setUInt32BE, getBitVecBE_setBitVecBE_self]

theorem getUInt32BE!_setUInt32BE!_self {a : ByteArray} {i : Nat} {v : UInt32}
    (h : i + 4 ≤ a.size) :
    (a.setUInt32BE! i v).getUInt32BE! i = v := by
  rw [setUInt32BE!_eq_setUInt32BE h, getUInt32BE!_eq_getUInt32BE (by simpa using h),
    getUInt32BE_setUInt32BE_self]

theorem getElem_setUInt32BE_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 4 ≤ j) :
    (a.setUInt32BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt32BE]; exact getElem_setBitVecBE_of_outside hd

theorem getElem!_setUInt32BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {j : Nat}
    (hd : j < i ∨ i + 4 ≤ j) : (a.setUInt32BE! i v)[j]! = a[j]! := by
  unfold setUInt32BE!; split
  · exact getElem!_setBitVecBE_of_outside hd
  · rfl

theorem getUInt32BE_setUInt32BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32} {h₁ h₂}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32BE i₁ v h₁).getUInt32BE i₂ h₂ = a.getUInt32BE i₂ (by simpa using h₂) := by
  simp only [getUInt32BE, setUInt32BE, getBitVecBE_setBitVecBE_of_disjoint hd]

theorem getUInt32BE!_setUInt32BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32BE! i₁ v).getUInt32BE! i₂ = a.getUInt32BE! i₂ := by
  by_cases h₁ : i₁ + 4 ≤ a.size
  · rw [setUInt32BE!_eq_setUInt32BE h₁]
    by_cases h₂ : i₂ + 4 ≤ a.size
    · rw [getUInt32BE!_eq_getUInt32BE (by simpa using h₂), getUInt32BE!_eq_getUInt32BE h₂,
        getUInt32BE_setUInt32BE_of_disjoint hd]
    · rw [getUInt32BE!_eq_zero_of_size_lt (by simp; omega),
        getUInt32BE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt32BE!_eq_self_of_size_lt (by omega)]

/-! ### `UInt64`, little-endian -/

@[simp] theorem ugetUInt64LE_eq_getUInt64LE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt64LE i h = a.getUInt64LE i.toNat h := by
  simp only [ugetUInt64LE, getUInt64LE]

@[simp] theorem usetUInt64LE_eq_setUInt64LE {a : ByteArray} {i : USize} {v : UInt64} {h} :
    a.usetUInt64LE i v h = a.setUInt64LE i.toNat v h := by
  simp only [usetUInt64LE, setUInt64LE]

theorem getUInt64LE!_eq_getUInt64LE {a : ByteArray} {i : Nat} (h : i + 8 ≤ a.size) :
    a.getUInt64LE! i = a.getUInt64LE i h := dite_eq_left h

theorem setUInt64LE!_eq_setUInt64LE {a : ByteArray} {i : Nat} {v : UInt64} (h : i + 8 ≤ a.size) :
    a.setUInt64LE! i v = a.setUInt64LE i v h := dite_eq_left h

theorem getUInt64LE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 8) :
    a.getUInt64LE! i = 0 := by
  unfold getUInt64LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt64LE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt64}
    (h : a.size < i + 8) :
    a.setUInt64LE! i v = a := by
  unfold setUInt64LE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt64LE {a : ByteArray} {i : Nat} {v : UInt64} {h} :
    (a.setUInt64LE i v h).size = a.size := by
  simp [setUInt64LE]

@[simp] theorem size_setUInt64LE! {a : ByteArray} {i : Nat} {v : UInt64} :
    (a.setUInt64LE! i v).size = a.size := by
  unfold setUInt64LE!; split
  · exact size_setUInt64LE
  · rfl

@[simp] theorem getUInt64LE_setUInt64LE_self {a : ByteArray} {i : Nat} {v : UInt64} {h h'} :
    (a.setUInt64LE i v h).getUInt64LE i h' = v := by
  simp [getUInt64LE, setUInt64LE, getBitVecLE_setBitVecLE_self]

theorem getUInt64LE!_setUInt64LE!_self {a : ByteArray} {i : Nat} {v : UInt64}
    (h : i + 8 ≤ a.size) :
    (a.setUInt64LE! i v).getUInt64LE! i = v := by
  rw [setUInt64LE!_eq_setUInt64LE h, getUInt64LE!_eq_getUInt64LE (by simpa using h),
    getUInt64LE_setUInt64LE_self]

theorem getElem_setUInt64LE_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 8 ≤ j) :
    (a.setUInt64LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt64LE]; exact getElem_setBitVecLE_of_outside hd

theorem getElem!_setUInt64LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {j : Nat}
    (hd : j < i ∨ i + 8 ≤ j) : (a.setUInt64LE! i v)[j]! = a[j]! := by
  unfold setUInt64LE!; split
  · exact getElem!_setBitVecLE_of_outside hd
  · rfl

theorem getUInt64LE_setUInt64LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64} {h₁ h₂}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64LE i₁ v h₁).getUInt64LE i₂ h₂ = a.getUInt64LE i₂ (by simpa using h₂) := by
  simp only [getUInt64LE, setUInt64LE, getBitVecLE_setBitVecLE_of_disjoint hd]

theorem getUInt64LE!_setUInt64LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64LE! i₁ v).getUInt64LE! i₂ = a.getUInt64LE! i₂ := by
  by_cases h₁ : i₁ + 8 ≤ a.size
  · rw [setUInt64LE!_eq_setUInt64LE h₁]
    by_cases h₂ : i₂ + 8 ≤ a.size
    · rw [getUInt64LE!_eq_getUInt64LE (by simpa using h₂), getUInt64LE!_eq_getUInt64LE h₂,
        getUInt64LE_setUInt64LE_of_disjoint hd]
    · rw [getUInt64LE!_eq_zero_of_size_lt (by simp; omega),
        getUInt64LE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt64LE!_eq_self_of_size_lt (by omega)]

/-! ### `UInt64`, big-endian -/

@[simp] theorem ugetUInt64BE_eq_getUInt64BE {a : ByteArray} {i : USize} {h} :
    a.ugetUInt64BE i h = a.getUInt64BE i.toNat h := by
  simp only [ugetUInt64BE, getUInt64BE]

@[simp] theorem usetUInt64BE_eq_setUInt64BE {a : ByteArray} {i : USize} {v : UInt64} {h} :
    a.usetUInt64BE i v h = a.setUInt64BE i.toNat v h := by
  simp only [usetUInt64BE, setUInt64BE]

theorem getUInt64BE!_eq_getUInt64BE {a : ByteArray} {i : Nat} (h : i + 8 ≤ a.size) :
    a.getUInt64BE! i = a.getUInt64BE i h := dite_eq_left h

theorem setUInt64BE!_eq_setUInt64BE {a : ByteArray} {i : Nat} {v : UInt64} (h : i + 8 ≤ a.size) :
    a.setUInt64BE! i v = a.setUInt64BE i v h := dite_eq_left h

theorem getUInt64BE!_eq_zero_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 8) :
    a.getUInt64BE! i = 0 := by
  unfold getUInt64BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt64BE!_eq_self_of_size_lt {a : ByteArray} {i : Nat} {v : UInt64}
    (h : a.size < i + 8) :
    a.setUInt64BE! i v = a := by
  unfold setUInt64BE!; rw [dite_eq_right (by omega)]; rfl

@[simp] theorem size_setUInt64BE {a : ByteArray} {i : Nat} {v : UInt64} {h} :
    (a.setUInt64BE i v h).size = a.size := by
  simp [setUInt64BE]

@[simp] theorem size_setUInt64BE! {a : ByteArray} {i : Nat} {v : UInt64} :
    (a.setUInt64BE! i v).size = a.size := by
  unfold setUInt64BE!; split
  · exact size_setUInt64BE
  · rfl

@[simp] theorem getUInt64BE_setUInt64BE_self {a : ByteArray} {i : Nat} {v : UInt64} {h h'} :
    (a.setUInt64BE i v h).getUInt64BE i h' = v := by
  simp [getUInt64BE, setUInt64BE, getBitVecBE_setBitVecBE_self]

theorem getUInt64BE!_setUInt64BE!_self {a : ByteArray} {i : Nat} {v : UInt64}
    (h : i + 8 ≤ a.size) :
    (a.setUInt64BE! i v).getUInt64BE! i = v := by
  rw [setUInt64BE!_eq_setUInt64BE h, getUInt64BE!_eq_getUInt64BE (by simpa using h),
    getUInt64BE_setUInt64BE_self]

theorem getElem_setUInt64BE_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 8 ≤ j) :
    (a.setUInt64BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  simp only [setUInt64BE]; exact getElem_setBitVecBE_of_outside hd

theorem getElem!_setUInt64BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {j : Nat}
    (hd : j < i ∨ i + 8 ≤ j) : (a.setUInt64BE! i v)[j]! = a[j]! := by
  unfold setUInt64BE!; split
  · exact getElem!_setBitVecBE_of_outside hd
  · rfl

theorem getUInt64BE_setUInt64BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64} {h₁ h₂}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64BE i₁ v h₁).getUInt64BE i₂ h₂ = a.getUInt64BE i₂ (by simpa using h₂) := by
  simp only [getUInt64BE, setUInt64BE, getBitVecBE_setBitVecBE_of_disjoint hd]

theorem getUInt64BE!_setUInt64BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64BE! i₁ v).getUInt64BE! i₂ = a.getUInt64BE! i₂ := by
  by_cases h₁ : i₁ + 8 ≤ a.size
  · rw [setUInt64BE!_eq_setUInt64BE h₁]
    by_cases h₂ : i₂ + 8 ≤ a.size
    · rw [getUInt64BE!_eq_getUInt64BE (by simpa using h₂), getUInt64BE!_eq_getUInt64BE h₂,
        getUInt64BE_setUInt64BE_of_disjoint hd]
    · rw [getUInt64BE!_eq_zero_of_size_lt (by simp; omega),
        getUInt64BE!_eq_zero_of_size_lt (by omega)]
  · rw [setUInt64BE!_eq_self_of_size_lt (by omega)]

end ByteArray
