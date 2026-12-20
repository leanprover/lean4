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
import Init.Data.UInt
import Init.Data.BitVec
import Init.Omega

/-!
# Lemmas about the wide fixed-width accessors of `ByteArray`

The `USize`-indexed accessors `ugetUIntWE`/`usetUIntWE` are rewritten by `simp` to the `Nat`-indexed
`getUIntWE`/`setUIntWE`, about which the lemmas are stated, and the panicking `getUIntWE!`/`setUIntWE!`
agree with these in bounds. A store changes exactly the bytes of its own window, so a load reads back
the stored value, and loads and byte reads outside the window are unaffected.
-/

public section

namespace ByteArray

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

theorem getUInt16LE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 2) : a.getUInt16LE! i = 0 := by
  unfold getUInt16LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt16LE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt16} (h : a.size < i + 2) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt16LE, setUInt16LE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt16.toBitVec_toUInt8, UInt8.toBitVec_toUInt16, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt16LE!_setUInt16LE!_self {a : ByteArray} {i : Nat} {v : UInt16} (h : i + 2 ≤ a.size) :
    (a.setUInt16LE! i v).getUInt16LE! i = v := by
  rw [setUInt16LE!_eq_setUInt16LE h, getUInt16LE!_eq_getUInt16LE (by simpa using h), getUInt16LE_setUInt16LE_self]

theorem getElem_setUInt16LE_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 2 ≤ j) :
    (a.setUInt16LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt16LE, getElem_set!_ne]

theorem getElem!_setUInt16LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {j : Nat}
    (hd : j < i ∨ i + 2 ≤ j) : (a.setUInt16LE! i v)[j]! = a[j]! := by
  unfold setUInt16LE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt16LE, getElem!_set!_ne]
  · rfl

theorem getUInt16LE_setUInt16LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16} {h₁ h₂}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16LE i₁ v h₁).getUInt16LE i₂ h₂ = a.getUInt16LE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt16LE, getElem_setUInt16LE_of_outside]

theorem getUInt16LE!_setUInt16LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16LE! i₁ v).getUInt16LE! i₂ = a.getUInt16LE! i₂ := by
  by_cases h₁ : i₁ + 2 ≤ a.size
  · rw [setUInt16LE!_eq_setUInt16LE h₁]
    by_cases h₂ : i₂ + 2 ≤ a.size
    · rw [getUInt16LE!_eq_getUInt16LE (by simpa using h₂), getUInt16LE!_eq_getUInt16LE h₂, getUInt16LE_setUInt16LE_of_disjoint hd]
    · rw [getUInt16LE!_of_size_lt (by simp; omega), getUInt16LE!_of_size_lt (by omega)]
  · rw [setUInt16LE!_of_size_lt (by omega)]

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

theorem getUInt16BE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 2) : a.getUInt16BE! i = 0 := by
  unfold getUInt16BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt16BE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt16} (h : a.size < i + 2) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt16BE, setUInt16BE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt16.toBitVec_toUInt8, UInt8.toBitVec_toUInt16, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt16BE!_setUInt16BE!_self {a : ByteArray} {i : Nat} {v : UInt16} (h : i + 2 ≤ a.size) :
    (a.setUInt16BE! i v).getUInt16BE! i = v := by
  rw [setUInt16BE!_eq_setUInt16BE h, getUInt16BE!_eq_getUInt16BE (by simpa using h), getUInt16BE_setUInt16BE_self]

theorem getElem_setUInt16BE_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 2 ≤ j) :
    (a.setUInt16BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt16BE, getElem_set!_ne]

theorem getElem!_setUInt16BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt16} {j : Nat}
    (hd : j < i ∨ i + 2 ≤ j) : (a.setUInt16BE! i v)[j]! = a[j]! := by
  unfold setUInt16BE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt16BE, getElem!_set!_ne]
  · rfl

theorem getUInt16BE_setUInt16BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16} {h₁ h₂}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16BE i₁ v h₁).getUInt16BE i₂ h₂ = a.getUInt16BE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt16BE, getElem_setUInt16BE_of_outside]

theorem getUInt16BE!_setUInt16BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt16}
    (hd : i₂ + 2 ≤ i₁ ∨ i₁ + 2 ≤ i₂) :
    (a.setUInt16BE! i₁ v).getUInt16BE! i₂ = a.getUInt16BE! i₂ := by
  by_cases h₁ : i₁ + 2 ≤ a.size
  · rw [setUInt16BE!_eq_setUInt16BE h₁]
    by_cases h₂ : i₂ + 2 ≤ a.size
    · rw [getUInt16BE!_eq_getUInt16BE (by simpa using h₂), getUInt16BE!_eq_getUInt16BE h₂, getUInt16BE_setUInt16BE_of_disjoint hd]
    · rw [getUInt16BE!_of_size_lt (by simp; omega), getUInt16BE!_of_size_lt (by omega)]
  · rw [setUInt16BE!_of_size_lt (by omega)]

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

theorem getUInt32LE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 4) : a.getUInt32LE! i = 0 := by
  unfold getUInt32LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt32LE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt32} (h : a.size < i + 4) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt32LE, setUInt32LE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;> by_cases h1 : j < 16 <;> by_cases h2 : j < 24 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt32LE!_setUInt32LE!_self {a : ByteArray} {i : Nat} {v : UInt32} (h : i + 4 ≤ a.size) :
    (a.setUInt32LE! i v).getUInt32LE! i = v := by
  rw [setUInt32LE!_eq_setUInt32LE h, getUInt32LE!_eq_getUInt32LE (by simpa using h), getUInt32LE_setUInt32LE_self]

theorem getElem_setUInt32LE_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 4 ≤ j) :
    (a.setUInt32LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt32LE, getElem_set!_ne]

theorem getElem!_setUInt32LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {j : Nat}
    (hd : j < i ∨ i + 4 ≤ j) : (a.setUInt32LE! i v)[j]! = a[j]! := by
  unfold setUInt32LE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt32LE, getElem!_set!_ne]
  · rfl

theorem getUInt32LE_setUInt32LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32} {h₁ h₂}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32LE i₁ v h₁).getUInt32LE i₂ h₂ = a.getUInt32LE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt32LE, getElem_setUInt32LE_of_outside]

theorem getUInt32LE!_setUInt32LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32LE! i₁ v).getUInt32LE! i₂ = a.getUInt32LE! i₂ := by
  by_cases h₁ : i₁ + 4 ≤ a.size
  · rw [setUInt32LE!_eq_setUInt32LE h₁]
    by_cases h₂ : i₂ + 4 ≤ a.size
    · rw [getUInt32LE!_eq_getUInt32LE (by simpa using h₂), getUInt32LE!_eq_getUInt32LE h₂, getUInt32LE_setUInt32LE_of_disjoint hd]
    · rw [getUInt32LE!_of_size_lt (by simp; omega), getUInt32LE!_of_size_lt (by omega)]
  · rw [setUInt32LE!_of_size_lt (by omega)]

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

theorem getUInt32BE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 4) : a.getUInt32BE! i = 0 := by
  unfold getUInt32BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt32BE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt32} (h : a.size < i + 4) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt32BE, setUInt32BE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;> by_cases h1 : j < 16 <;> by_cases h2 : j < 24 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt32BE!_setUInt32BE!_self {a : ByteArray} {i : Nat} {v : UInt32} (h : i + 4 ≤ a.size) :
    (a.setUInt32BE! i v).getUInt32BE! i = v := by
  rw [setUInt32BE!_eq_setUInt32BE h, getUInt32BE!_eq_getUInt32BE (by simpa using h), getUInt32BE_setUInt32BE_self]

theorem getElem_setUInt32BE_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 4 ≤ j) :
    (a.setUInt32BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt32BE, getElem_set!_ne]

theorem getElem!_setUInt32BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt32} {j : Nat}
    (hd : j < i ∨ i + 4 ≤ j) : (a.setUInt32BE! i v)[j]! = a[j]! := by
  unfold setUInt32BE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt32BE, getElem!_set!_ne]
  · rfl

theorem getUInt32BE_setUInt32BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32} {h₁ h₂}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32BE i₁ v h₁).getUInt32BE i₂ h₂ = a.getUInt32BE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt32BE, getElem_setUInt32BE_of_outside]

theorem getUInt32BE!_setUInt32BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt32}
    (hd : i₂ + 4 ≤ i₁ ∨ i₁ + 4 ≤ i₂) :
    (a.setUInt32BE! i₁ v).getUInt32BE! i₂ = a.getUInt32BE! i₂ := by
  by_cases h₁ : i₁ + 4 ≤ a.size
  · rw [setUInt32BE!_eq_setUInt32BE h₁]
    by_cases h₂ : i₂ + 4 ≤ a.size
    · rw [getUInt32BE!_eq_getUInt32BE (by simpa using h₂), getUInt32BE!_eq_getUInt32BE h₂, getUInt32BE_setUInt32BE_of_disjoint hd]
    · rw [getUInt32BE!_of_size_lt (by simp; omega), getUInt32BE!_of_size_lt (by omega)]
  · rw [setUInt32BE!_of_size_lt (by omega)]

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

theorem getUInt64LE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 8) : a.getUInt64LE! i = 0 := by
  unfold getUInt64LE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt64LE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt64} (h : a.size < i + 8) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt64LE, setUInt64LE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;> by_cases h1 : j < 16 <;> by_cases h2 : j < 24 <;> by_cases h3 : j < 32 <;> by_cases h4 : j < 40 <;> by_cases h5 : j < 48 <;> by_cases h6 : j < 56 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt64LE!_setUInt64LE!_self {a : ByteArray} {i : Nat} {v : UInt64} (h : i + 8 ≤ a.size) :
    (a.setUInt64LE! i v).getUInt64LE! i = v := by
  rw [setUInt64LE!_eq_setUInt64LE h, getUInt64LE!_eq_getUInt64LE (by simpa using h), getUInt64LE_setUInt64LE_self]

theorem getElem_setUInt64LE_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 8 ≤ j) :
    (a.setUInt64LE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt64LE, getElem_set!_ne]

theorem getElem!_setUInt64LE!_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {j : Nat}
    (hd : j < i ∨ i + 8 ≤ j) : (a.setUInt64LE! i v)[j]! = a[j]! := by
  unfold setUInt64LE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt64LE, getElem!_set!_ne]
  · rfl

theorem getUInt64LE_setUInt64LE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64} {h₁ h₂}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64LE i₁ v h₁).getUInt64LE i₂ h₂ = a.getUInt64LE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt64LE, getElem_setUInt64LE_of_outside]

theorem getUInt64LE!_setUInt64LE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64LE! i₁ v).getUInt64LE! i₂ = a.getUInt64LE! i₂ := by
  by_cases h₁ : i₁ + 8 ≤ a.size
  · rw [setUInt64LE!_eq_setUInt64LE h₁]
    by_cases h₂ : i₂ + 8 ≤ a.size
    · rw [getUInt64LE!_eq_getUInt64LE (by simpa using h₂), getUInt64LE!_eq_getUInt64LE h₂, getUInt64LE_setUInt64LE_of_disjoint hd]
    · rw [getUInt64LE!_of_size_lt (by simp; omega), getUInt64LE!_of_size_lt (by omega)]
  · rw [setUInt64LE!_of_size_lt (by omega)]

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

theorem getUInt64BE!_of_size_lt {a : ByteArray} {i : Nat} (h : a.size < i + 8) : a.getUInt64BE! i = 0 := by
  unfold getUInt64BE!; rw [dite_eq_right (by omega)]; rfl

theorem setUInt64BE!_of_size_lt {a : ByteArray} {i : Nat} {v : UInt64} (h : a.size < i + 8) :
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
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only
    [getUInt64BE, setUInt64BE, Nat.add_zero, getElem_set!_self, getElem_set!_ne]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.toNat_umod]
  by_cases h0 : j < 8 <;> by_cases h1 : j < 16 <;> by_cases h2 : j < 24 <;> by_cases h3 : j < 32 <;> by_cases h4 : j < 40 <;> by_cases h5 : j < 48 <;> by_cases h6 : j < 56 <;>
    first | omega | (cases hb : v.toBitVec[j] <;> simp_all <;> omega)

theorem getUInt64BE!_setUInt64BE!_self {a : ByteArray} {i : Nat} {v : UInt64} (h : i + 8 ≤ a.size) :
    (a.setUInt64BE! i v).getUInt64BE! i = v := by
  rw [setUInt64BE!_eq_setUInt64BE h, getUInt64BE!_eq_getUInt64BE (by simpa using h), getUInt64BE_setUInt64BE_self]

theorem getElem_setUInt64BE_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {h} {j : Nat} {hj}
    (hd : j < i ∨ i + 8 ≤ j) :
    (a.setUInt64BE i v h)[j]'hj = a[j]'(by simpa using hj) := by
  have : j < a.size := by simpa using hj
  simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt64BE, getElem_set!_ne]

theorem getElem!_setUInt64BE!_of_outside {a : ByteArray} {i : Nat} {v : UInt64} {j : Nat}
    (hd : j < i ∨ i + 8 ≤ j) : (a.setUInt64BE! i v)[j]! = a[j]! := by
  unfold setUInt64BE!; split
  · simp (disch := (first | omega | (simp only [size_set!]; omega))) only [setUInt64BE, getElem!_set!_ne]
  · rfl

theorem getUInt64BE_setUInt64BE_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64} {h₁ h₂}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64BE i₁ v h₁).getUInt64BE i₂ h₂ = a.getUInt64BE i₂ (by simpa using h₂) := by
  simp (disch := omega) only [getUInt64BE, getElem_setUInt64BE_of_outside]

theorem getUInt64BE!_setUInt64BE!_of_disjoint {a : ByteArray} {i₁ i₂ : Nat} {v : UInt64}
    (hd : i₂ + 8 ≤ i₁ ∨ i₁ + 8 ≤ i₂) :
    (a.setUInt64BE! i₁ v).getUInt64BE! i₂ = a.getUInt64BE! i₂ := by
  by_cases h₁ : i₁ + 8 ≤ a.size
  · rw [setUInt64BE!_eq_setUInt64BE h₁]
    by_cases h₂ : i₂ + 8 ≤ a.size
    · rw [getUInt64BE!_eq_getUInt64BE (by simpa using h₂), getUInt64BE!_eq_getUInt64BE h₂, getUInt64BE_setUInt64BE_of_disjoint hd]
    · rw [getUInt64BE!_of_size_lt (by simp; omega), getUInt64BE!_of_size_lt (by omega)]
  · rw [setUInt64BE!_of_size_lt (by omega)]

end ByteArray
