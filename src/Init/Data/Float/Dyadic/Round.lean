/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Float.Dyadic.Basic
import all Init.Data.Float.Dyadic.Unpacked
import all Init.Data.Float.Dyadic.Basic
import all Init.Data.Float.Dyadic.UnpackedRound
import Init.Data.Dyadic.Instances
public import Init.Data.Dyadic.Lemmas
import Init.ByCases
import Init.Data.Int.Compare
import Init.Data.Int.OfNat
import Init.Data.Nat.Compare
import Init.Data.Nat.Mod
import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# Rounding a dyadic number to a `Float` or `Float32`

`Dyadic.toFloat` and `Dyadic.toFloat32` round a dyadic rational to the nearest `Float` or
`Float32`, with ties to even (IEEE 754 `roundTiesToEven`), overflowing to an infinity. They are
defined with core's `round` from `Float.Model`, the rounding that the model of the arithmetic
operations uses.

The rounding is characterized by the finite floats around it:
* it is never `NaN`, and it is finite exactly below the overflow threshold
  (`Dyadic.isFinite_toFloat_iff`), above which it is `Float.inf` or `-Float.inf`;
* it is monotone (`Dyadic.toFloat_le_toFloat`);
* it is exact on the values of finite floats (`Dyadic.toFloat_of_toDyadic?_eq_some`);
* it is at least as near as any finite float (`Dyadic.abs_sub_toFloat_le`), and on a
  tie the encoding of the result is even (`Dyadic.toBits_toFloat_mod_two`).
-/

set_option linter.missingDocs true

@[expose] public section

open Float.Model


namespace Float

/-- A float whose model unpacks like the packing of `f` is the float packed from `f`. -/
private theorem ofModel_pack_eq {f : UnpackedFloat} {x : Float}
    (h : UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 f) = x.toModel.unpack) :
    Float.ofModel (Float.Model.pack f) = x := by
  rcases x with ⟨⟨⟨b⟩, hb⟩⟩
  have e : UnpackedFloat.pack .binary64 f = b := by
    rw [← UnpackedFloat.pack_unpack (UnpackedFloat.valid_pack (f := f)), h]
    exact UnpackedFloat.pack_unpack hb
  simp only [Float.Model.pack, e]

/-- The overflow threshold of `Float` is `2 ^ 1024 - 2 ^ 970`. -/
private theorem overflowThreshold_binary64 :
    UnpackedFloat.overflowThreshold .binary64 = 2 ^ 1024 - 2 ^ 970 := by
  rw [UnpackedFloat.overflowThreshold,
      show 1 - Format.binary64.maxExponent = -(970 : Nat) by decide]
  exact Dyadic.ofIntWithPrec_two_pow_sub_one 54 970

end Float

namespace Dyadic

/--
Rounds a dyadic rational number to the nearest `Float`, with ties going to the float whose
encoding is even (IEEE 754 `roundTiesToEven`). Numbers whose absolute value is at least
`2 ^ 1024 - 2 ^ 970` round to `Float.inf` or `-Float.inf`. Zero rounds to positive zero, and a
negative number that rounds to zero gives `-0`.
-/
def toFloat (x : Dyadic) : Float :=
  .ofModel (.pack (match x with
    | .zero => .zero .positive
    | .ofOdd n k _ => .normalize .binary64 n (-k) .positive))

private theorem toFloat_eq_ofModel (x : Dyadic) :
    x.toFloat = .ofModel (.pack (UnpackedFloat.ofDyadic .binary64 x)) := by
  cases x <;> rfl

/-- The model of `x.toFloat`, unpacked. -/
private theorem toModel_unpack_toFloat (x : Dyadic) :
    x.toFloat.toModel.unpack =
      UnpackedFloat.unpack .binary64
          (UnpackedFloat.pack .binary64 (UnpackedFloat.ofDyadic .binary64 x)) :=
  rfl

/-- Rounding never produces `NaN`. -/
@[simp] theorem isNaN_toFloat (x : Dyadic) : x.toFloat.isNaN = false :=
  UnpackedFloat.isNaN_unpack_pack_ofDyadic x

/-- `x` rounds to a finite float exactly if `|x| < 2 ^ 1024 - 2 ^ 970`, that is, below the
midpoint of the largest finite float and `2 ^ 1024`. -/
theorem isFinite_toFloat_iff (x : Dyadic) :
    x.toFloat.isFinite = true ↔ x.abs < 2 ^ 1024 - 2 ^ 970 := by
  rw [← Float.overflowThreshold_binary64]
  exact UnpackedFloat.isFinite_unpack_pack_ofDyadic_iff x

/-- Large positive numbers round to `Float.inf`. -/
theorem toFloat_eq_inf {x : Dyadic} (h : 2 ^ 1024 - 2 ^ 970 ≤ x) : x.toFloat = Float.inf := by
  rw [← Float.overflowThreshold_binary64] at h
  rw [toFloat_eq_ofModel x]
  apply Float.ofModel_pack_eq
  rw [UnpackedFloat.unpack_pack_ofDyadic_of_le x h]
  exact UnpackedFloat.unpack_pack_infinity.symm

/-- Large negative numbers round to `-Float.inf`. -/
theorem toFloat_eq_neg_inf {x : Dyadic} (h : x ≤ -(2 ^ 1024 - 2 ^ 970)) :
    x.toFloat = -Float.inf := by
  rw [← Float.overflowThreshold_binary64] at h
  rw [toFloat_eq_ofModel x]
  apply Float.ofModel_pack_eq
  rw [UnpackedFloat.unpack_pack_ofDyadic_of_le_neg x h]
  change _ = UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
    (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 (.infinity .positive))).neg)
  simp [UnpackedFloat.neg]
  rfl

/-- Rounding is monotone. -/
theorem toFloat_le_toFloat {x y : Dyadic} (h : x ≤ y) : x.toFloat ≤ y.toFloat := by
  change decide (x.toFloat.toModel.unpack.le y.toFloat.toModel.unpack = true) = true
  rw [decide_eq_true_eq]
  exact UnpackedFloat.le_unpack_pack_ofDyadic h

/-- Rounding the value of a finite float other than zero gives back that float. -/
theorem toFloat_of_toDyadic?_eq_some {x : Float} {a : Dyadic} (h : x.toDyadic? = some a)
    (h0 : a ≠ 0) : a.toFloat = x := by
  rw [toFloat_eq_ofModel a]
  apply Float.ofModel_pack_eq
  rw [UnpackedFloat.ofDyadic_of_toDyadic?_eq_some x.isValid_toModel_unpack h h0,
    UnpackedFloat.unpack_pack_of_isValid x.isValid_toModel_unpack]

/-- Rounding the value of a finite float gives a float with the same value. -/
theorem toDyadic?_toFloat_of_toDyadic?_eq_some {x : Float} {a : Dyadic}
    (h : x.toDyadic? = some a) : a.toFloat.toDyadic? = some a :=
  UnpackedFloat.toDyadic?_unpack_pack_ofDyadic x.isValid_toModel_unpack h

/-- The rounding of `x` is at least as near to `x` as any finite float. -/
theorem abs_sub_toFloat_le {x r : Dyadic} (hr : x.toFloat.toDyadic? = some r)
    {y : Float} {a : Dyadic} (ha : y.toDyadic? = some a) : (x - r).abs ≤ (x - a).abs :=
  (UnpackedFloat.near_ofDyadic x hr y.isValid_toModel_unpack
    (Float.isFinite_of_toDyadic?_eq_some ha) ha).1

/-- Ties go to even: if another finite float is as near to `x` as its rounding, then the
encoding of the rounding is even. -/
theorem toBits_toFloat_mod_two {x r : Dyadic} (hr : x.toFloat.toDyadic? = some r)
    {y : Float} {a : Dyadic} (ha : y.toDyadic? = some a) (heq : (x - r).abs = (x - a).abs)
    (hne : a ≠ r) : x.toFloat.toBits.toNat % 2 = 0 :=
  (UnpackedFloat.near_ofDyadic x hr y.isValid_toModel_unpack
    (Float.isFinite_of_toDyadic?_eq_some ha)
    ha).2 heq hne

/-- Rounding commutes with negation, except at zero (which rounds to `+0`). -/
theorem toFloat_neg {x : Dyadic} (h : x ≠ 0) : (-x).toFloat = -x.toFloat := by
  rw [toFloat_eq_ofModel (-x)]
  apply Float.ofModel_pack_eq
  change _ = UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
    (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.ofDyadic .binary64 x))).neg)
  rw [← UnpackedFloat.unpack_pack_ofDyadic_neg h, UnpackedFloat.unpack_pack_of_isValid
    (UnpackedFloat.unpack_isValid _ _)]

end Dyadic


namespace Float32

/-- A float whose model unpacks like the packing of `f` is the float packed from `f`. -/
private theorem ofModel_pack_eq {f : UnpackedFloat} {x : Float32}
    (h : UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 f) = x.toModel.unpack) :
    Float32.ofModel (Float32.Model.pack f) = x := by
  rcases x with ⟨⟨⟨b⟩, hb⟩⟩
  have e : UnpackedFloat.pack .binary32 f = b := by
    rw [← UnpackedFloat.pack_unpack (UnpackedFloat.valid_pack (f := f)), h]
    exact UnpackedFloat.pack_unpack hb
  simp only [Float32.Model.pack, e]

/-- The overflow threshold of `Float32` is `2 ^ 128 - 2 ^ 103`. -/
private theorem overflowThreshold_binary32 :
    UnpackedFloat.overflowThreshold .binary32 = 2 ^ 128 - 2 ^ 103 := by
  rw [UnpackedFloat.overflowThreshold,
      show 1 - Format.binary32.maxExponent = -(103 : Nat) by decide]
  exact Dyadic.ofIntWithPrec_two_pow_sub_one 25 103

end Float32

namespace Dyadic

/--
Rounds a dyadic rational number to the nearest `Float32`, with ties going to the float whose
encoding is even (IEEE 754 `roundTiesToEven`). Numbers whose absolute value is at least
`2 ^ 128 - 2 ^ 103` round to `Float32.inf` or `-Float32.inf`. Zero rounds to positive zero, and a
negative number that rounds to zero gives `-0`.
-/
def toFloat32 (x : Dyadic) : Float32 :=
  .ofModel (.pack (match x with
    | .zero => .zero .positive
    | .ofOdd n k _ => .normalize .binary32 n (-k) .positive))

private theorem toFloat32_eq_ofModel (x : Dyadic) :
    x.toFloat32 = .ofModel (.pack (UnpackedFloat.ofDyadic .binary32 x)) := by
  cases x <;> rfl

/-- The model of `x.toFloat32`, unpacked. -/
private theorem toModel_unpack_toFloat32 (x : Dyadic) :
    x.toFloat32.toModel.unpack =
      UnpackedFloat.unpack .binary32
          (UnpackedFloat.pack .binary32 (UnpackedFloat.ofDyadic .binary32 x)) :=
  rfl

/-- Rounding never produces `NaN`. -/
@[simp] theorem isNaN_toFloat32 (x : Dyadic) : x.toFloat32.isNaN = false :=
  UnpackedFloat.isNaN_unpack_pack_ofDyadic x

/-- `x` rounds to a finite float exactly if `|x| < 2 ^ 128 - 2 ^ 103`, that is, below the
midpoint of the largest finite float and `2 ^ 128`. -/
theorem isFinite_toFloat32_iff (x : Dyadic) :
    x.toFloat32.isFinite = true ↔ x.abs < 2 ^ 128 - 2 ^ 103 := by
  rw [← Float32.overflowThreshold_binary32]
  exact UnpackedFloat.isFinite_unpack_pack_ofDyadic_iff x

/-- Large positive numbers round to `Float32.inf`. -/
theorem toFloat32_eq_inf {x : Dyadic} (h : 2 ^ 128 - 2 ^ 103 ≤ x) : x.toFloat32 = Float32.inf := by
  rw [← Float32.overflowThreshold_binary32] at h
  rw [toFloat32_eq_ofModel x]
  apply Float32.ofModel_pack_eq
  rw [UnpackedFloat.unpack_pack_ofDyadic_of_le x h]
  exact UnpackedFloat.unpack_pack_infinity.symm

/-- Large negative numbers round to `-Float32.inf`. -/
theorem toFloat32_eq_neg_inf {x : Dyadic} (h : x ≤ -(2 ^ 128 - 2 ^ 103)) :
    x.toFloat32 = -Float32.inf := by
  rw [← Float32.overflowThreshold_binary32] at h
  rw [toFloat32_eq_ofModel x]
  apply Float32.ofModel_pack_eq
  rw [UnpackedFloat.unpack_pack_ofDyadic_of_le_neg x h]
  change _ = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
    (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 (.infinity .positive))).neg)
  simp [UnpackedFloat.neg]
  rfl

/-- Rounding is monotone. -/
theorem toFloat32_le_toFloat32 {x y : Dyadic} (h : x ≤ y) : x.toFloat32 ≤ y.toFloat32 := by
  change decide (x.toFloat32.toModel.unpack.le y.toFloat32.toModel.unpack = true) = true
  rw [decide_eq_true_eq]
  exact UnpackedFloat.le_unpack_pack_ofDyadic h

/-- Rounding the value of a finite float other than zero gives back that float. -/
theorem toFloat32_of_toDyadic?_eq_some {x : Float32} {a : Dyadic} (h : x.toDyadic? = some a)
    (h0 : a ≠ 0) : a.toFloat32 = x := by
  rw [toFloat32_eq_ofModel a]
  apply Float32.ofModel_pack_eq
  rw [UnpackedFloat.ofDyadic_of_toDyadic?_eq_some x.isValid_toModel_unpack h h0,
    UnpackedFloat.unpack_pack_of_isValid x.isValid_toModel_unpack]

/-- Rounding the value of a finite float gives a float with the same value. -/
theorem toDyadic?_toFloat32_of_toDyadic?_eq_some {x : Float32} {a : Dyadic}
    (h : x.toDyadic? = some a) : a.toFloat32.toDyadic? = some a :=
  UnpackedFloat.toDyadic?_unpack_pack_ofDyadic x.isValid_toModel_unpack h

/-- The rounding of `x` is at least as near to `x` as any finite float. -/
theorem abs_sub_toFloat32_le {x r : Dyadic} (hr : x.toFloat32.toDyadic? = some r)
    {y : Float32} {a : Dyadic} (ha : y.toDyadic? = some a) : (x - r).abs ≤ (x - a).abs :=
  (UnpackedFloat.near_ofDyadic x hr y.isValid_toModel_unpack
    (Float32.isFinite_of_toDyadic?_eq_some ha) ha).1

/-- Ties go to even: if another finite float is as near to `x` as its rounding, then the
encoding of the rounding is even. -/
theorem toBits_toFloat32_mod_two {x r : Dyadic} (hr : x.toFloat32.toDyadic? = some r)
    {y : Float32} {a : Dyadic} (ha : y.toDyadic? = some a) (heq : (x - r).abs = (x - a).abs)
    (hne : a ≠ r) : x.toFloat32.toBits.toNat % 2 = 0 :=
  (UnpackedFloat.near_ofDyadic x hr y.isValid_toModel_unpack
    (Float32.isFinite_of_toDyadic?_eq_some ha)
    ha).2 heq hne

/-- Rounding commutes with negation, except at zero (which rounds to `+0`). -/
theorem toFloat32_neg {x : Dyadic} (h : x ≠ 0) : (-x).toFloat32 = -x.toFloat32 := by
  rw [toFloat32_eq_ofModel (-x)]
  apply Float32.ofModel_pack_eq
  change _ = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
    (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.ofDyadic .binary32 x))).neg)
  rw [← UnpackedFloat.unpack_pack_ofDyadic_neg h, UnpackedFloat.unpack_pack_of_isValid
    (UnpackedFloat.unpack_isValid _ _)]

end Dyadic
