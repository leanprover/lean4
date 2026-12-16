/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Dyadic.Basic
import Init.ByCases
import Init.Data.Int.OfNat
import Init.Data.Dyadic.Instances
import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# Dyadic numbers with a common precision

Lemmas about `Dyadic.ofIntWithPrec` at a fixed precision: comparing, adding and subtracting
`a * 2 ^ (-p)` and `b * 2 ^ (-p)` is comparing, adding and subtracting `a` and `b`, and the
precision can be raised by multiplying by a power of two. Also the absolute value `Dyadic.abs`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Dyadic

/-- At a fixed precision, `ofIntWithPrec` is monotone. -/
theorem ofIntWithPrec_le_ofIntWithPrec_iff {a b p : Int} :
    ofIntWithPrec a p ≤ ofIntWithPrec b p ↔ a ≤ b := by
  rw [← toRat_le_toRat_iff, toRat_ofIntWithPrec_eq_mul_two_pow,
    toRat_ofIntWithPrec_eq_mul_two_pow]
  constructor
  · intro h
    exact Rat.intCast_le_intCast.1 (Rat.le_of_mul_le_mul_right h (Rat.zpow_pos (by decide)))
  · intro h
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.2 h)
      (Rat.zpow_nonneg (by decide))

/-- At a fixed precision, `ofIntWithPrec` is strictly monotone. -/
theorem ofIntWithPrec_lt_ofIntWithPrec_iff {a b p : Int} :
    ofIntWithPrec a p < ofIntWithPrec b p ↔ a < b := by
  rw [← Dyadic.not_le, ofIntWithPrec_le_ofIntWithPrec_iff]
  lia

/-- At a fixed precision, `ofIntWithPrec` is injective. -/
theorem ofIntWithPrec_inj {a b p : Int} : ofIntWithPrec a p = ofIntWithPrec b p ↔ a = b := by
  constructor
  · intro h
    have h₁ := (ofIntWithPrec_le_ofIntWithPrec_iff (p := p) (a := a) (b := b)).1
      (by rw [h]; exact Dyadic.le_refl _)
    have h₂ := (ofIntWithPrec_le_ofIntWithPrec_iff (p := p) (a := b) (b := a)).1
      (by rw [h]; exact Dyadic.le_refl _)
    lia
  · rintro rfl; rfl

/-- At a fixed precision, `ofIntWithPrec` is additive. -/
theorem ofIntWithPrec_add {a b p : Int} :
    ofIntWithPrec a p + ofIntWithPrec b p = ofIntWithPrec (a + b) p := by
  rw [← toRat_inj, toRat_add, toRat_ofIntWithPrec_eq_mul_two_pow,
    toRat_ofIntWithPrec_eq_mul_two_pow, toRat_ofIntWithPrec_eq_mul_two_pow, Rat.intCast_add,
    Rat.add_mul]

/-- At a fixed precision, `ofIntWithPrec` commutes with subtraction. -/
theorem ofIntWithPrec_sub {a b p : Int} :
    ofIntWithPrec a p - ofIntWithPrec b p = ofIntWithPrec (a - b) p := by
  change ofIntWithPrec a p + -ofIntWithPrec b p = _
  rw [neg_ofIntWithPrec, ofIntWithPrec_add, Int.sub_eq_add_neg]

/-- `(a * 2 ^ n) * 2 ^ (-p) = a * 2 ^ (-(p - n))`. -/
theorem ofIntWithPrec_mul_two_pow {a p : Int} {n : Nat} :
    ofIntWithPrec (a * 2 ^ n) p = ofIntWithPrec a (p - n) := by
  rw [← toRat_inj, toRat_ofIntWithPrec_eq_mul_two_pow, toRat_ofIntWithPrec_eq_mul_two_pow,
    Rat.intCast_mul, Rat.intCast_pow, Rat.mul_assoc, ← Rat.zpow_natCast,
    show ((2 : Int) : Rat) = 2 from rfl, ← Rat.zpow_add (by decide)]
  congr 2
  lia

/-- Raising the precision of `a * 2 ^ (-p)` to `q ≥ p`. -/
theorem ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow {a p q : Int} (h : p ≤ q) :
    ofIntWithPrec a p = ofIntWithPrec (a * 2 ^ (q - p).toNat) q := by
  rw [ofIntWithPrec_mul_two_pow]; congr 1; lia

/-- `(2 ^ a - 1) * 2 ^ b = 2 ^ (a + b) - 2 ^ b`. -/
theorem ofIntWithPrec_two_pow_sub_one (a b : Nat) :
    ofIntWithPrec ((2 ^ a - 1 : Nat) : Int) (-b) = 2 ^ (a + b) - 2 ^ b := by
  rw [← toRat_inj, toRat_ofIntWithPrec_eq_mul_two_pow, toRat_sub, toRat_pow, toRat_pow,
    Int.neg_neg, Rat.zpow_natCast, show toRat 2 = 2 from rfl,
    Int.natCast_sub (Nat.one_le_two_pow), Rat.intCast_sub]
  simp only [Int.natCast_pow, Rat.intCast_pow]
  grind

/-- The absolute value of a dyadic number. -/
protected def abs (x : Dyadic) : Dyadic := if 0 ≤ x then x else -x

/-- The absolute value of `a * 2 ^ (-p)` is `|a| * 2 ^ (-p)`. -/
theorem abs_ofIntWithPrec {a p : Int} : (ofIntWithPrec a p).abs = ofIntWithPrec a.natAbs p := by
  simp only [Dyadic.abs]
  have : (0 ≤ ofIntWithPrec a p) ↔ 0 ≤ a := by
    rw [← ofIntWithPrec_zero (i := p), ofIntWithPrec_le_ofIntWithPrec_iff]
  simp only [this]
  split
  · congr 1; lia
  · rw [neg_ofIntWithPrec]; congr 1; lia

/-- The absolute value is nonnegative. -/
theorem abs_nonneg (x : Dyadic) : 0 ≤ x.abs := by
  simp only [Dyadic.abs]; split <;> grind

end Dyadic
