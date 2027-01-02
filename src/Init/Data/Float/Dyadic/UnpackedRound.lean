/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import all Init.Data.Float.Dyadic.Unpacked
import Init.Data.Dyadic.Instances
import Init.Data.Dyadic.Lemmas
import Init.ByCases
import Init.Data.Int.Compare
import Init.Data.Int.OfNat
import Init.Data.Nat.Compare
import Init.Data.Nat.Mod
import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# Rounding a dyadic number to a float

This file supports `Init.Data.Float.Dyadic.Round`. It defines `UnpackedFloat.ofDyadic spec`, which
rounds a dyadic number to the format `spec` with core's `round`, and characterizes the result.

The main step is `UnpackedFloat.RoundData.round_eq`: on a mantissa `m` and exponent `e`, `round`
picks an exponent `E` and computes the quotient of `m * 2 ^ e` by `2 ^ E`, rounded to nearest with
ties to even (`UnpackedFloat.rneDiv`). Measuring everything in units of `2 ^ L`, where `L` is at
most both `e` and `spec.minExponent`, all the values involved are integers. No finite float lies
strictly between the two multiples of `2 ^ E` around the input (`UnpackedFloat.RoundData.gap`),
which gives nearness and ties to even (`UnpackedFloat.near_ofDyadic`); the result overflows exactly
above `UnpackedFloat.overflowThreshold` (`UnpackedFloat.isFinite_unpack_pack_ofDyadic_iff`).

All declarations here are private implementation details. `Init.Data.Float.Dyadic.Round` uses
them through `import all`.
-/

namespace Float.Model.UnpackedFloat

/--
The quotient `n / d` rounded to the nearest natural number, with ties going to the even one.
-/
def rneDiv (n d : Nat) : Nat :=
  n / d + if d < 2 * (n % d) ∨ (2 * (n % d) = d ∧ n / d % 2 = 1) then 1 else 0

/-- Shifting an exact mantissa right by `k` bits: the mantissa is the quotient by `2 ^ k`, the round
bit says whether the remainder is at least half of `2 ^ k`, and the sticky bit whether it is neither
zero nor exactly half. -/
theorem shiftRightOne_iterate (m k : Nat) :
    k.iterate ExtendedMantissa.shiftRightOne ⟨m, false, false⟩ =
      ⟨m / 2 ^ k, decide (2 ^ k ≤ 2 * (m % 2 ^ k)),
        decide (m % 2 ^ k ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k)⟩ := by
  induction k with
  | zero => simp [Nat.iterate, Nat.mod_one]
  | succ k ih =>
    rw [Nat.iterate, ih]
    simp only [ExtendedMantissa.shiftRightOne, ExtendedMantissa.mk.injEq]
    have hP := Nat.two_pow_pos k
    have hr := Nat.mod_lt m hP
    rw [Nat.mod_pow_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have : m / 2 ^ k % 2 = 0 ∨ m / 2 ^ k % 2 = 1 := by lia
    refine ⟨rfl, ?_, ?_⟩ <;> rcases this with h | h <;> simp [h] <;> lia

/-- Shifting an exact mantissa right by `k` bits and rounding is `rneDiv` by `2 ^ k`. -/
theorem roundedMantissa_shiftRight (m k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> k).roundedMantissa = rneDiv m (2 ^ k) := by
  change (k.iterate ExtendedMantissa.shiftRightOne ⟨m, false, false⟩).roundedMantissa = _
  rw [shiftRightOne_iterate]
  have hP := Nat.two_pow_pos k
  have hr := Nat.mod_lt m hP
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, rneDiv]
  by_cases h₁ : 2 ^ k ≤ 2 * (m % 2 ^ k) <;>
      by_cases h₂ : m % 2 ^ k ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k <;>
    simp [h₁, h₂, Accuracy.roundToNearestEven] <;> lia

/-- `rneDiv n d` is the quotient `n / d` or one more. -/
theorem rneDiv_eq_or (n d : Nat) : rneDiv n d = n / d ∨ rneDiv n d = n / d + 1 := by
  simp only [rneDiv]; split <;> simp

/-- `rneDiv n d` is at most one more than the quotient. -/
theorem rneDiv_le (n d : Nat) : rneDiv n d ≤ n / d + 1 := by
  rcases rneDiv_eq_or n d with h | h <;> lia

/-- If `rneDiv` rounds down, the remainder is at most half of `d`. -/
theorem two_mul_mod_le_of_rneDiv_eq {n d : Nat} (h : rneDiv n d = n / d) : 2 * (n % d) ≤ d := by
  simp only [rneDiv] at h; split at h <;> lia

/-- If `rneDiv` rounds up, the remainder is at least half of `d`. -/
theorem le_two_mul_mod_of_rneDiv_eq {n d : Nat} (h : rneDiv n d = n / d + 1) :
    d ≤ 2 * (n % d) := by
  simp only [rneDiv] at h; split at h <;> lia

/-- On a tie, `rneDiv` is even. -/
theorem rneDiv_even_of_tie {n d : Nat} (h : 2 * (n % d) = d) : rneDiv n d % 2 = 0 := by
  simp only [rneDiv]; split <;> lia

/-- `rneDiv` does not change if both arguments are multiplied by the same positive number. -/
theorem rneDiv_mul_right {n d c : Nat} (hc : 0 < c) : rneDiv (n * c) (d * c) = rneDiv n d := by
  simp only [rneDiv, Nat.mul_div_mul_right _ _ hc, Nat.mul_mod_mul_right]
  have h₁ : d * c < 2 * (n % d * c) ↔ d < 2 * (n % d) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hc
  have h₂ : 2 * (n % d * c) = d * c ↔ 2 * (n % d) = d := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff hc
  simp only [h₁, h₂]

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-- The mantissa of an exact mantissa shifted right by `k` bits. -/
theorem mantissa_shiftRight (m k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> k).mantissa = m / 2 ^ k := by
  change (k.iterate ExtendedMantissa.shiftRightOne ⟨m, false, false⟩).mantissa = _
  rw [shiftRightOne_iterate]

/-- `log2 (m * 2 ^ s) = log2 m + s` for positive `m`. -/
theorem log2_mul_two_pow {m : Nat} (s : Nat) (hm : 0 < m) : (m * 2 ^ s).log2 = m.log2 + s := by
  have h₀ := Nat.mul_pos hm (Nat.two_pow_pos s)
  rw [Nat.log2_eq_iff (by lia)]
  have h₁ := Nat.log2_self_le (Nat.ne_of_gt hm)
  have h₂ := Nat.lt_log2_self (n := m)
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h₁
  · rw [show m.log2 + s + 1 = m.log2 + 1 + s by lia, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h₂ (Nat.two_pow_pos s)

/-- Shifting the mantissa left and lowering the exponent does not change the total exponent. -/
theorem totalExponent_mul_two_pow {m : Nat} (s : Nat) (e : Int) (hm : 0 < m) :
    totalExponent (m * 2 ^ s) (e - s) = totalExponent m e := by
  simp only [totalExponent, log2_mul_two_pow s hm]; lia

/-- The target exponent is at least the smallest exponent. -/
theorem minExponent_le_targetExponent (spec : Format) (T : Int) :
    spec.minExponent ≤ spec.targetExponent T := by
  simp only [Format.targetExponent]; lia

/--
The float with mantissa `R` and exponent `E`, where `R ≤ 2 ^ spec.mantissaBits`, renormalized if
`R = 2 ^ spec.mantissaBits`.
-/
def ofRounded (spec : Format) (s : Sign) (R : Nat) (E : Int) : UnpackedFloat :=
  if h : R = 0 then .zero s
  else if R = 2 ^ spec.mantissaBits then
    .finite s (2 ^ spec.mantissaBitsWithoutImplicit) (E + 1) (Nat.two_pow_pos _)
  else .finite s R E (Nat.pos_of_ne_zero h)

/-- After rounding, the final shift of `roundWithAccuracy` is by one bit if the mantissa overflowed
to `2 ^ spec.mantissaBits`, and by none otherwise. -/
theorem targetExponent_totalExponent_sub {spec : Format} {R : Nat} {E : Int}
    (hE : spec.minExponent ≤ E) (hR : R ≤ 2 ^ spec.mantissaBits) :
    (spec.targetExponent (totalExponent R E) - E).toNat =
      if R = 2 ^ spec.mantissaBits then 1 else 0 := by
  have hp := spec.mantissaBits_eq
  simp only [Format.targetExponent, totalExponent]
  split
  · rename_i h; subst h; rw [Nat.log2_two_pow]; lia
  · rename_i h
    have : R.log2 < spec.mantissaBits := by
      rcases Nat.eq_zero_or_pos R with h' | h'
      · subst h'; rw [Nat.log2_zero]; lia
      · exact (Nat.log2_lt (by lia)).2 (by lia)
    lia

/-- `roundWithAccuracy` with an exact input, when the target exponent is at least the input
exponent: rounding the quotient by a power of two, followed by renormalization. -/
theorem roundWithAccuracy_exact {spec : Format} {s : Sign} {m : Nat} {e : Int}
    (he : e ≤ spec.targetExponent (totalExponent m e))
    (hR : rneDiv m (2 ^ (spec.targetExponent (totalExponent m e) - e).toNat) ≤
      2 ^ spec.mantissaBits) :
    roundWithAccuracy spec s m e .exact =
      ofRounded spec s (rneDiv m (2 ^ (spec.targetExponent (totalExponent m e) - e).toNat))
        (spec.targetExponent (totalExponent m e)) := by
  have hmin := minExponent_le_targetExponent spec (totalExponent m e)
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent]
  have hE : e + ((spec.targetExponent (totalExponent m e) - e).toNat : Int) =
      spec.targetExponent (totalExponent m e) := by lia
  simp only [roundedMantissa_shiftRight, hE, mantissa_shiftRight,
    targetExponent_totalExponent_sub hmin hR]
  have hp := spec.mantissaBits_eq
  simp only [ofRounded]
  by_cases h : rneDiv m (2 ^ (spec.targetExponent (totalExponent m e) - e).toNat) =
    2 ^ spec.mantissaBits
  · have : 2 ^ spec.mantissaBits / 2 ^ 1 = 2 ^ spec.mantissaBitsWithoutImplicit := by
      rw [hp, Nat.pow_succ]; simp
    simp [h, this]
  · simp [h]

/-- `round` as `ofRounded` of an `rneDiv`. -/
theorem round_eq {spec : Format} {s : Sign} {m : Nat} {e : Int} (hm : 0 < m)
    (hR : rneDiv (m * 2 ^ (e - spec.targetExponent (totalExponent m e)).toNat)
      (2 ^ (spec.targetExponent (totalExponent m e) -
        (e - (e - spec.targetExponent (totalExponent m e)).toNat)).toNat) ≤ 2 ^ spec.mantissaBits) :
    round spec s m e =
      ofRounded spec s (rneDiv (m * 2 ^ (e - spec.targetExponent (totalExponent m e)).toNat)
        (2 ^ (spec.targetExponent (totalExponent m e) -
          (e - (e - spec.targetExponent (totalExponent m e)).toNat)).toNat))
        (spec.targetExponent (totalExponent m e)) := by
  simp only [round, decreaseExponent, Nat.shiftLeft_eq]
  have h := totalExponent_mul_two_pow (e - spec.targetExponent (totalExponent m e)).toNat e hm
  rw [roundWithAccuracy_exact] <;> rw [h]
  · lia
  · exact hR

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/--
The data of a rounding problem: the mantissa `m` and exponent `e` of the input, the exponent `E`
that `round` chooses for the result, and the exponent `L` of a common unit of the input and of all
finite floats in canonical form.
-/
structure RoundData (spec : Format) (m : Nat) (e E L : Int) : Prop where
  /-- The mantissa of the input is positive. -/
  pos : 0 < m
  /-- `E` is the exponent that `round` targets. -/
  eq_targetExponent : E = spec.targetExponent (totalExponent m e)
  /-- `L` is the smaller of the input exponent and the smallest exponent. -/
  eq_min : L = min e spec.minExponent

namespace RoundData

variable {spec : Format} {m : Nat} {e E L : Int}

/-- The total exponent, unfolded. -/
theorem totalExponent_eq (m : Nat) (e : Int) : totalExponent m e = (m.log2 : Int) + 1 + e := by
  simp [totalExponent]

/-- The exponent of the result is at least the smallest exponent. -/
theorem minExponent_le (h : RoundData spec m e E L) : spec.minExponent ≤ E := by
  rw [h.eq_targetExponent]; exact minExponent_le_targetExponent _ _

/-- The unit is at most the exponent of the input. -/
theorem le_left (h : RoundData spec m e E L) : L ≤ e := by rw [h.eq_min]; lia
/-- The unit is at most the smallest exponent. -/
theorem le_minExponent (h : RoundData spec m e E L) : L ≤ spec.minExponent := by rw [h.eq_min]; lia

/-- The total exponent of the input is at most `spec.mantissaBits + E`. -/
theorem le_exp (h : RoundData spec m e E L) :
    (m.log2 : Int) + 1 + e ≤ spec.mantissaBits + E := by
  have := h.eq_targetExponent
  simp only [Format.targetExponent, totalExponent_eq] at this; lia

/-- If the result is normal, the total exponent of the input is `spec.mantissaBits + E`. -/
theorem eq_exp (h : RoundData spec m e E L) (hE : E ≠ spec.minExponent) :
    (m.log2 : Int) + 1 + e = spec.mantissaBits + E := by
  have := h.eq_targetExponent
  simp only [Format.targetExponent, totalExponent_eq] at this; lia

/-- The input is less than `2 ^ spec.mantissaBits` units of `2 ^ E`. -/
theorem lt_two_pow_mul (h : RoundData spec m e E L) :
    m * 2 ^ (e - L).toNat < 2 ^ spec.mantissaBits * 2 ^ (E - L).toNat := by
  have h₁ := Nat.lt_log2_self (n := m)
  have := h.le_exp
  have := h.le_left
  have := h.minExponent_le
  have := h.le_minExponent
  calc m * 2 ^ (e - L).toNat < 2 ^ (m.log2 + 1) * 2 ^ (e - L).toNat :=
        Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos _)
    _ ≤ 2 ^ spec.mantissaBits * 2 ^ (E - L).toNat := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)

/-- If the result is normal, then the input is at least `2 ^ spec.mantissaBitsWithoutImplicit` units
of `2 ^ E`. -/
theorem two_pow_mul_le (h : RoundData spec m e E L) (hE : E ≠ spec.minExponent) :
    2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ (E - L).toNat ≤ m * 2 ^ (e - L).toNat := by
  have h₁ := Nat.log2_self_le (Nat.ne_of_gt h.pos)
  have := h.eq_exp hE
  have := h.le_left
  have := h.minExponent_le
  have := h.le_minExponent
  have := spec.mantissaBits_eq
  calc 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ (E - L).toNat
      = 2 ^ m.log2 * 2 ^ (e - L).toNat := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
    _ ≤ m * 2 ^ (e - L).toNat := Nat.mul_le_mul_right _ h₁

/-- The input divided by `2 ^ E` is less than `2 ^ spec.mantissaBits`. -/
theorem div_lt (h : RoundData spec m e E L) :
    m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat < 2 ^ spec.mantissaBits :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ (E - L).toNat)]; exact h.lt_two_pow_mul)

/-- If the result is normal, the input divided by `2 ^ E` is at least
`2 ^ spec.mantissaBitsWithoutImplicit`. -/
theorem le_div (h : RoundData spec m e E L) (hE : E ≠ spec.minExponent) :
    2 ^ spec.mantissaBitsWithoutImplicit ≤ m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat :=
  (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (h.two_pow_mul_le hE)

/-- The rounded mantissa is at most `2 ^ spec.mantissaBits`. -/
theorem rneDiv_le (h : RoundData spec m e E L) :
    rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) ≤ 2 ^ spec.mantissaBits := by
  have := UnpackedFloat.rneDiv_le (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)
  have := h.div_lt
  lia

/-- The rounded mantissa computed by `round` is `rneDiv` at the unit `2 ^ L`. -/
theorem rneDiv_eq (h : RoundData spec m e E L) :
    rneDiv (m * 2 ^ (e - E).toNat) (2 ^ (E - (e - (e - E).toNat)).toNat) =
      rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) := by
  have := h.le_left
  have := h.minExponent_le
  have := h.le_minExponent
  rw [← rneDiv_mul_right (c := 2 ^ ((e - (e - E).toNat) - L).toNat) (Nat.two_pow_pos _),
    Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  congr 3 <;> lia

/-- `round` is `ofRounded` of the input rounded to a multiple of `2 ^ E`, in units of `2 ^ L`. -/
theorem round_eq (h : RoundData spec m e E L) (s : Sign) :
    round spec s m e = ofRounded spec s (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E := by
  have h' := h.rneDiv_eq
  have h'' := h.rneDiv_le
  rw [h.eq_targetExponent] at h' h'' ⊢
  rw [UnpackedFloat.round_eq h.pos (by rw [h']; exact h''), h']

/-- If the result is normal, the rounded mantissa is not zero. -/
theorem rneDiv_ne_zero (h : RoundData spec m e E L) (hE : E ≠ spec.minExponent) :
    rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) ≠ 0 := by
  have := h.le_div hE
  have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit
  rcases UnpackedFloat.rneDiv_eq_or (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) with h' | h' <;> lia

/-- The rounded mantissa is in canonical form unless it overflowed to `2 ^ spec.mantissaBits`. -/
theorem isCanonical (h : RoundData spec m e E L)
    (h₀ : rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) ≠ 2 ^ spec.mantissaBits) :
    IsCanonical spec (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E := by
  have := h.rneDiv_le
  refine ⟨h.minExponent_le, by lia, ?_⟩
  by_cases hE : E = spec.minExponent
  · exact .inl hE
  · have := h.le_div hE
    have := UnpackedFloat.rneDiv_eq_or (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)
    exact .inr (by lia)

/-- The renormalized mantissa after an overflow is in canonical form. -/
theorem isCanonical_two_pow (h : RoundData spec m e E L) :
    IsCanonical spec (2 ^ spec.mantissaBitsWithoutImplicit) (E + 1) := by
  have := h.minExponent_le
  refine ⟨by lia, ?_, .inr (Nat.le_refl _)⟩
  rw [Format.mantissaBits_eq]; exact Nat.pow_lt_pow_right (by decide) (by lia)

/-- The exponent of the result of rounding, before checking for overflow. -/
abbrev finalExponent (spec : Format) (R : Nat) (E : Int) : Int :=
  if R = 2 ^ spec.mantissaBits then E + 1 else E

/-- Packing and unpacking the result of rounding: it is unchanged unless its exponent is out of
range, when it becomes an infinity. -/
theorem unpack_pack_ofRounded (h : RoundData spec m e E L) (s : Sign) :
    unpack spec (pack spec
        (ofRounded spec s (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E)) =
      if finalExponent spec (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E ≤
          spec.maxExponent then
        ofRounded spec s (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E
      else .infinity s := by
  have hmax := spec.minExponent_lt_maxExponent
  have hmin := h.minExponent_le
  unfold ofRounded finalExponent
  split
  · rename_i h₀
    have hE : E = spec.minExponent := Classical.byContradiction fun hE => h.rneDiv_ne_zero hE h₀
    have : (2 : Nat) ^ spec.mantissaBits ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    rw [unpack_pack_zero, ite_eq_left (by rw [h₀, ite_eq_right (Ne.symm this)]; lia)]
  · rename_i h₀
    split
    · rw [unpack_pack_finite h.isCanonical_two_pow]
    · rename_i h₁
      rw [unpack_pack_finite (h.isCanonical h₁)]

/-- The overflow threshold `(2 ^ (p + 1) - 1) * 2 ^ (maxExponent - 1)`, in units of `2 ^ L`. -/
abbrev threshold (spec : Format) (L : Int) : Nat :=
  (2 ^ (spec.mantissaBits + 1) - 1) * 2 ^ (spec.maxExponent - 1 - L).toNat

/-- The result of rounding is in range exactly if the input is below the overflow threshold. -/
theorem finalExponent_le_iff (h : RoundData spec m e E L) :
    finalExponent spec (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E ≤ spec.maxExponent ↔
      m * 2 ^ (e - L).toNat < threshold spec L := by
  have hmax := spec.minExponent_lt_maxExponent
  have hmin := h.minExponent_le
  have hL := h.le_minExponent
  have hlt := h.lt_two_pow_mul
  have hle := h.two_pow_mul_le
  have hp := spec.mantissaBits_eq
  have hP := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit
  have hH := Nat.two_pow_pos (spec.maxExponent - 1 - L).toNat
  have h2 : 2 ^ spec.mantissaBits = 2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
    rw [hp, Nat.pow_succ, Nat.mul_comm]
  have h4 : 2 ^ (spec.mantissaBits + 1) = 4 * 2 ^ spec.mantissaBitsWithoutImplicit := by
    rw [Nat.pow_succ, h2]; lia
  simp only [threshold, finalExponent, h2, h4] at hlt ⊢
  generalize m * 2 ^ (e - L).toNat = V at *
  rcases Int.lt_trichotomy E spec.maxExponent with hE | hE | hE
  · -- no overflow is possible
    have hG : 2 ^ (E - L).toNat ≤ 2 ^ (spec.maxExponent - 1 - L).toNat :=
      Nat.pow_le_pow_right (by decide) (by lia)
    have h₁ := Nat.mul_le_mul_left (2 * 2 ^ spec.mantissaBitsWithoutImplicit) hG
    generalize 2 ^ (spec.maxExponent - 1 - L).toNat = H at *
    generalize 2 ^ spec.mantissaBitsWithoutImplicit = P at *
    have : 2 * P * H ≤ (4 * P - 1) * H := Nat.mul_le_mul_right _ (by lia)
    constructor
    · intro; lia
    · intro; split <;> lia
  · -- the largest binade
    subst hE
    have hG : 2 ^ (spec.maxExponent - L).toNat = 2 * 2 ^ (spec.maxExponent - 1 - L).toNat := by
      rw [← Nat.pow_succ']; congr 1; lia
    rw [hG] at hlt ⊢
    have hdm := Nat.div_add_mod V (2 * 2 ^ (spec.maxExponent - 1 - L).toNat)
    have hr := Nat.mod_lt V (Nat.mul_pos (by decide : 0 < 2) hH)
    have hq := Nat.div_lt_of_lt_mul
        (Nat.mul_comm _ (2 * 2 ^ spec.mantissaBitsWithoutImplicit) ▸ hlt)
    clear hle hG hlt
    generalize 2 ^ (spec.maxExponent - 1 - L).toNat = H at *
    generalize 2 ^ spec.mantissaBitsWithoutImplicit = P at *
    simp only [rneDiv]
    obtain ⟨q, hqd⟩ : ∃ q, V / (2 * H) = q := ⟨_, rfl⟩
    obtain ⟨r, hrd⟩ : ∃ r, V % (2 * H) = r := ⟨_, rfl⟩
    simp only [hqd, hrd] at *
    subst hdm
    have e₁ : (4 * P - 1) * H = (2 * P - 1) * (2 * H) + H := by
      rw [show 4 * P - 1 = 2 * (2 * P - 1) + 1 by lia, Nat.add_mul, Nat.one_mul]; lia
    rw [e₁]
    rcases Nat.lt_or_ge q (2 * P - 1) with hq' | hq'
    · have := Nat.mul_le_mul_right (2 * H) (show q + 1 ≤ 2 * P - 1 by lia)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [Nat.mul_comm (2 * H) q]
      constructor
      · intro; lia
      · intro; split <;> split <;> lia
    · have hq'' : q = 2 * P - 1 := by lia
      subst hq''
      rw [Nat.mul_comm (2 * H) (2 * P - 1)]
      constructor
      · intro h'; split at h' <;> split at h' <;> lia
      · intro; split <;> split <;> lia
  · -- overflow
    have hE' : E ≠ spec.minExponent := by lia
    have h₁ := hle hE'
    have hG : 2 * (2 * 2 ^ (spec.maxExponent - 1 - L).toNat) ≤ 2 ^ (E - L).toNat := by
      rw [← Nat.pow_succ', ← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by lia)
    have h₂ := Nat.mul_le_mul_left (2 ^ spec.mantissaBitsWithoutImplicit) hG
    clear hlt hle
    generalize 2 ^ (E - L).toNat = G at *
    generalize 2 ^ (spec.maxExponent - 1 - L).toNat = H at *
    generalize 2 ^ spec.mantissaBitsWithoutImplicit = P at *
    have : (4 * P - 1) * H < 4 * P * H := Nat.mul_lt_mul_of_pos_right (by lia) hH
    have : P * (2 * (2 * H)) = 4 * P * H := by lia
    constructor
    · intro h'; split at h' <;> lia
    · intro; lia

end RoundData

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-! ### Nearness -/

theorem two_pow_eq_natCast (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by
  simp [Int.natCast_pow]

/-- If `R` is the quotient `V / G` rounded to nearest, then `R * G` is at least as near to `V` as
any `Y` that does not lie strictly between the multiples of `G` around `V`. -/
theorem natAbs_sub_le {V G R : Nat} {Y : Int} (hG : 0 < G)
    (hR : R = V / G ∧ 2 * (V % G) ≤ G ∨ R = V / G + 1 ∧ G ≤ 2 * (V % G))
    (hY : Y ≤ ((V / G * G : Nat) : Int) ∨ (((V / G + 1) * G : Nat) : Int) ≤ Y) :
    ((V : Int) - (R * G : Nat)).natAbs ≤ ((V : Int) - Y).natAbs := by
  have hdm := Nat.div_add_mod' V G
  have hr := Nat.mod_lt V hG
  rw [Nat.add_mul, Nat.one_mul] at hY
  rcases hR with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · lia
  · rw [Nat.add_mul, Nat.one_mul]; lia

/-- If such a `Y` other than `R * G` is as near to `V`, then `V` is halfway between two multiples of
`G`. -/
theorem tie_of_natAbs_sub_eq {V G R : Nat} {Y : Int} (hG : 0 < G)
    (hR : R = V / G ∧ 2 * (V % G) ≤ G ∨ R = V / G + 1 ∧ G ≤ 2 * (V % G))
    (hY : Y ≤ ((V / G * G : Nat) : Int) ∨ (((V / G + 1) * G : Nat) : Int) ≤ Y)
    (hne : Y ≠ ((R * G : Nat) : Int))
    (heq : ((V : Int) - (R * G : Nat)).natAbs = ((V : Int) - Y).natAbs) :
    2 * (V % G) = G := by
  have hdm := Nat.div_add_mod' V G
  have hr := Nat.mod_lt V hG
  rw [Nat.add_mul, Nat.one_mul] at hY
  rcases hR with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · lia
  · rw [Nat.add_mul, Nat.one_mul] at hne heq; lia

/-- `rneDiv n d` is the quotient if the remainder is at most half of `d`, and one more if it is at
least half. -/
theorem rneDiv_cases (V G : Nat) :
    rneDiv V G = V / G ∧ 2 * (V % G) ≤ G ∨ rneDiv V G = V / G + 1 ∧ G ≤ 2 * (V % G) := by
  rcases rneDiv_eq_or V G with h | h
  · exact .inl ⟨h, two_mul_mod_le_of_rneDiv_eq h⟩
  · exact .inr ⟨h, le_two_mul_mod_of_rneDiv_eq h⟩

namespace RoundData

variable {spec : Format} {m : Nat} {e E L : Int}

/-- No finite float lies strictly between the two multiples of `2 ^ E` around the input. -/
theorem gap (h : RoundData spec m e E L) {y : UnpackedFloat} (hy : IsValid spec y)
    (hy' : y.isFinite = true) :
    intVal spec y * 2 ^ (spec.minExponent - L).toNat ≤
        ((m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat * 2 ^ (E - L).toNat : Nat) : Int) ∨
      (((m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat + 1) * 2 ^ (E - L).toNat : Nat) : Int) ≤
        intVal spec y * 2 ^ (spec.minExponent - L).toNat := by
  match y, hy, hy' with
  | .zero _, _, _ => left; simp only [intVal, Int.zero_mul]; exact Int.natCast_nonneg _
  | .finite .negative Y ey _, _, _ =>
    left
    simp only [intVal, Sign.apply]
    rw [two_pow_eq_natCast, Int.neg_mul, ← Int.natCast_mul]
    have := Int.natCast_nonneg ((m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat * 2 ^ (E - L).toNat))
    have := Int.natCast_nonneg (Y * 2 ^ (ey - spec.minExponent).toNat *
      2 ^ (spec.minExponent - L).toNat)
    lia
  | .finite .positive Y ey _, hy, _ =>
    have hc := hy.1
    have := hc.minExponent_le
    have := h.le_minExponent
    have := h.minExponent_le
    simp only [intVal, Sign.apply]
    have e₁ : ((Y * 2 ^ (ey - spec.minExponent).toNat : Nat) : Int) *
        2 ^ (spec.minExponent - L).toNat =
        ((Y * 2 ^ (ey - L).toNat : Nat) : Int) := by
      rw [two_pow_eq_natCast, ← Int.natCast_mul, Nat.mul_assoc, ← Nat.pow_add]
      congr 3; lia
    rw [e₁]
    simp only [Int.ofNat_le]
    generalize hq : m * 2 ^ (e - L).toNat / 2 ^ (E - L).toNat = q
    by_cases hE : E ≤ ey
    · have e₂ : Y * 2 ^ (ey - L).toNat = Y * 2 ^ (ey - E).toNat * 2 ^ (E - L).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; lia
      rw [e₂]
      rcases Nat.lt_or_ge q (Y * 2 ^ (ey - E).toNat) with h' | h'
      · exact .inr (Nat.mul_le_mul_right _ h')
      · exact .inl (Nat.mul_le_mul_right _ h')
    · left
      have hq' := h.le_div (by lia)
      rw [hq] at hq'
      have hY := hc.lt_two_pow
      rw [Format.mantissaBits_eq] at hY
      calc Y * 2 ^ (ey - L).toNat ≤
          2 ^ (spec.mantissaBitsWithoutImplicit + 1) * 2 ^ (ey - L).toNat :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hY)
        _ ≤ 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ (E - L).toNat := by
            rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)
        _ ≤ q * 2 ^ (E - L).toNat := Nat.mul_le_mul_right _ hq'

/-- The value of the result of rounding. -/
theorem toDyadic?_ofRounded (h : RoundData spec m e E L) (s : Sign) :
    (ofRounded spec s (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat)) E).toDyadic? =
      some (.ofIntWithPrec (s.apply (rneDiv (m * 2 ^ (e - L).toNat) (2 ^ (E - L).toNat) *
        2 ^ (E - L).toNat : Nat)) (-L)) := by
  have := h.minExponent_le
  have := h.le_minExponent
  have hp := spec.mantissaBits_eq
  unfold ofRounded
  split
  · rename_i h₀; simp [toDyadic?, h₀, Sign.apply]; cases s <;> rfl
  · split
    · rename_i h₁
      simp only [toDyadic?, h₁, Option.some.injEq]
      rw [Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (q := -L) (by lia), ← Sign.apply_mul,
        two_pow_eq_natCast, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add, hp,
        show spec.mantissaBitsWithoutImplicit + (-L - -(E + 1)).toNat =
          spec.mantissaBitsWithoutImplicit + 1 + (E - L).toNat by lia]
    · simp only [toDyadic?, Option.some.injEq]
      rw [Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (q := -L) (by lia), ← Sign.apply_mul,
        two_pow_eq_natCast, ← Int.natCast_mul, show (-L - -E).toNat = (E - L).toNat by lia]

/-- The value of the input, in units of `2 ^ L`. -/
theorem ofIntWithPrec_eq (h : RoundData spec m e E L) (s : Sign) :
    Dyadic.ofIntWithPrec (s.apply m) (-e) =
        .ofIntWithPrec (s.apply (m * 2 ^ (e - L).toNat : Nat)) (-L) := by
  have := h.le_left
  rw [Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (q := -L) (by lia), ← Sign.apply_mul,
    two_pow_eq_natCast, ← Int.natCast_mul, show (-L - -e).toNat = (e - L).toNat by lia]

end RoundData

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-! ### Rounding depends only on the value -/

theorem round_mul_two_pow {spec : Format} {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) (j : Nat) :
    round spec s (m * 2 ^ j) (e - j) = round spec s m e := by
  have hm' := Nat.mul_pos hm (Nat.two_pow_pos j)
  have h₁ : RoundData spec (m * 2 ^ j) (e - j) (spec.targetExponent (totalExponent m e))
      (min (e - j) spec.minExponent) :=
    ⟨hm', by rw [totalExponent_mul_two_pow j e hm], rfl⟩
  have h₂ : RoundData spec m e (spec.targetExponent (totalExponent m e))
      (min e spec.minExponent) := ⟨hm, rfl, rfl⟩
  rw [h₁.round_eq, h₂.round_eq]
  congr 1
  rw [← rneDiv_mul_right (n := m * 2 ^ (e - min e spec.minExponent).toNat)
    (c := 2 ^ (min e spec.minExponent - min (e - j) spec.minExponent).toNat) (Nat.two_pow_pos _)]
  have := h₂.minExponent_le
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  congr 3 <;> lia

/-- `round` depends only on the value. -/
theorem round_congr {spec : Format} {s s' : Sign} {m m' : Nat} {e e' : Int} (hm : 0 < m)
    (hm' : 0 < m')
    (h : Dyadic.ofIntWithPrec (s.apply m) (-e) = .ofIntWithPrec (s'.apply m') (-e')) :
    round spec s m e = round spec s' m' e' := by
  rw [Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (q := -min e e') (by lia),
    Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (p := -e') (q := -min e e') (by lia),
    Dyadic.ofIntWithPrec_inj, ← Sign.apply_mul, ← Sign.apply_mul] at h
  rw [← round_mul_two_pow hm (e - min e e').toNat, ← round_mul_two_pow hm' (e' - min e e').toNat,
    show e - ((e - min e e').toNat : Int) = min e e' by lia,
    show e' - ((e' - min e e').toNat : Int) = min e e' by lia]
  have h₁ := Nat.mul_pos hm (Nat.two_pow_pos (-min e e' - -e).toNat)
  have h₂ := Nat.mul_pos hm' (Nat.two_pow_pos (-min e e' - -e').toNat)
  simp only [show (-min e e' - -e).toNat = (e - min e e').toNat by lia,
    show (-min e e' - -e').toNat = (e' - min e e').toNat by lia] at h h₁ h₂
  rw [two_pow_eq_natCast, two_pow_eq_natCast, ← Int.natCast_mul, ← Int.natCast_mul] at h
  generalize m * 2 ^ (e - min e e').toNat = M at *
  generalize m' * 2 ^ (e' - min e e').toNat = M' at *
  cases s <;> cases s' <;> simp only [Sign.apply] at h
  · have : M = M' := by lia
    subst this; rfl
  · lia
  · lia
  · have : M = M' := by lia
    subst this; rfl

/-! ### Rounding a dyadic number -/

/--
Rounds the dyadic number `x` to the format `spec`, to nearest with ties to even. The result is in
canonical form for `spec`, but its exponent may be too large to fit, in which case `pack` turns it
into an infinity. Zero rounds to positive zero.
-/
def ofDyadic (spec : Format) : Dyadic → UnpackedFloat
  | .zero => .zero .positive
  | .ofOdd n k _ => normalize spec n (-k) .positive

/-- Zero rounds to positive zero. -/
theorem ofDyadic_zero {spec : Format} : ofDyadic spec 0 = .zero .positive := rfl

/-- Rounding `s.apply m * 2 ^ e` is `round spec s m e`. -/
theorem ofDyadic_ofIntWithPrec {spec : Format} {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    ofDyadic spec (.ofIntWithPrec (s.apply m) (-e)) = round spec s m e := by
  generalize hd : Dyadic.ofIntWithPrec (s.apply m) (-e) = d
  match d, hd with
  | .zero, hd =>
    rw [Dyadic.zero_eq, ← Dyadic.ofIntWithPrec_zero (i := -e), Dyadic.ofIntWithPrec_inj] at hd
    cases s <;> simp [Sign.apply] at hd <;> lia
  | .ofOdd n k hn, hd =>
    rw [Dyadic.ofOdd_eq_ofIntWithPrec] at hd
    simp only [ofDyadic, normalize]
    rcases Int.lt_trichotomy n 0 with h | rfl | h
    · rw [Int.compare_eq_lt.2 h]
      exact round_congr (by lia) hm (by rw [hd]; simp [Sign.apply]; congr 1; lia)
    · simp at hn
    · rw [Int.compare_eq_gt.2 h]
      exact round_congr (by lia) hm (by rw [hd]; simp [Sign.apply]; congr 1; lia)

/-- Every nonzero dyadic number is `s.apply m * 2 ^ e` for a sign `s` and `0 < m`. -/
theorem exists_eq_ofIntWithPrec (d : Dyadic) (hd : d ≠ 0) :
    ∃ s : Sign, ∃ m : Nat, ∃ e : Int, 0 < m ∧ d = .ofIntWithPrec (s.apply m) (-e) := by
  match d with
  | .zero => exact absurd rfl hd
  | .ofOdd n k hn =>
    rw [Dyadic.ofOdd_eq_ofIntWithPrec]
    rcases Int.lt_trichotomy n 0 with h | rfl | h
    · exact ⟨.negative, n.natAbs, -k, by lia, by simp [Sign.apply]; congr 1; lia⟩
    · simp at hn
    · exact ⟨.positive, n.natAbs, -k, by lia, by simp [Sign.apply]; congr 1; lia⟩

/-! ### Exactness -/

theorem round_of_isValid {spec : Format} {s : Sign} {m : Nat} {e : Int} (hm : 0 < m)
    (hc : IsCanonical spec m e) : round spec s m e = .finite s m e hm := by
  have h : RoundData spec m e e spec.minExponent := by
    refine ⟨hm, ?_, by have := hc.minExponent_le; lia⟩
    have hp := spec.mantissaBits_eq
    have h₁ := hc.lt_two_pow
    simp only [Format.targetExponent, totalExponent]
    rcases hc.eq_or_le with he | he
    · have : m.log2 < spec.mantissaBits := (Nat.log2_lt (by lia)).2 h₁
      lia
    · have : m.log2 = spec.mantissaBitsWithoutImplicit :=
        (Nat.log2_eq_iff (by lia)).2 ⟨he, by rw [← hp]; exact h₁⟩
      have := hc.minExponent_le
      lia
  rw [h.round_eq, show (e - spec.minExponent).toNat = (e - spec.minExponent).toNat from rfl,
    rneDiv, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_mod_left]
  simp only [ofRounded]
  have := hc.lt_two_pow
  have h0 : (0 : Nat) ≠ 2 ^ (e - spec.minExponent).toNat := Nat.ne_of_lt (Nat.two_pow_pos _)
  simp [Nat.ne_of_gt hm, h0, Nat.ne_of_lt this]

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/--
The overflow threshold `(2 ^ (spec.mantissaBits + 1) - 1) * 2 ^ (spec.maxExponent - 1)` of the
format: halfway between the largest finite value and `2 ^ (spec.maxExponent + spec.mantissaBits)`.
A dyadic number rounds to an infinity exactly if its absolute value is at least this.
-/
def overflowThreshold (spec : Format) : Dyadic :=
  .ofIntWithPrec (2 ^ (spec.mantissaBits + 1) - 1 : Nat) (1 - spec.maxExponent)

/-- The overflow threshold in units of `2 ^ L`. -/
theorem overflowThreshold_eq {L : Int} (hL : L ≤ spec.minExponent) :
    overflowThreshold spec = .ofIntWithPrec (RoundData.threshold spec L : Nat) (-L) := by
  have := spec.minExponent_lt_maxExponent
  rw [overflowThreshold, Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (q := -L) (by lia),
    two_pow_eq_natCast, ← Int.natCast_mul, RoundData.threshold,
    show (-L - (1 - spec.maxExponent)).toNat = (spec.maxExponent - 1 - L).toNat by lia]

/-- The overflow threshold is positive. -/
theorem overflowThreshold_pos : 0 < overflowThreshold spec := by
  rw [overflowThreshold, ← Dyadic.ofIntWithPrec_zero (i := 1 - spec.maxExponent),
    Dyadic.ofIntWithPrec_lt_ofIntWithPrec_iff]
  have := Nat.one_lt_two_pow (n := spec.mantissaBits + 1) (by lia)
  lia

/-- The absolute value of `s.apply m * 2 ^ (-e)`. -/
theorem abs_ofIntWithPrec_apply (s : Sign) (m : Nat) (e : Int) :
    (Dyadic.ofIntWithPrec (s.apply m) e).abs = .ofIntWithPrec m e := by
  rw [Dyadic.abs_ofIntWithPrec]; cases s <;> simp [Sign.apply]

/-- Packing and unpacking the rounding of `s.apply m * 2 ^ e`: an infinity exactly when the input is
at least the overflow threshold in absolute value. -/
theorem unpack_pack_round {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    unpack spec (pack spec (round spec s m e)) =
      if Dyadic.ofIntWithPrec m (-e) < overflowThreshold spec then round spec s m e
      else .infinity s := by
  have h : RoundData spec m e _ _ := ⟨hm, rfl, rfl⟩
  have hc := h.finalExponent_le_iff
  rw [← Int.ofNat_lt, ← Dyadic.ofIntWithPrec_lt_ofIntWithPrec_iff (p := -min e spec.minExponent),
    ← overflowThreshold_eq (by lia)] at hc
  have := h.ofIntWithPrec_eq .positive
  simp only [Sign.apply] at this
  rw [← this] at hc
  rw [h.round_eq, h.unpack_pack_ofRounded]
  simp only [hc]

/-- Rounding never produces `NaN`. -/
theorem isNaN_unpack_pack_round {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    (unpack spec (pack spec (round spec s m e))).isNaN = false := by
  have h : RoundData spec m e _ _ := ⟨hm, rfl, rfl⟩
  rw [h.round_eq, h.unpack_pack_ofRounded]
  unfold ofRounded
  repeat' split
  all_goals rfl

/-! ### The parity of the encoding -/

theorem toNat_packComponents_mod_two {s : Sign} {x : BitVec spec.exponentBits}
    {y : BitVec spec.mantissaBitsWithoutImplicit} :
    (packComponents spec s x y).toNat % 2 = y.toNat % 2 := by
  rw [packComponents, BitVec.toNat_append_eq_mul_add]
  have : 2 ^ spec.mantissaBitsWithoutImplicit % 2 = 0 := by
    rw [← Nat.succ_pred_eq_of_pos spec.hm, Nat.pow_succ, Nat.mul_mod_left]
  rw [Nat.add_mod, Nat.mul_mod, this]; simp

/-- Packing a finite float with an even mantissa gives an even bit pattern. -/
theorem toNat_pack_finite_mod_two {s : Sign} {M : Nat} {E : Int} {h : 0 < M} (hM : M % 2 = 0) :
    (pack spec (.finite s M E h)).toNat % 2 = 0 := by
  have hd : 2 ∣ 2 ^ spec.mantissaBitsWithoutImplicit :=
    ⟨2 ^ (spec.mantissaBitsWithoutImplicit - 1), by
      rw [← Nat.pow_succ']; congr 1; have := spec.hm; lia⟩
  simp only [pack]
  split
  · simp [packedInfinity, toNat_packComponents_mod_two]
  · split <;> simp [toNat_packComponents_mod_two, Nat.mod_mod_of_dvd _ hd, hM]

/-- Packing the result of rounding to an even mantissa gives an even bit pattern. -/
theorem toNat_pack_ofRounded_mod_two {s : Sign} {R : Nat} {E : Int} (hR : R % 2 = 0) :
    (pack spec (ofRounded spec s R E)).toNat % 2 = 0 := by
  unfold ofRounded
  split
  · simp [pack, packedZero, toNat_packComponents_mod_two]
  · split
    · apply toNat_pack_finite_mod_two
      rw [← Nat.succ_pred_eq_of_pos spec.hm, Nat.pow_succ, Nat.mul_mod_left]
    · exact toNat_pack_finite_mod_two hR

/-! ### Nearness of the rounding of `s.apply m * 2 ^ e` -/

theorem isFinite_neg {f : UnpackedFloat} : f.neg.isFinite = f.isFinite := by
  cases f <;> rfl

/-- The rounding of `s.apply m * 2 ^ e` is at least as near to it as any finite float, and if
another finite float is equally near, then the encoding of the rounding is even. -/
theorem near_round {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) {r : Dyadic}
    (hr : (unpack spec (pack spec (round spec s m e))).toDyadic? = some r)
    {y : UnpackedFloat} (hy : IsValid spec y) (hy' : y.isFinite = true) {a : Dyadic}
    (ha : y.toDyadic? = some a) :
    (Dyadic.ofIntWithPrec (s.apply m) (-e) - r).abs ≤
        (Dyadic.ofIntWithPrec (s.apply m) (-e) - a).abs ∧
      ((Dyadic.ofIntWithPrec (s.apply m) (-e) - r).abs =
          (Dyadic.ofIntWithPrec (s.apply m) (-e) - a).abs → a ≠ r →
        (pack spec (round spec s m e)).toNat % 2 = 0) := by
  have h : RoundData spec m e _ _ := ⟨hm, rfl, rfl⟩
  have hD := h.ofIntWithPrec_eq s
  have hL := h.le_minExponent
  rw [h.round_eq, h.unpack_pack_ofRounded] at hr
  rw [h.round_eq]
  split at hr
  · rw [h.toDyadic?_ofRounded, Option.some.injEq] at hr
    subst hr
    rw [toDyadic?_eq_some_intVal hy hy', Option.some.injEq] at ha
    subst ha
    rw [Dyadic.ofIntWithPrec_eq_ofIntWithPrec_mul_two_pow (p := -spec.minExponent)
      (q := -min e spec.minExponent) (by lia),
      show (-min e spec.minExponent - -spec.minExponent).toNat =
        (spec.minExponent - min e spec.minExponent).toNat by lia, hD]
    simp only [Dyadic.ofIntWithPrec_sub, Dyadic.abs_ofIntWithPrec,
      Dyadic.ofIntWithPrec_le_ofIntWithPrec_iff, Dyadic.ofIntWithPrec_inj, Int.ofNat_le,
      Int.natCast_inj, ne_eq]
    have hg := h.gap hy hy'
    have hg' := h.gap (isValid_neg hy) (by rw [isFinite_neg]; exact hy')
    rw [intVal_neg, Int.neg_mul] at hg'
    have hc := rneDiv_cases (m * 2 ^ (e - min e spec.minExponent).toNat)
      (2 ^ (spec.targetExponent (totalExponent m e) - min e spec.minExponent).toNat)
    have hG := Nat.two_pow_pos
        (spec.targetExponent (totalExponent m e) - min e spec.minExponent).toNat
    have key {Y : Int} := natAbs_sub_le (Y := Y) hG hc
    have tie {Y : Int} := tie_of_natAbs_sub_eq (Y := Y) hG hc
    refine ⟨?_, fun heq hne => toNat_pack_ofRounded_mod_two (rneDiv_even_of_tie ?_)⟩
    · cases s
      · have := key hg'; simp only [Sign.apply]; lia
      · exact key hg
    · cases s
      · simp only [Sign.apply] at heq hne
        exact tie hg' (by lia) (by lia)
      · exact tie hg hne heq
  · simp [toDyadic?] at hr

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/-- `round` produces a finite float (which may still be out of range). -/
theorem isFinite_round {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    (round spec s m e).isFinite = true := by
  have h : RoundData spec m e _ _ := ⟨hm, rfl, rfl⟩
  rw [h.round_eq]; unfold ofRounded
  repeat' split
  all_goals rfl

/-- `s.apply m * 2 ^ (-e)` is negative exactly if `s` is negative. -/
theorem ofIntWithPrec_neg_iff {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    Dyadic.ofIntWithPrec (s.apply m) e < 0 ↔ s = .negative := by
  rw [← Dyadic.ofIntWithPrec_zero (i := e), Dyadic.ofIntWithPrec_lt_ofIntWithPrec_iff]
  cases s <;> simp [Sign.apply] <;> lia

/-- Zero rounds to positive zero. -/
@[simp] theorem unpack_pack_ofDyadic_zero :
    unpack spec (pack spec (ofDyadic spec 0)) = .zero .positive := unpack_pack_zero

/-- Packing and unpacking the rounding of `s.apply m * 2 ^ e`. -/
theorem unpack_pack_ofDyadic_ofIntWithPrec {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    unpack spec (pack spec (ofDyadic spec (.ofIntWithPrec (s.apply m) (-e)))) =
      if (Dyadic.ofIntWithPrec (s.apply m) (-e)).abs < overflowThreshold spec then
        round spec s m e
      else .infinity s := by
  rw [ofDyadic_ofIntWithPrec hm, unpack_pack_round hm, abs_ofIntWithPrec_apply]

/-- Rounding never produces `NaN`. -/
theorem isNaN_unpack_pack_ofDyadic (d : Dyadic) :
    (unpack spec (pack spec (ofDyadic spec d))).isNaN = false := by
  by_cases hd : d = 0
  · subst hd; simp [isNaN]
  · obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
    rw [ofDyadic_ofIntWithPrec hm]; exact isNaN_unpack_pack_round hm

/-- A dyadic number rounds to a finite float exactly if its absolute value is below the overflow
threshold. -/
theorem isFinite_unpack_pack_ofDyadic_iff (d : Dyadic) :
    (unpack spec (pack spec (ofDyadic spec d))).isFinite = true ↔
        d.abs < overflowThreshold spec := by
  by_cases hd : d = 0
  · subst hd
    simp only [unpack_pack_ofDyadic_zero]
    have := overflowThreshold_pos (spec := spec)
    simp only [Dyadic.abs]; split <;> simp [isFinite] <;> grind
  · obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
    rw [unpack_pack_ofDyadic_ofIntWithPrec hm]
    split
    · simp_all [isFinite_round hm]
    · simp_all [isFinite]

/-- Dyadic numbers at least the overflow threshold round to positive infinity. -/
theorem unpack_pack_ofDyadic_of_le (d : Dyadic) (h : overflowThreshold spec ≤ d) :
    unpack spec (pack spec (ofDyadic spec d)) = .infinity .positive := by
  have hpos := overflowThreshold_pos (spec := spec)
  have hd : d ≠ 0 := by intro h'; subst h'; grind
  obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
  have hs : s = .positive := by
    cases s
    · have := (ofIntWithPrec_neg_iff (e := -e) hm).2 rfl; grind
    · rfl
  subst hs
  rw [unpack_pack_ofDyadic_ofIntWithPrec hm, ite_eq_right]
  rw [abs_ofIntWithPrec_apply]; simp only [Sign.apply] at h; grind

/-- Dyadic numbers at most minus the overflow threshold round to negative infinity. -/
theorem unpack_pack_ofDyadic_of_le_neg (d : Dyadic) (h : d ≤ -overflowThreshold spec) :
    unpack spec (pack spec (ofDyadic spec d)) = .infinity .negative := by
  have hpos := overflowThreshold_pos (spec := spec)
  have hd : d ≠ 0 := by intro h'; subst h'; grind
  obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
  have hs : s = .negative := by
    cases s
    · rfl
    · have : 0 ≤ Dyadic.ofIntWithPrec (Sign.positive.apply m) (-e) := by
        rw [← Dyadic.ofIntWithPrec_zero (i := -e), Dyadic.ofIntWithPrec_le_ofIntWithPrec_iff]
        simp [Sign.apply]
      grind
  subst hs
  rw [unpack_pack_ofDyadic_ofIntWithPrec hm, ite_eq_right]
  rw [abs_ofIntWithPrec_apply]
  have : Dyadic.ofIntWithPrec (Sign.negative.apply m) (-e) = -Dyadic.ofIntWithPrec m (-e) := by
    simp [Sign.apply, Dyadic.neg_ofIntWithPrec]
  rw [this] at h; grind

/--
The rounding of `d` is at least as near to `d` as any finite float, and if another finite float
is equally near, then the encoding of the rounding is even.
-/
theorem near_ofDyadic (d : Dyadic) {r : Dyadic}
    (hr : (unpack spec (pack spec (ofDyadic spec d))).toDyadic? = some r)
    {y : UnpackedFloat} (hy : IsValid spec y) (hy' : y.isFinite = true) {a : Dyadic}
    (ha : y.toDyadic? = some a) :
    (d - r).abs ≤ (d - a).abs ∧
      ((d - r).abs = (d - a).abs → a ≠ r → (pack spec (ofDyadic spec d)).toNat % 2 = 0) := by
  by_cases hd : d = 0
  · subst hd
    simp only [unpack_pack_ofDyadic_zero, toDyadic?, Option.some.injEq] at hr
    subst hr
    refine ⟨?_, fun _ _ => ?_⟩
    · have := Dyadic.abs_nonneg (0 - a)
      simp only [Dyadic.abs] at this ⊢; grind
    · simp [ofDyadic_zero, pack, packedZero, toNat_packComponents_mod_two]
  · obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
    rw [ofDyadic_ofIntWithPrec hm] at hr ⊢
    exact near_round hm hr hy hy' ha

/-- Rounding the value of a finite float other than zero gives that float. -/
theorem ofDyadic_of_toDyadic?_eq_some {x : UnpackedFloat} (hx : IsValid spec x) {a : Dyadic}
    (ha : x.toDyadic? = some a) (h0 : a ≠ 0) : ofDyadic spec a = x := by
  match x, hx, ha with
  | .zero _, _, ha => simp [toDyadic?] at ha; exact absurd ha.symm h0
  | .finite s m e hm, hx, ha =>
    simp only [toDyadic?, Option.some.injEq] at ha
    subst ha
    rw [ofDyadic_ofIntWithPrec hm, round_of_isValid hm hx.1]

/-- Rounding the value of a valid finite float gives a float with the same value. -/
theorem toDyadic?_unpack_pack_ofDyadic {x : UnpackedFloat} (hx : IsValid spec x) {a : Dyadic}
    (ha : x.toDyadic? = some a) :
    (unpack spec (pack spec (ofDyadic spec a))).toDyadic? = some a := by
  by_cases h0 : a = 0
  · subst h0; simp [toDyadic?]
  · rw [ofDyadic_of_toDyadic?_eq_some hx ha h0, unpack_pack_of_isValid hx, ha]

/-! ### Negation -/

theorem ofRounded_neg {s : Sign} {R : Nat} {E : Int} :
    ofRounded spec (-s) R E = (ofRounded spec s R E).neg := by
  unfold ofRounded
  repeat' split
  all_goals rfl

/-- `round` commutes with negation of the sign. -/
theorem round_neg {s : Sign} {m : Nat} {e : Int} (hm : 0 < m) :
    round spec (-s) m e = (round spec s m e).neg := by
  have h : RoundData spec m e _ _ := ⟨hm, rfl, rfl⟩
  rw [h.round_eq, h.round_eq, ofRounded_neg]

/-- Rounding commutes with negation, away from zero. -/
theorem unpack_pack_ofDyadic_neg {d : Dyadic} (hd : d ≠ 0) :
    unpack spec (pack spec (ofDyadic spec (-d))) =
        (unpack spec (pack spec (ofDyadic spec d))).neg := by
  · obtain ⟨s, m, e, hm, rfl⟩ := exists_eq_ofIntWithPrec d hd
    have : -Dyadic.ofIntWithPrec (s.apply m) (-e) = .ofIntWithPrec ((-s).apply m) (-e) := by
      rw [Dyadic.neg_ofIntWithPrec, Sign.apply_neg]
    rw [this, unpack_pack_ofDyadic_ofIntWithPrec hm, unpack_pack_ofDyadic_ofIntWithPrec hm,
      abs_ofIntWithPrec_apply, abs_ofIntWithPrec_apply, round_neg hm]
    split <;> rfl

/-! ### Monotonicity -/

theorem le_infinity_positive {f : UnpackedFloat} (hf : f.isNaN = false) :
    f.le (.infinity .positive) = true := by
  cases f with
  | notANumber => simp [isNaN] at hf
  | infinity s => cases s <;> rfl
  | zero => rfl
  | finite s => cases s <;> rfl

/-- Negative infinity is at most every float other than `NaN`. -/
theorem infinity_negative_le {f : UnpackedFloat} (hf : f.isNaN = false) :
    (UnpackedFloat.infinity .negative).le f = true := by
  cases f with
  | notANumber => simp [isNaN] at hf
  | infinity s => cases s <;> rfl
  | zero => rfl
  | finite s => cases s <;> rfl

/-- Rounding is monotone. -/
theorem le_unpack_pack_ofDyadic {d₁ d₂ : Dyadic} (h : d₁ ≤ d₂) :
    (unpack spec (pack spec (ofDyadic spec d₁))).le (unpack spec (pack spec (ofDyadic spec d₂))) =
      true := by
  have hpos := overflowThreshold_pos (spec := spec)
  have hn₁ := isNaN_unpack_pack_ofDyadic (spec := spec) d₁
  have hn₂ := isNaN_unpack_pack_ofDyadic (spec := spec) d₂
  have hv₁ := unpack_isValid spec (pack spec (ofDyadic spec d₁))
  have hv₂ := unpack_isValid spec (pack spec (ofDyadic spec d₂))
  have hf₁ := isFinite_unpack_pack_ofDyadic_iff (spec := spec) d₁
  have hf₂ := isFinite_unpack_pack_ofDyadic_iff (spec := spec) d₂
  by_cases h₁ : d₁.abs < overflowThreshold spec
  · by_cases h₂ : d₂.abs < overflowThreshold spec
    · have hf₁' := hf₁.2 h₁
      have hf₂' := hf₂.2 h₂
      obtain ⟨r₁, hr₁⟩ : ∃ r, (unpack spec (pack spec (ofDyadic spec d₁))).toDyadic? = some r := by
        cases hc : (unpack spec (pack spec (ofDyadic spec d₁))).toDyadic? with
        | none => rw [toDyadic?_eq_none_iff] at hc; simp_all
        | some r => exact ⟨r, rfl⟩
      obtain ⟨r₂, hr₂⟩ : ∃ r, (unpack spec (pack spec (ofDyadic spec d₂))).toDyadic? = some r := by
        cases hc : (unpack spec (pack spec (ofDyadic spec d₂))).toDyadic? with
        | none => rw [toDyadic?_eq_none_iff] at hc; simp_all
        | some r => exact ⟨r, rfl⟩
      have hle : r₁ ≤ r₂ := by
        by_cases hd : d₁ = d₂
        · subst hd; rw [hr₁] at hr₂; cases hr₂; exact Dyadic.le_refl _
        · have n₁ := (near_ofDyadic d₁ hr₁ hv₂ hf₂' hr₂).1
          have n₂ := (near_ofDyadic d₂ hr₂ hv₁ hf₁' hr₁).1
          have hlt : d₁ < d₂ := by grind
          simp only [Dyadic.abs] at n₁ n₂
          grind
      rw [le_eq_true_iff hv₁ hv₂ hf₁' hf₂',
        ← Dyadic.ofIntWithPrec_le_ofIntWithPrec_iff (p := -spec.minExponent)]
      rw [toDyadic?_eq_some_intVal hv₁ hf₁', Option.some.injEq] at hr₁
      rw [toDyadic?_eq_some_intVal hv₂ hf₂', Option.some.injEq] at hr₂
      rw [hr₁, hr₂]; exact hle
    · have : overflowThreshold spec ≤ d₂ ∨ d₂ ≤ -overflowThreshold spec := by
        simp only [Dyadic.abs] at h₂; grind
      rcases this with h₂' | h₂'
      · rw [unpack_pack_ofDyadic_of_le d₂ h₂']; exact le_infinity_positive hn₁
      · have : d₁ ≤ -overflowThreshold spec := by grind
        rw [unpack_pack_ofDyadic_of_le_neg d₁ this]; exact infinity_negative_le hn₂
  · have : overflowThreshold spec ≤ d₁ ∨ d₁ ≤ -overflowThreshold spec := by
      simp only [Dyadic.abs] at h₁; grind
    rcases this with h₁' | h₁'
    · rw [unpack_pack_ofDyadic_of_le d₁ h₁', unpack_pack_ofDyadic_of_le d₂ (by grind)]; rfl
    · rw [unpack_pack_ofDyadic_of_le_neg d₁ h₁']; exact infinity_negative_le hn₂

end Float.Model.UnpackedFloat
