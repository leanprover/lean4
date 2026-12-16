/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import Init.Data.Dyadic.Basic
import Init.Data.Float.Model
import Init.Data.Dyadic.Lemmas
import Init.ByCases
import Init.Data.Int.Compare
import Init.Data.Int.OfNat
import Init.Data.Nat.Compare
import Init.Data.Nat.Mod
import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# Unpacked floats and their values

This file supports `Init.Data.Float.Dyadic.Basic`, which gives the value of a finite `Float` or
`Float32` as a dyadic rational. It relates core's `unpack` and `pack` for a `Float.Model.Format`
to the dyadic values of the unpacked floats, and shows that `UnpackedFloat.compare` compares
these values.

The finite floats that `unpack` produces are in canonical form (`UnpackedFloat.IsCanonical`): their
exponent is at least `spec.minExponent`, and their mantissa has `spec.mantissaBits` bits unless
they are subnormal. Their values are integer multiples of `2 ^ spec.minExponent`, and
`UnpackedFloat.intVal` is that integer.

All declarations here are private implementation details. `Init.Data.Float.Dyadic.Basic` and
`Init.Data.Float.Dyadic.UnpackedRound` use them through `import all`.
-/

namespace Float.Model

namespace Format

/-- The largest exponent of a finite float in canonical form for the given `Format`. -/
def maxExponent (spec : Format) : Int :=
  2 ^ spec.exponentBits - 2 - spec.exponentBias - spec.mantissaBitsWithoutImplicit

/-- The number of bits of the mantissa, including the implicit bit. -/
theorem mantissaBits_eq (spec : Format) :
    spec.mantissaBits = spec.mantissaBitsWithoutImplicit + 1 := by
  simp [mantissaBits, Nat.add_comm]

/-- The exponent bias plus one is `2 ^ (spec.exponentBits - 1)`. -/
theorem exponentBias_add_one (spec : Format) :
    spec.exponentBias + 1 = 2 ^ (spec.exponentBits - 1) := by
  have := Nat.one_le_two_pow (n := spec.exponentBits - 1)
  simp only [exponentBias]; lia

/-- `2 ^ spec.exponentBits` is twice `2 ^ (spec.exponentBits - 1)`. -/
theorem two_pow_exponentBits (spec : Format) :
    2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
  have := spec.he
  rw [← Nat.pow_succ']; congr 1; lia

/-- The smallest exponent, in terms of the exponent bias. -/
theorem minExponent_eq (spec : Format) :
    spec.minExponent = 1 - (spec.exponentBias : Int) - spec.mantissaBitsWithoutImplicit := by
  have := spec.exponentBias_add_one
  simp only [minExponent, mantissaBits]; lia

/-- The smallest exponent is below the largest one. -/
theorem minExponent_lt_maxExponent (spec : Format) : spec.minExponent < spec.maxExponent := by
  have h₁ := spec.exponentBias_add_one
  have h₂ := spec.two_pow_exponentBits
  have h₃ := Nat.one_lt_two_pow (n := spec.exponentBits - 1) (by have := spec.he; lia)
  rw [minExponent_eq, maxExponent]; lia

/-- There are at least two biased exponents. -/
theorem one_lt_two_pow_exponentBits (spec : Format) : 1 < 2 ^ spec.exponentBits :=
  Nat.one_lt_two_pow (by have := spec.he; lia)

end Format

namespace UnpackedFloat

/-! ### Canonical forms -/

/--
The pair `(m, e)` is the mantissa and exponent of a finite float in canonical form for `spec`,
not taking into account the upper bound on the exponent: the exponent is at least
`spec.minExponent`, the mantissa has at most `spec.mantissaBits` bits, and it has exactly that many
unless the exponent is `spec.minExponent`.
-/
structure IsCanonical (spec : Format) (m : Nat) (e : Int) : Prop where
  /-- The exponent is at least the smallest exponent. -/
  minExponent_le : spec.minExponent ≤ e
  /-- The mantissa has at most `spec.mantissaBits` bits. -/
  lt_two_pow : m < 2 ^ spec.mantissaBits
  /-- The mantissa has exactly `spec.mantissaBits` bits, unless the float is subnormal. -/
  eq_or_le : e = spec.minExponent ∨ 2 ^ spec.mantissaBitsWithoutImplicit ≤ m

/--
The unpacked float `f` is one that `unpack spec` can produce: a finite float in canonical form
whose exponent is at most `spec.maxExponent`, or a zero, an infinity or `NaN`.
-/
def IsValid (spec : Format) : UnpackedFloat → Prop
  | .finite _ m e _ => IsCanonical spec m e ∧ e ≤ spec.maxExponent
  | _ => True

/-! ### Packing and unpacking -/

theorem unpackSign_packComponents {spec : Format} {sign exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  have : i = 0 := by lia
  subst this
  simp only [unpackSign, packComponents, BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append, ite_eq_right (by lia), BitVec.getLsbD_append, ite_eq_right (by lia)]
  simp [BitVec.getLsbD_eq_getElem]

/-- `Sign.ofBitVec` is a left inverse of `Sign.toBitVec`. -/
@[simp] theorem Sign.ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

/-- Every unpacked float is valid: finite ones are in canonical form and in range. -/
theorem unpack_isValid (spec : Format)
    (b : BitVec spec.numBits) : IsValid spec (unpack spec b) := by
  have hb := spec.exponentBias_add_one
  have hw := spec.two_pow_exponentBits
  have hE := BitVec.isLt (unpackExponent b)
  have hM := BitVec.isLt (unpackMantissa b)
  unfold unpack
  simp only
  split
  · split <;> trivial
  · rename_i h₁
    split
    · split
      · trivial
      · rename_i h₂ _
        refine ⟨⟨?_, ?_, Or.inl ?_⟩, ?_⟩
        · simp [Format.minExponent_eq, BitVec.toNat_eq.1 h₂] <;> lia
        · rw [Format.mantissaBits_eq, Nat.pow_succ]; lia
        · simp [Format.minExponent_eq, BitVec.toNat_eq.1 h₂] <;> lia
        · simp only [BitVec.toNat_eq.1 h₂, Format.maxExponent]
          have := Nat.one_lt_two_pow (n := spec.exponentBits - 1) (by have := spec.he; lia)
          simp; lia
    · rename_i h₂
      have h₁' : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
        intro h; apply h₁; rw [BitVec.neg_one_eq_allOnes]
        exact BitVec.eq_of_toNat_eq (by simp [h])
      have h₂' : (unpackExponent b).toNat ≠ 0 := fun h => h₂ (BitVec.eq_of_toNat_eq (by simp [h]))
      refine ⟨⟨?_, ?_, Or.inr ?_⟩, ?_⟩
      · rw [Format.minExponent_eq]; lia
      · rw [BitVec.toNat_append_eq_mul_add, Format.mantissaBits_eq, Nat.pow_succ]; simp; lia
      · rw [BitVec.toNat_append_eq_mul_add]; simp
      · rw [Format.maxExponent]; lia

end UnpackedFloat

end Float.Model

namespace Float.Model.UnpackedFloat

/-! ### Unpacking a packed float -/

theorem log2_add_one_eq_mantissaBits_iff {spec : Format} {m : Nat} (hm : 0 < m)
    (h : m < 2 ^ spec.mantissaBits) :
    m.log2 + 1 = spec.mantissaBits ↔ 2 ^ spec.mantissaBitsWithoutImplicit ≤ m := by
  rw [Format.mantissaBits_eq] at h ⊢
  rw [Nat.add_right_cancel_iff, Nat.log2_eq_iff (by lia)]
  lia

/-- Unpacking a float packed from its components. -/
theorem unpack_packComponents {spec : Format} {s : Sign} {e : BitVec spec.exponentBits}
    {m : BitVec spec.mantissaBitsWithoutImplicit} :
    unpack spec (packComponents spec s e m) =
      if e = -1#_ then (if m = 0#_ then .infinity s else .notANumber)
      else if e = 0#_ then
        if h' : m = 0#_ then .zero s
        else .finite s m.toNat
            ((e.toNat : Int) - (spec.exponentBias + spec.mantissaBitsWithoutImplicit) + 1)
          (by simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero])
      else .finite s (1#1 ++ m).toNat
          ((e.toNat : Int) - (spec.exponentBias + spec.mantissaBitsWithoutImplicit))
          (by simp) := by
  simp only [unpack, unpackMantissa_packComponents, unpackExponent_packComponents,
    unpackSign_packComponents, Sign.ofBitVec_toBitVec]

/-- A bitvector whose value is not `2 ^ w - 1` is not `-1`. -/
theorem ne_neg_one_of_toNat {w : Nat} {x : BitVec w} (h : x.toNat ≠ 2 ^ w - 1) : x ≠ -1#w := by
  rw [BitVec.neg_one_eq_allOnes]; intro h'; apply h; simp [h']

/-- A bitvector whose value is not `0` is not `0`. -/
theorem ne_zero_of_toNat {w : Nat} {x : BitVec w} (h : x.toNat ≠ 0) : x ≠ 0#w := by
  intro h'; apply h; simp [h']

/-- Packing and unpacking a signed zero gives it back. -/
@[simp] theorem unpack_pack_zero {spec : Format} {s : Sign} :
    unpack spec (pack spec (.zero s)) = .zero s := by
  have := spec.one_lt_two_pow_exponentBits
  have h : (0#spec.exponentBits) ≠ -1#_ := ne_neg_one_of_toNat (by simp; lia)
  simp [pack, packedZero, unpack_packComponents, h]

/-- Packing and unpacking a signed infinity gives it back. -/
@[simp] theorem unpack_pack_infinity {spec : Format} {s : Sign} :
    unpack spec (pack spec (.infinity s)) = .infinity s := by
  simp [pack, packedInfinity, unpack_packComponents]

/-- Packing and unpacking `NaN` gives it back. -/
@[simp] theorem unpack_pack_notANumber {spec : Format} :
    unpack spec (pack spec .notANumber) = .notANumber := by
  have := spec.hm
  have h : (1#spec.mantissaBitsWithoutImplicit <<< (spec.mantissaBitsWithoutImplicit - 1)) ≠
      0#_ := by
    apply ne_zero_of_toNat
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.one_mod_two_pow (by lia), Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by lia))]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  simp [pack, packedNaN, unpack_packComponents, h]

/-- Finite unpacked floats with equal mantissas and exponents are equal. -/
theorem finite_congr {s : Sign} {m m' : Nat} {e e' : Int} {h h'} (hm : m = m') (he : e = e') :
    UnpackedFloat.finite s m e h = .finite s m' e' h' := by
  subst hm he; rfl

/-- Packing and unpacking a finite float in canonical form gives it back if its exponent is in
range, and an infinity of the same sign otherwise. -/
theorem unpack_pack_finite {spec : Format} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hc : IsCanonical spec m e) :
    unpack spec (pack spec (.finite s m e hm)) =
      if e ≤ spec.maxExponent then .finite s m e hm else .infinity s := by
  have hb := spec.exponentBias_add_one
  have hw := spec.two_pow_exponentBits
  have hmin := spec.minExponent_eq
  have hc₁ := hc.minExponent_le
  have hc₂ := hc.lt_two_pow
  have hp := spec.mantissaBits_eq
  have hmax : spec.maxExponent = ((2 ^ spec.exponentBits : Nat) : Int) - 2 - spec.exponentBias -
      spec.mantissaBitsWithoutImplicit := by simp [Format.maxExponent]
  have hw1 := spec.one_lt_two_pow_exponentBits
  simp only [pack]
  by_cases hE : e ≤ spec.maxExponent
  · rw [ite_eq_left hE]
    have hlt : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 <
        2 ^ spec.exponentBits := by lia
    rw [ite_eq_right (by lia)]
    have hlt' := Nat.lt_of_succ_lt hlt
    by_cases hn : m.log2 + 1 = spec.mantissaBits
    · rw [ite_eq_left hn]
      have h'' := (log2_add_one_eq_mantissaBits_iff hm hc₂).1 hn
      rw [hp, Nat.pow_succ] at hc₂
      have h₁ : BitVec.ofNat spec.exponentBits
          (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat ≠ -1#_ :=
        ne_neg_one_of_toNat (by simp [Nat.mod_eq_of_lt hlt']; lia)
      have h₂ : BitVec.ofNat spec.exponentBits
          (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat ≠ 0#_ :=
        ne_zero_of_toNat (by simp [Nat.mod_eq_of_lt hlt']; lia)
      simp only [unpack_packComponents, h₁, h₂, ite_false]
      apply finite_congr
      · rw [BitVec.toNat_append_eq_mul_add]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_sub_mod h'',
          Nat.mod_eq_of_lt (show m - 2 ^ spec.mantissaBitsWithoutImplicit < _ by lia)]
        simp; lia
      · simp [Nat.mod_eq_of_lt hlt']; lia
    · rw [ite_eq_right hn]
      have h'' : m < 2 ^ spec.mantissaBitsWithoutImplicit :=
        Nat.lt_of_not_le fun h => hn ((log2_add_one_eq_mantissaBits_iff hm hc₂).2 h)
      have he : e = spec.minExponent := hc.eq_or_le.resolve_right (by lia)
      have h₁ : (0#spec.exponentBits) ≠ -1#_ := ne_neg_one_of_toNat (by simp; lia)
      have h₂ : BitVec.ofNat spec.mantissaBitsWithoutImplicit m ≠ 0#_ :=
        ne_zero_of_toNat (by simp [Nat.mod_eq_of_lt h'']; lia)
      simp only [unpack_packComponents, h₁, h₂, ite_false, ite_true, dite_false]
      apply finite_congr
      · simp [Nat.mod_eq_of_lt h'']
      · simp; lia
  · rw [ite_eq_right hE, ite_eq_left (by lia)]
    simp [packedInfinity, unpack_packComponents]

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-- Packing and unpacking a valid float gives it back. -/
theorem unpack_pack_of_isValid {spec : Format} {f : UnpackedFloat} (hf : IsValid spec f) :
    unpack spec (pack spec f) = f := by
  match f, hf with
  | .notANumber, _ => exact unpack_pack_notANumber
  | .infinity _, _ => exact unpack_pack_infinity
  | .zero _, _ => exact unpack_pack_zero
  | .finite .., hf => rw [unpack_pack_finite hf.1, ite_eq_left hf.2]

/-- Negation preserves validity. -/
theorem isValid_neg {spec : Format} {f : UnpackedFloat} (hf : IsValid spec f) :
    IsValid spec f.neg := by
  cases f <;> simp_all [neg, IsValid]

/-! ### The value of a float -/

/--
The value of the float as a dyadic rational, or `none` for an infinity or `NaN`. Both zeros have
value `0`.
-/
def toDyadic? : UnpackedFloat → Option Dyadic
  | .finite s m e _ => some (.ofIntWithPrec (s.apply m) (-e))
  | .zero _ => some 0
  | _ => none

/--
The value of a finite float, in units of `2 ^ spec.minExponent`. This is an integer if the float
is in canonical form for `spec`.
-/
def intVal (spec : Format) : UnpackedFloat → Int
  | .finite s m e _ => s.apply (m * 2 ^ (e - spec.minExponent).toNat : Nat)
  | _ => 0

/-- An unpacked float has a value exactly if it is finite. -/
theorem toDyadic?_eq_none_iff {f : UnpackedFloat} : f.toDyadic? = none ↔ f.isFinite = false := by
  cases f <;> simp [toDyadic?, isFinite]

/-- Applying a sign commutes with multiplication on the right. -/
theorem Sign.apply_mul (s : Sign) (a b : Int) : s.apply (a * b) = s.apply a * b := by
  cases s <;> simp [Sign.apply, Int.neg_mul]

/-- Applying the opposite sign negates. -/
theorem Sign.apply_neg (s : Sign) (a : Int) : (-s).apply a = -s.apply a := by
  cases s <;> simp [Sign.apply] <;> rfl

/-- The value of a finite valid float is its `intVal` in units of `2 ^ spec.minExponent`. -/
theorem toDyadic?_eq_some_intVal {spec : Format} {f : UnpackedFloat} (hf : IsValid spec f)
    (hfin : f.isFinite = true) :
    f.toDyadic? = some (.ofIntWithPrec (intVal spec f) (-spec.minExponent)) := by
  match f, hf, hfin with
  | .zero _, _, _ => simp [toDyadic?, intVal, Dyadic.ofIntWithPrec_zero]
  | .finite s m e _, hf, _ =>
    simp only [toDyadic?, intVal, Option.some.injEq]
    rw [Int.natCast_mul, Int.natCast_pow, Sign.apply_mul, Int.cast_ofNat_Int,
      Dyadic.ofIntWithPrec_mul_two_pow]
    congr 1
    have := hf.1.minExponent_le
    lia

/-- Negation negates the value. -/
theorem toDyadic?_neg {f : UnpackedFloat} : f.neg.toDyadic? = f.toDyadic?.map (- ·) := by
  cases f <;> simp [toDyadic?, neg, Dyadic.neg_ofIntWithPrec, Sign.apply_neg]

/-- Negation negates `intVal`. -/
theorem intVal_neg {spec : Format} {f : UnpackedFloat} : intVal spec f.neg = -intVal spec f := by
  cases f <;> simp [intVal, neg, Sign.apply_neg]

/-! ### Comparison -/

theorem mul_two_pow_lt_of_lt {spec : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h₁ : IsCanonical spec m₁ e₁) (h₂ : IsCanonical spec m₂ e₂) (he : e₁ < e₂) :
    m₁ * 2 ^ (e₁ - spec.minExponent).toNat < m₂ * 2 ^ (e₂ - spec.minExponent).toNat := by
  have hm₁ := h₁.lt_two_pow
  have hm₂ : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₂ :=
    h₂.eq_or_le.resolve_left (by have := h₁.minExponent_le; lia)
  rw [Format.mantissaBits_eq] at hm₁
  have := h₁.minExponent_le
  calc m₁ * 2 ^ (e₁ - spec.minExponent).toNat
      < 2 ^ (spec.mantissaBitsWithoutImplicit + 1) * 2 ^ (e₁ - spec.minExponent).toNat :=
        Nat.mul_lt_mul_of_pos_right hm₁ (Nat.two_pow_pos _)
    _ = 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ ((e₁ - spec.minExponent).toNat + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
    _ ≤ m₂ * 2 ^ (e₂ - spec.minExponent).toNat :=
        Nat.mul_le_mul hm₂ (Nat.pow_le_pow_right (by decide) (by lia))

/-- Multiplying both sides by a positive number does not change a comparison. -/
theorem compare_mul_right {a b c : Nat} (hc : 0 < c) : compare (a * c) (b * c) = compare a b := by
  simp only [Nat.compare_eq_ite_lt, Nat.mul_lt_mul_right hc]

/-- For floats in canonical form, comparing exponents and then mantissas compares values. -/
theorem then_compare_eq {spec : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h₁ : IsCanonical spec m₁ e₁) (h₂ : IsCanonical spec m₂ e₂) :
    (compare e₁ e₂).then (compare m₁ m₂) =
      compare (m₁ * 2 ^ (e₁ - spec.minExponent).toNat)
          (m₂ * 2 ^ (e₂ - spec.minExponent).toNat) := by
  rcases Int.lt_trichotomy e₁ e₂ with h | rfl | h
  · rw [Int.compare_eq_lt.2 h, Nat.compare_eq_lt.2 (mul_two_pow_lt_of_lt h₁ h₂ h)]; rfl
  · rw [Int.compare_eq_eq.2 rfl, compare_mul_right (Nat.two_pow_pos _)]; rfl
  · rw [Int.compare_eq_gt.2 h, Nat.compare_eq_gt.2 (mul_two_pow_lt_of_lt h₂ h₁ h)]; rfl

/-- Comparing natural numbers as integers. -/
theorem compare_natCast_natCast (a b : Nat) : compare (a : Int) (b : Int) = compare a b := by
  simp only [Int.compare_eq_ite_lt, Nat.compare_eq_ite_lt, Int.ofNat_lt]

/-- Negation reverses comparisons. -/
theorem compare_neg_neg (a b : Int) : compare (-a) (-b) = (compare a b).swap := by
  rw [Int.compare_swap]
  rcases Int.lt_trichotomy a b with h | h | h
  · rw [Int.compare_eq_gt.2 (by lia), Int.compare_eq_gt.2 h]
  · rw [Int.compare_eq_eq.2 (by lia), Int.compare_eq_eq.2 h.symm]
  · rw [Int.compare_eq_lt.2 (by lia), Int.compare_eq_lt.2 h]

/-- For finite valid floats, `UnpackedFloat.compare` compares the values. -/
theorem compare_eq_some {spec : Format} {f g : UnpackedFloat} (hf : IsValid spec f)
    (hg : IsValid spec g) (hf' : f.isFinite = true) (hg' : g.isFinite = true) :
    f.compare g = some (compare (intVal spec f) (intVal spec g)) := by
  match f, g, hf, hg, hf', hg' with
  | .zero _, .zero _, _, _, _, _ => simp [UnpackedFloat.compare, intVal]
  | .zero _, .finite s m e hm, _, _, _, _ =>
    have := Nat.mul_pos hm (Nat.two_pow_pos (e - spec.minExponent).toNat)
    simp only [intVal]
    generalize m * 2 ^ (e - spec.minExponent).toNat = N at *
    cases s <;> simp only [UnpackedFloat.compare, Sign.apply] <;>
      rw [Int.compare_eq_ite_lt] <;> split <;> first | rfl | lia | (split <;> first | rfl | lia)
  | .finite s m e hm, .zero _, _, _, _, _ =>
    have := Nat.mul_pos hm (Nat.two_pow_pos (e - spec.minExponent).toNat)
    simp only [intVal]
    generalize m * 2 ^ (e - spec.minExponent).toNat = N at *
    cases s <;> simp only [UnpackedFloat.compare, Sign.apply] <;>
      rw [Int.compare_eq_ite_lt] <;> split <;> first | rfl | lia | (split <;> first | rfl | lia)
  | .finite s₁ m₁ e₁ hm₁, .finite s₂ m₂ e₂ hm₂, hf, hg, _, _ =>
    have h₁ := Nat.mul_pos hm₁ (Nat.two_pow_pos (e₁ - spec.minExponent).toNat)
    have h₂ := Nat.mul_pos hm₂ (Nat.two_pow_pos (e₂ - spec.minExponent).toNat)
    have h := then_compare_eq hf.1 hg.1
    simp only [intVal]
    generalize m₁ * 2 ^ (e₁ - spec.minExponent).toNat = N₁ at *
    generalize m₂ * 2 ^ (e₂ - spec.minExponent).toNat = N₂ at *
    cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.compare, Sign.apply, h]
    · rw [compare_neg_neg, compare_natCast_natCast]
    · rw [Int.compare_eq_lt.2 (by lia)]
    · rw [Int.compare_eq_gt.2 (by lia)]
    · rw [compare_natCast_natCast]

/-- For finite valid floats, `UnpackedFloat.lt` is the order of the values. -/
theorem lt_eq_true_iff {spec : Format} {f g : UnpackedFloat} (hf : IsValid spec f)
    (hg : IsValid spec g) (hf' : f.isFinite = true) (hg' : g.isFinite = true) :
    f.lt g = true ↔ intVal spec f < intVal spec g := by
  simp [UnpackedFloat.lt, compare_eq_some hf hg hf' hg', Int.compare_eq_lt]

/-- For finite valid floats, `UnpackedFloat.le` is the order of the values. -/
theorem le_eq_true_iff {spec : Format} {f g : UnpackedFloat} (hf : IsValid spec f)
    (hg : IsValid spec g) (hf' : f.isFinite = true) (hg' : g.isFinite = true) :
    f.le g = true ↔ intVal spec f ≤ intVal spec g := by
  simp only [UnpackedFloat.le, compare_eq_some hf hg hf' hg', Option.any_some, Int.isLE_compare]

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-- For finite valid floats, `UnpackedFloat.beq` is equality of the values. -/
theorem beq_eq_true_iff {spec : Format} {f g : UnpackedFloat} (hf : IsValid spec f)
    (hg : IsValid spec g) (hf' : f.isFinite = true) (hg' : g.isFinite = true) :
    f.beq g = true ↔ intVal spec f = intVal spec g := by
  simp [UnpackedFloat.beq, compare_eq_some hf hg hf' hg']

end Float.Model.UnpackedFloat

namespace Float.Model.UnpackedFloat

/-- `Sign.toBitVec` is a left inverse of `Sign.ofBitVec`. -/
theorem Sign.toBitVec_ofBitVec (b : BitVec 1) : (Sign.ofBitVec b).toBitVec = b := by
  have : b = 0#1 ∨ b = 1#1 := by
    rcases b with ⟨⟨_ | _ | n, h⟩⟩
    · exact .inl rfl
    · exact .inr rfl
    · lia
  rcases this with rfl | rfl <;> rfl

/-- A bit pattern is packed from its own components. -/
theorem packComponents_unpack (spec : Format) (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b))
        (unpackExponent b) (unpackMantissa b) = b := by
  ext i hi
  simp only [packComponents, Sign.toBitVec_ofBitVec, unpackSign, unpackExponent, unpackMantissa]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
    BitVec.getLsbD_append]
  split
  · rw [BitVec.getLsbD_extractLsb']; simp [*]
  · split
    · rw [BitVec.getLsbD_extractLsb']; simp [*]; congr 1; lia
    · rw [BitVec.getLsbD_extractLsb']; simp only [Format.numBits] at hi
      simp [show i - spec.mantissaBitsWithoutImplicit - spec.exponentBits < 1 by lia]
      congr 1; lia

/-- Unpacking and packing a valid bit pattern gives it back. -/
theorem pack_unpack {spec : Format} {b : BitVec spec.numBits} (hb : spec.Valid b) :
    pack spec (unpack spec b) = b := by
  conv => rhs; rw [← packComponents_unpack spec b]
  have hbias := spec.exponentBias_add_one
  have hw := spec.two_pow_exponentBits
  have hE := BitVec.isLt (unpackExponent b)
  have hM := BitVec.isLt (unpackMantissa b)
  have hw1 := spec.one_lt_two_pow_exponentBits
  have hp := spec.mantissaBits_eq
  unfold unpack
  simp only
  split
  · rename_i h₁
    split
    · rename_i h₂
      simp [pack, packedInfinity, h₁, h₂]
    · rename_i h₂
      simp only [pack]
      rw [← hb.eq_packedNaN h₁ h₂, packComponents_unpack]
  · rename_i h₁
    have h₁' : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
      intro h; apply h₁; rw [BitVec.neg_one_eq_allOnes]
      exact BitVec.eq_of_toNat_eq (by simp [h])
    split
    · rename_i h₂
      split
      · rename_i h₃
        simp [pack, packedZero, h₂, h₃]
      · rename_i h₃
        have h₂' := BitVec.toNat_eq.1 h₂
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h₂'
        have : (unpackMantissa b).toNat.log2 + 1 ≠ spec.mantissaBits := by
          have : (unpackMantissa b).toNat ≠ 0 := fun h => h₃ (BitVec.eq_of_toNat_eq (by simp [h]))
          have := (Nat.log2_lt this).2 hM
          lia
        simp only [pack, h₂', this, ite_false]
        have := Nat.one_lt_two_pow (n := spec.exponentBits - 1) (by have := spec.he; lia)
        rw [ite_eq_right (by lia), h₂, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
    · rename_i h₂
      have h₂' : (unpackExponent b).toNat ≠ 0 := fun h => h₂ (BitVec.eq_of_toNat_eq (by simp [h]))
      have hm : (1#1 ++ unpackMantissa b).toNat = 2 ^ spec.mantissaBitsWithoutImplicit +
          (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      have hl : (1#1 ++ unpackMantissa b).toNat.log2 + 1 = spec.mantissaBits := by
        rw [hm, hp, Nat.add_right_cancel_iff, Nat.log2_eq_iff
            (by have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit; lia)]
        rw [Nat.pow_succ]; lia
      have he : ((unpackExponent b).toNat -
          (spec.exponentBias + spec.mantissaBitsWithoutImplicit : Int) +
          spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat =
              (unpackExponent b).toNat := by
        lia
      simp only [pack, hl, he, ite_true]
      rw [ite_eq_right (by lia), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hm, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hM]

end Float.Model.UnpackedFloat
