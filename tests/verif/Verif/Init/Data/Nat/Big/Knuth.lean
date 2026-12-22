module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Init.Data.Nat.Big
public import Verif.Init.Data.Nat.Big.Basic

/-! Arithmetic facts behind Knuth's algorithm D, ported from the `mpn_model` proof. -/

namespace Lean.Runtime.Big

public abbrev base : Nat := 18446744073709551616
public theorem base_eq : base = 18446744073709551616 := rfl

namespace KnuthD


/-- Knuth 4.3.1 Theorem A: the trial quotient digit is never too small. -/
public theorem le_qhat {u v P : Nat} (hP : 0 < P) (hv : 0 < v / P) :
    u / v ≤ (u / P) / (v / P) := by
  calc u / v ≤ u / (P * (v / P)) :=
        Nat.div_le_div_left (Nat.mul_div_le v P) (Nat.mul_pos hP hv)
    _ = u / P / (v / P) := (Nat.div_div_eq_div_mul u P (v / P)).symm

/--
Knuth 4.3.1 exercise 19: when step D3's test fires, the trial digit really is
too big, so decrementing it cannot undershoot the true quotient digit.
-/
public theorem lt_of_test {b k vtop vsnd vrest u u2 u3 ulow qhat rhat : Nat}
    (hu : u = u2 * b ^ (k+1) + u3 * b ^ k + ulow) (hulow : ulow < b ^ k)
    (hu2 : u2 = qhat * vtop + rhat)
    (hfire : b * rhat + u3 < qhat * vsnd) :
    u < qhat * ((vtop * b + vsnd) * b ^ k + vrest) := by
  have hpow : b ^ (k+1) = b ^ k * b := Nat.pow_succ b k
  calc u = u2 * (b ^ k * b) + u3 * b ^ k + ulow := by rw [hu, hpow]
    _ < qhat * vtop * (b ^ k * b) + (b * rhat + u3 + 1) * b ^ k := by
        rw [hu2]; have : (qhat * vtop + rhat) * (b ^ k * b) + u3 * b ^ k + b ^ k
            = qhat * vtop * (b ^ k * b) + (b * rhat + u3 + 1) * b ^ k := by grind
        omega
    _ ≤ qhat * vtop * (b ^ k * b) + (qhat * vsnd) * b ^ k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = qhat * ((vtop * b + vsnd) * b ^ k) := by grind
    _ ≤ qhat * ((vtop * b + vsnd) * b ^ k + vrest) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/--
The converse: when step D3's test fails, the trial digit is at most one too big,
which is exactly what makes the single add-back of step D6 enough. Only
`1 ≤ vtop` and `qhat < b` are needed, not the full normalization.
-/
public theorem le_succ_of_not_test {b k vtop vsnd vrest u u2 u3 ulow qhat rhat : Nat}
    (hu : u = u2 * b ^ (k+1) + u3 * b ^ k + ulow)
    (hu2 : u2 = qhat * vtop + rhat)
    (hvrest : vrest < b ^ k) (hvtop : 1 ≤ vtop) (hqhat : qhat < b)
    (hfail : qhat * vsnd ≤ b * rhat + u3) :
    qhat * ((vtop * b + vsnd) * b ^ k + vrest)
      ≤ u + ((vtop * b + vsnd) * b ^ k + vrest) := by
  -- `qhat` times the divisor's leading part already fits under `u`
  have hmain : qhat * ((vtop * b + vsnd) * b ^ k) ≤ u := by
    calc qhat * ((vtop * b + vsnd) * b ^ k)
        = qhat * vtop * (b ^ k * b) + (qhat * vsnd) * b ^ k := by grind
      _ ≤ qhat * vtop * (b ^ k * b) + (b * rhat + u3) * b ^ k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hfail) _
      _ = u2 * (b ^ k * b) + u3 * b ^ k := by grind
      _ ≤ u := by grind
  -- and the low part of the divisor that this ignores is itself below the divisor
  have hslack : qhat * vrest ≤ (vtop * b + vsnd) * b ^ k + vrest := by
    have h1 : qhat * vrest ≤ b * b ^ k := Nat.mul_le_mul (by omega) (by omega)
    have h2 : b * b ^ k ≤ (vtop * b + vsnd) * b ^ k := by
      refine Nat.mul_le_mul_right _ ?_
      calc b = 1 * b := (Nat.one_mul b).symm
        _ ≤ vtop * b := Nat.mul_le_mul_right b hvtop
        _ ≤ vtop * b + vsnd := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_right _ _)
  grind

/-!
Restated against the divisor `v` and the true quotient digit `u / v`, which is
the form the loop proof consumes: after step D3 the trial digit is either exact
or one too big, and every decrement it performs is justified.
-/

/-- A trial digit whose test fires is strictly above the true quotient digit. -/
public theorem div_lt_of_test {b k vtop vsnd vrest v u u2 u3 ulow qhat rhat : Nat}
    (hv : v = (vtop * b + vsnd) * b ^ k + vrest) (hvpos : 0 < v)
    (hu : u = u2 * b ^ (k+1) + u3 * b ^ k + ulow) (hulow : ulow < b ^ k)
    (hu2 : u2 = qhat * vtop + rhat)
    (hfire : b * rhat + u3 < qhat * vsnd) :
    u / v < qhat :=
  (Nat.div_lt_iff_lt_mul hvpos).mpr <| by
    have := lt_of_test (vrest := vrest) hu hulow hu2 hfire
    rw [hv]; omega

/-- A trial digit whose test fails is at most one above the true quotient digit. -/
public theorem le_succ_div_of_not_test {b k vtop vsnd vrest v u u2 u3 ulow qhat rhat : Nat}
    (hv : v = (vtop * b + vsnd) * b ^ k + vrest) (hvpos : 0 < v)
    (hu : u = u2 * b ^ (k+1) + u3 * b ^ k + ulow)
    (hu2 : u2 = qhat * vtop + rhat)
    (hvrest : vrest < b ^ k) (hvtop : 1 ≤ vtop) (hqhat : qhat < b)
    (hfail : qhat * vsnd ≤ b * rhat + u3) :
    qhat ≤ u / v + 1 := by
  have hle : qhat * v ≤ u + v := by
    have := le_succ_of_not_test (vsnd := vsnd) hu hu2 hvrest hvtop hqhat hfail
    rw [hv]; omega
  rcases qhat with _ | m
  · exact Nat.zero_le _
  · have hm : m * v ≤ u := by
      have : (m+1) * v = m * v + v := by grind
      omega
    have := (Nat.le_div_iff_mul_le hvpos).mpr hm
    omega

end KnuthD

public theorem q_le_of_inv {q r vtop u2 : Nat} (hinv : u2 = q * vtop + r)
    (hu2 : u2 ≤ vtop * base + (base - 1)) (hnorm : base ≤ 2 * vtop) : q ≤ base + 1 := by
  rcases Nat.lt_or_ge q (base + 2) with h | h
  · omega
  · exfalso
    have h1 : (base + 2) * vtop ≤ q * vtop := Nat.mul_le_mul_right _ h
    simp only [base_eq] at *
    omega

/-- The correction test of `recheck` in terms of the values of its digits. -/
public theorem recheck_test_iff (dn2 nu q r : UInt64) (p : UInt64 × UInt64) (hp : p = mulAdd q dn2 0 0) :
    ((q != 0 && (decide (r < p.2) || r == p.2 && decide (nu < p.1))) = true) ↔
      base * r.toNat + nu.toNat < q.toNat * dn2.toNat := by
  have h1 := toNat_mulAdd_fst q dn2 0 0
  have h2 := toNat_mulAdd_snd q dn2 0 0
  rw [← hp] at h1 h2
  simp only [UInt64.toNat_zero, Nat.add_zero] at h1 h2
  have hq0 : q.toNat = 0 → q.toNat * dn2.toNat = 0 := fun h => by rw [h, Nat.zero_mul]
  have hP := Nat.div_add_mod (q.toNat * dn2.toNat) (2 ^ 64)
  have hm := Nat.mod_lt (q.toNat * dn2.toNat) (show 0 < 2 ^ 64 by decide)
  have := r.toNat_lt; have := nu.toNat_lt
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, h1, h2, UInt64.toNat_zero]
  generalize q.toNat * dn2.toNat = P at *
  simp only [base_eq]
  have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  constructor
  · rintro ⟨hq, h | ⟨h, h'⟩⟩ <;> omega
  · intro h
    refine ⟨fun h0 => by have := hq0 h0; omega, ?_⟩
    omega

public theorem toNat_pred32 {q : UInt64} (h : 0 < q.toNat) : (q - 1).toNat = q.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp

/-- `addc r d 0` as the sum `r + d`, with a zero carry exactly if the sum fits in a digit. -/
public theorem addc_sum (r d : UInt64) :
    (addc r d 0).1.toNat = (r.toNat + d.toNat) % base ∧ (addc r d 0).2.toNat = (r.toNat + d.toNat) / base := by
  rw [toNat_addc_fst, toNat_addc_snd]; simp

public theorem recheck_spec (dn1 dn2 nu : UInt64) (k vrest ulow u2 V U : Nat)
    (hV : V = (dn1.toNat * base + dn2.toNat) * base ^ k + vrest)
    (hU : U = u2 * base ^ (k+1) + nu.toNat * base ^ k + ulow)
    (hnorm : base ≤ 2 * dn1.toNat)
    (hvrest : vrest < base ^ k) (hulow : ulow < base ^ k)
    (q r : UInt64) (hinv : u2 = q.toNat * dn1.toNat + r.toNat) (hle : U / V ≤ q.toNat) :
    U / V ≤ (recheck q r dn1 dn2 nu).toNat ∧ (recheck q r dn1 dn2 nu).toNat ≤ U / V + 1 := by
  have hvtop1 : 1 ≤ dn1.toNat := by simp only [base_eq] at hnorm; omega
  have hd1 : dn1.toNat < base := dn1.toNat_lt_size
  have hd2 : dn2.toNat < base := dn2.toNat_lt_size
  have hVpos : 0 < V := by
    have h1 : 1 * base ^ k ≤ (dn1.toNat * base + dn2.toNat) * base ^ k :=
      Nat.mul_le_mul_right _ (by simp only [base_eq] at hvtop1 ⊢; omega)
    have : 0 < base ^ k := Nat.pow_pos (by simp)
    omega
  fun_induction recheck q r dn1 dn2 nu with
  | case1 q r p hfire s hs ih =>
    have hr := r.toNat_lt_size
    have hdec : U / V < q.toNat :=
      KnuthD.div_lt_of_test hV hVpos hU hulow hinv ((recheck_test_iff dn2 nu q r p rfl).mp hfire)
    have hqpos : 0 < q.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hdec
    have hqp : (q - 1).toNat = q.toNat - 1 := toNat_pred32 hqpos
    obtain ⟨hs1, hs2⟩ := addc_sum r dn1
    have hs0 : s.2.toNat = 0 := by
      have : s.2 = 0 := by simpa using hs
      rw [this]; rfl
    have hrn : s.1.toNat = r.toNat + dn1.toNat := by
      simp only [s] at hs0 ⊢
      rw [hs1]; rw [hs2] at hs0
      simp only [base_eq] at hs0 ⊢; omega
    refine ih ?_ (by rw [hqp]; exact Nat.le_pred_of_lt hdec)
    obtain ⟨m, hm⟩ : ∃ m, q.toNat = m + 1 := ⟨q.toNat - 1, (Nat.succ_pred_eq_of_pos hqpos).symm⟩
    rw [hrn, hqp, hm]
    rw [hm] at hinv
    grind
  | case2 q r p hfire s hs =>
    have hr := r.toNat_lt_size
    have hdec : U / V < q.toNat :=
      KnuthD.div_lt_of_test hV hVpos hU hulow hinv ((recheck_test_iff dn2 nu q r p rfl).mp hfire)
    have hqpos : 0 < q.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hdec
    have hqn : (q - 1).toNat = q.toNat - 1 := toNat_pred32 hqpos
    obtain ⟨-, hs2⟩ := addc_sum r dn1
    have hrbig : base ≤ r.toNat + dn1.toNat := by
      have h0 : s.2 ≠ 0 := by simpa using hs
      have : s.2.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      simp only [s] at this
      rw [hs2] at this
      simp only [base_eq] at this ⊢; omega
    have hinv' : u2 = (q.toNat - 1) * dn1.toNat + (r.toNat + dn1.toNat) := by
      obtain ⟨m, hm⟩ : ∃ m, q.toNat = m + 1 := ⟨q.toNat - 1, (Nat.succ_pred_eq_of_pos hqpos).symm⟩
      rw [hm]
      rw [hm] at hinv
      grind
    have hqsmall : q.toNat - 1 < base := by have : q.toNat < base := q.toNat_lt_size; omega
    refine ⟨by rw [hqn]; exact Nat.le_pred_of_lt hdec, ?_⟩
    rw [hqn]
    refine KnuthD.le_succ_div_of_not_test hV hVpos hU hinv' hvrest hvtop1 hqsmall ?_
    calc (q.toNat - 1) * dn2.toNat ≤ (base - 1) * (base - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ base * (r.toNat + dn1.toNat) := by
          have h1 : base * base ≤ base * (r.toNat + dn1.toNat) := Nat.mul_le_mul_left _ hrbig
          simp only [base_eq] at h1 ⊢; omega
      _ ≤ base * (r.toNat + dn1.toNat) + nu.toNat := Nat.le_add_right _ _
  | case3 q r p hfail =>
    have hf1 : q.toNat < base := q.toNat_lt_size
    have hf2 : q.toNat * dn2.toNat ≤ base * r.toNat + nu.toNat := by
      have := mt (recheck_test_iff dn2 nu q r p rfl).mpr (by simpa using hfail)
      omega
    exact ⟨hle, KnuthD.le_succ_div_of_not_test hV hVpos hU hinv hvrest hvtop1 hf1 hf2⟩

end Lean.Runtime.Big
