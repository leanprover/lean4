module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Div.Knuth

/-! Correctness of the word operations of `Init.Data.Nat.Big.Word` behind division: the trial
quotient digits, the two-digit estimates and their tests. -/

namespace Lean.Runtime.Big

open BigNat

/-! ## The trial quotient digit -/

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
  · rintro ⟨hq, h | ⟨h, h'⟩⟩ <;> lia
  · intro h
    refine ⟨fun h0 => by have := hq0 h0; lia, ?_⟩
    lia

public theorem toNat_pred32 {q : UInt64} (h : 0 < q.toNat) : (q - 1).toNat = q.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]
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
  have hvtop1 : 1 ≤ dn1.toNat := by simp only [base_eq] at hnorm; lia
  have hd1 : dn1.toNat < base := dn1.toNat_lt_size
  have hd2 : dn2.toNat < base := dn2.toNat_lt_size
  have hVpos : 0 < V := by
    have h1 : 1 * base ^ k ≤ (dn1.toNat * base + dn2.toNat) * base ^ k :=
      Nat.mul_le_mul_right _ (by simp only [base_eq] at hvtop1 ⊢; lia)
    have : 0 < base ^ k := Nat.pow_pos (by simp)
    lia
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
      simp only [base_eq] at hs0 ⊢; lia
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
      simp only [base_eq] at this ⊢; lia
    have hinv' : u2 = (q.toNat - 1) * dn1.toNat + (r.toNat + dn1.toNat) := by
      obtain ⟨m, hm⟩ : ∃ m, q.toNat = m + 1 := ⟨q.toNat - 1, (Nat.succ_pred_eq_of_pos hqpos).symm⟩
      rw [hm]
      rw [hm] at hinv
      grind
    have hqsmall : q.toNat - 1 < base := by have : q.toNat < base := q.toNat_lt_size; lia
    refine ⟨by rw [hqn]; exact Nat.le_pred_of_lt hdec, ?_⟩
    rw [hqn]
    refine KnuthD.le_succ_div_of_not_test hV hVpos hU hinv' hvrest hvtop1 hqsmall ?_
    calc (q.toNat - 1) * dn2.toNat ≤ (base - 1) * (base - 1) :=
          Nat.mul_le_mul (by lia) (by lia)
      _ ≤ base * (r.toNat + dn1.toNat) := by
          have h1 : base * base ≤ base * (r.toNat + dn1.toNat) := Nat.mul_le_mul_left _ hrbig
          simp only [base_eq] at h1 ⊢; lia
      _ ≤ base * (r.toNat + dn1.toNat) + nu.toNat := Nat.le_add_right _ _
  | case3 q r p hfail =>
    have hf1 : q.toNat < base := q.toNat_lt_size
    have hf2 : q.toNat * dn2.toNat ≤ base * r.toNat + nu.toNat := by
      have := mt (recheck_test_iff dn2 nu q r p rfl).mpr (by simpa using hfail)
      lia
    exact ⟨hle, KnuthD.le_succ_div_of_not_test hV hVpos hU hinv hvrest hvtop1 hf1 hf2⟩

public theorem addc_spec (x y k : UInt64) (hk : k.toNat < 2) :
    (addc x y k).1.toNat + (addc x y k).2.toNat * 2 ^ 64 = x.toNat + y.toNat + k.toNat ∧
      (addc x y k).2.toNat < 2 := by
  rw [toNat_addc_fst, toNat_addc_snd]
  have := x.toNat_lt; have := y.toNat_lt
  have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  lia

public theorem trial_spec (dn1 dn2 nu x y : UInt64) (k vrest ulow V W : Nat)
    (hV : V = (dn1.toNat * base + dn2.toNat) * base ^ k + vrest) (hvrest : vrest < base ^ k)
    (hW : W = (x.toNat * base + y.toNat) * base ^ (k+1) + nu.toNat * base ^ k + ulow)
    (hulow : ulow < base ^ k) (hnorm : base ≤ 2 * dn1.toNat) (hWV : W < V * base) :
    (trial x y nu dn1 dn2).toNat < base ∧ W / V ≤ (trial x y nu dn1 dn2).toNat ∧
      (trial x y nu dn1 dn2).toNat ≤ W / V + 1 := by
  have hvtop1 : 1 ≤ dn1.toNat := by simp only [base_eq] at hnorm; lia
  have hd1 : dn1.toNat < base := dn1.toNat_lt_size
  have hd2 : dn2.toNat < base := dn2.toNat_lt_size
  have hnu : nu.toNat < base := nu.toNat_lt_size
  have hy : y.toNat < base := y.toNat_lt_size
  have hpk : 0 < base ^ k := Nat.pow_pos (by simp)
  have hpk1 : 0 < base ^ (k+1) := Nat.pow_pos (by simp)
  have hpow : base ^ (k+1) = base ^ k * base := Nat.pow_succ base k
  have hVpos : 0 < V := by
    have h1 : 1 * base ^ k ≤ (dn1.toNat * base + dn2.toNat) * base ^ k :=
      Nat.mul_le_mul_right _ (by simp only [base_eq] at hvtop1 ⊢; lia)
    lia
  -- the low part of the divisor stays below one unit of its leading digit
  have hlowV : dn2.toNat * base ^ k + vrest < base ^ (k+1) := by
    have h1 : dn2.toNat * base ^ k ≤ (base - 1) * base ^ k := Nat.mul_le_mul_right _ (by lia)
    have h2 : (base - 1) * base ^ k + base ^ k = base ^ (k+1) := by
      rw [hpow, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (base ^ k) base]
      have : base ^ k ≤ base * base ^ k := Nat.le_mul_of_pos_left _ (by simp)
      lia
    lia
  have hVsplit : V = dn1.toNat * base ^ (k+1) + (dn2.toNat * base ^ k + vrest) := by
    rw [hV, hpow]; grind
  have hVlt : V < (dn1.toNat + 1) * base ^ (k+1) := by
    rw [hVsplit, Nat.add_mul, Nat.one_mul]; lia
  have hlowW : nu.toNat * base ^ k + ulow < base ^ (k+1) := by
    have h1 : nu.toNat * base ^ k ≤ (base - 1) * base ^ k := Nat.mul_le_mul_right _ (by lia)
    have h2 : (base - 1) * base ^ k + base ^ k = base ^ (k+1) := by
      rw [hpow, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (base ^ k) base]
      have : base ^ k ≤ base * base ^ k := Nat.le_mul_of_pos_left _ (by simp)
      lia
    lia
  have hu2bound : x.toNat * base + y.toNat ≤ dn1.toNat * base + (base - 1) := by
    have hge : (x.toNat * base + y.toNat) * base ^ (k+1) ≤ W := by rw [hW]; lia
    have hlt : W < ((dn1.toNat + 1) * base) * base ^ (k+1) := by
      calc W < V * base := hWV
        _ < ((dn1.toNat + 1) * base ^ (k+1)) * base := (Nat.mul_lt_mul_right (by simp)).mpr hVlt
        _ = ((dn1.toNat + 1) * base) * base ^ (k+1) := by grind
    have := Nat.lt_of_mul_lt_mul_right (a := base ^ (k+1)) (Nat.lt_of_le_of_lt hge hlt)
    rw [Nat.add_mul, Nat.one_mul] at this
    lia
  have hqlt : W / V < base := Nat.div_lt_of_lt_mul hWV
  refine ⟨(trial x y nu dn1 dn2).toNat_lt_size, ?_⟩
  have h32 : (2 : Nat) ^ 64 = base := rfl
  unfold trial
  split
  · next hlt =>
    have hxd : x.toNat < dn1.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hq := toNat_divStep_fst x y dn1 hxd
    have hr := toNat_divStep_snd x y dn1 hxd
    rw [h32] at hq hr
    have hinv0 : x.toNat * base + y.toNat =
        (divStep x y dn1).1.toNat * dn1.toNat + (divStep x y dn1).2.toNat := by
      rw [hq, hr]; exact (Nat.div_add_mod' _ _).symm
    -- Theorem A: the initial estimate is not too small
    have hle0 : W / V ≤ (x.toNat * base + y.toNat) / dn1.toNat := by
      have hVd : V / base ^ (k+1) = dn1.toNat := by
        rw [hVsplit, Nat.mul_comm, Nat.mul_add_div hpk1, Nat.div_eq_of_lt hlowV, Nat.add_zero]
      have hUd : W / base ^ (k+1) = x.toNat * base + y.toNat := by
        rw [hW, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hpk1, Nat.div_eq_of_lt hlowW, Nat.add_zero]
      have := KnuthD.le_qhat (u := W) (v := V) (P := base ^ (k+1)) hpk1 (by rw [hVd]; lia)
      rw [hVd, hUd] at this
      exact this
    exact recheck_spec dn1 dn2 nu k vrest ulow (x.toNat * base + y.toNat) V W hV hW hnorm hvrest
      hulow _ _ hinv0 (by rw [hq]; exact hle0)
  · next hge =>
    -- the leading digits are equal, and the estimate is `2^64 - 1`
    have hxd : x.toNat = dn1.toNat := by
      have h1 : ¬ x.toNat < dn1.toNat := fun h => hge (UInt64.lt_iff_toNat_lt.mpr h)
      have : x.toNat * base + y.toNat < (dn1.toNat + 1) * base := by
        rw [Nat.add_mul, Nat.one_mul]; simp only [base_eq] at hu2bound ⊢; lia
      have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this)
      lia
    have hB : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = base - 1 := rfl
    have hleB : W / V ≤ base - 1 := by lia
    have hinv1 : x.toNat * base + y.toNat = (base - 1) * dn1.toNat + (y.toNat + dn1.toNat) := by
      rw [hxd, Nat.sub_mul, Nat.one_mul, Nat.mul_comm base]
      have : dn1.toNat ≤ dn1.toNat * base := Nat.le_mul_of_pos_right _ (by simp)
      lia
    obtain ⟨hs1, hs2⟩ := addc_sum y dn1
    dsimp only
    split
    · next hs =>
      have hs0 : (addc y dn1 0).2.toNat = 0 := by
        have : (addc y dn1 0).2 = 0 := by simpa using hs
        rw [this]; rfl
      have hrn : (addc y dn1 0).1.toNat = y.toNat + dn1.toNat := by
        rw [hs1]; rw [hs2] at hs0
        simp only [base_eq] at hs0 ⊢; lia
      exact recheck_spec dn1 dn2 nu k vrest ulow (x.toNat * base + y.toNat) V W hV hW hnorm hvrest
        hulow _ _ (by rw [hB, hrn]; exact hinv1) (by rw [hB]; exact hleB)
    · next hs =>
      have hrbig : base ≤ y.toNat + dn1.toNat := by
        have h0 : (addc y dn1 0).2 ≠ 0 := by simpa using hs
        have : (addc y dn1 0).2.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
        rw [hs2] at this
        simp only [base_eq] at this ⊢; lia
      refine ⟨by rw [hB]; exact hleB, ?_⟩
      rw [hB]
      refine KnuthD.le_succ_div_of_not_test hV hVpos hW hinv1 hvrest hvtop1 (by lia) ?_
      calc (base - 1) * dn2.toNat ≤ (base - 1) * (base - 1) :=
            Nat.mul_le_mul (by lia) (by lia)
        _ ≤ base * (y.toNat + dn1.toNat) := by
            have h1 : base * base ≤ base * (y.toNat + dn1.toNat) := Nat.mul_le_mul_left _ hrbig
            simp only [base_eq] at h1 ⊢; lia
        _ ≤ base * (y.toNat + dn1.toNat) + nu.toNat := Nat.le_add_right _ _

/-- A 64-bit addition and its carry, detected as the sum being below the first summand. -/
public theorem add_carry (a b : UInt64) :
    (a + b).toNat + (if a + b < a then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat ∧
      (if a + b < a then (1 : UInt64) else 0).toNat ≤ 1 := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, two_pow_64] at *
  split <;> (try simp only [UInt64.toNat_one, UInt64.toNat_zero]) <;> lia

/-- A 64-bit addition and its carry, detected as the sum being below the second summand. -/
public theorem add_carry' (a b : UInt64) :
    (a + b).toNat + (if a + b < b then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat ∧
      (if a + b < b then (1 : UInt64) else 0).toNat ≤ 1 := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, two_pow_64] at *
  split <;> (try simp only [UInt64.toNat_one, UInt64.toNat_zero]) <;> lia

public theorem div32Ok_spec (n2 n1 n0 d1 d0 q r1 r0 : UInt64) (h : div32Ok n2 n1 n0 d1 d0 q r1 r0 = true) :
    n2.toNat * base ^ 2 + n1.toNat * base + n0.toNat =
        q.toNat * (d1.toNat * base + d0.toNat) + (r1.toNat * base + r0.toNat) ∧
      r1.toNat * base + r0.toNat < d1.toNat * base + d0.toNat := by
  unfold div32Ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨e0, e1⟩, e2⟩, hr⟩ := h
  have hR : r1.toNat * base + r0.toNat < d1.toNat * base + d0.toNat := by
    have := r0.toNat_lt; have := d0.toNat_lt
    simp only [two_pow_64] at *
    rcases hr with h | ⟨h1, h2⟩
    · have := UInt64.lt_iff_toNat_lt.mp h; simp only [base_eq]; lia
    · have := UInt64.lt_iff_toNat_lt.mp h2; rw [h1]; simp only [base_eq]; lia
  refine ⟨?_, hR⟩
  rw [← e0, ← e1, ← e2]
  have hP0 := UInt64.toNat_mulHi_mul_add q d0
  have hP1 := UInt64.toNat_mulHi_mul_add q d1
  obtain ⟨c0, b0⟩ := add_carry (q * d0) r0
  obtain ⟨c1, b1⟩ := add_carry (q.mulHi d0) (q * d1)
  obtain ⟨c2, b2⟩ := add_carry (q.mulHi d0 + q * d1) r1
  obtain ⟨c3, b3⟩ := add_carry (q.mulHi d0 + q * d1 + r1) (if q * d0 + r0 < q * d0 then 1 else 0)
  have s1 := UInt64.toNat_add (q.mulHi d1) (if q.mulHi d0 + q * d1 < q.mulHi d0 then 1 else 0)
  have s2 := UInt64.toNat_add (q.mulHi d1 + (if q.mulHi d0 + q * d1 < q.mulHi d0 then 1 else 0))
    (if q.mulHi d0 + q * d1 + r1 < q.mulHi d0 + q * d1 then 1 else 0)
  have s3 := UInt64.toNat_add (q.mulHi d1 + (if q.mulHi d0 + q * d1 < q.mulHi d0 then 1 else 0) +
    (if q.mulHi d0 + q * d1 + r1 < q.mulHi d0 + q * d1 then 1 else 0))
    (if q.mulHi d0 + q * d1 + r1 + (if q * d0 + r0 < q * d0 then 1 else 0) <
      q.mulHi d0 + q * d1 + r1 then 1 else 0)
  -- the total is below `2^192`, so its top digit does not wrap
  have hq := q.toNat_lt
  have hd1 := d1.toNat_lt; have hd0 := d0.toNat_lt
  have hmul : q.toNat * (d1.toNat * base + d0.toNat) ≤ 18446744073709551615 * (d1.toNat * base + d0.toNat) :=
    Nat.mul_le_mul_right _ (by simp only [two_pow_64] at hq; lia)
  have hsplit : q.toNat * (d1.toNat * base + d0.toNat) = q.toNat * d1.toNat * base + q.toNat * d0.toNat := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [hsplit] at hmul ⊢
  rw [Nat.pow_two]
  simp only [two_pow_64] at c0 c1 c2 c3 s1 s2 s3 hP0 hP1 hq hd1 hd0
  simp only [base_eq] at hmul hR ⊢
  generalize q.toNat * d1.toNat = P1 at *
  generalize q.toNat * d0.toNat = P0 at *
  lia

/-- An exact quotient of the top three digits of the window by the top two of the divisor is
within one of the true quotient digit. -/
public theorem exact32_bounds (x y nu dn1 dn2 q R k vrest ulow V W : Nat)
    (hV : V = (dn1 * base + dn2) * base ^ k + vrest) (hvrest : vrest < base ^ k)
    (hW : W = (x * base + y) * base ^ (k+1) + nu * base ^ k + ulow) (hulow : ulow < base ^ k)
    (hnu : nu < base) (hd1 : 1 ≤ dn1) (hq : q < base)
    (hN : x * base ^ 2 + y * base + nu = q * (dn1 * base + dn2) + R) (hR : R < dn1 * base + dn2) :
    W / V ≤ q ∧ q ≤ W / V + 1 := by
  have hpk : 0 < base ^ k := Nat.pow_pos (by simp)
  have hpow : base ^ (k+1) = base ^ k * base := Nat.pow_succ base k
  have hb2 : base ^ 2 = base * base := Nat.pow_two base
  have hVpos : 0 < V := by
    have : 1 ≤ dn1 * base + dn2 := by
      have : 1 * base ≤ dn1 * base := Nat.mul_le_mul_right _ hd1
      simp only [base_eq] at *; lia
    have := Nat.mul_le_mul_right (base ^ k) this
    lia
  constructor
  · have hVd : V / base ^ k = dn1 * base + dn2 := by
      rw [hV, Nat.mul_comm, Nat.mul_add_div hpk, Nat.div_eq_of_lt hvrest, Nat.add_zero]
    have hWd : W / base ^ k = x * base ^ 2 + y * base + nu := by
      have : W = (x * base ^ 2 + y * base + nu) * base ^ k + ulow := by
        rw [hW, hpow, hb2]; grind
      rw [this, Nat.mul_comm, Nat.mul_add_div hpk, Nat.div_eq_of_lt hulow, Nat.add_zero]
    have h := KnuthD.le_qhat (u := W) (v := V) (P := base ^ k) hpk (by rw [hVd]; lia)
    rw [hVd, hWd, hN] at h
    have : (q * (dn1 * base + dn2) + R) / (dn1 * base + dn2) = q := by
      rw [Nat.mul_comm, Nat.mul_add_div (by lia), Nat.div_eq_of_lt hR, Nat.add_zero]
    lia
  · have e1 : q * (dn1 * base + dn2) = q * dn1 * base + q * dn2 := by grind
    rw [e1, hb2] at hN
    generalize hAe : q * dn1 = A at *
    generalize hCe : q * dn2 = C at *
    have hA : A ≤ x * base + y := by
      have : x * (base * base) + y * base = (x * base + y) * base := by grind
      rw [this] at hN
      have h1 : A * base < (x * base + y + 1) * base := by rw [Nat.add_mul, Nat.one_mul]; lia
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h1)
    refine KnuthD.le_succ_div_of_not_test (b := base) (u2 := x * base + y) (rhat := x * base + y - A)
      (vtop := dn1) (vsnd := dn2) (qhat := q) hV hVpos hW ?_ hvrest hd1 hq ?_
    · rw [hAe, Nat.add_sub_cancel' hA]
    · rw [hCe]
      have e2 : x * (base * base) + y * base = (x * base + y) * base := by grind
      rw [e2] at hN
      have e3 : base * (x * base + y - A) = (x * base + y) * base - A * base := by
        rw [Nat.mul_sub, Nat.mul_comm base, Nat.mul_comm base A]
      rw [e3]
      lia

/-- The digit `estimate` is within one of the true quotient digit, as `trial`. -/
public theorem estimate_spec (dinv dn1 dn2 nu x y : UInt64) (k vrest ulow V W : Nat)
    (hV : V = (dn1.toNat * base + dn2.toNat) * base ^ k + vrest) (hvrest : vrest < base ^ k)
    (hW : W = (x.toNat * base + y.toNat) * base ^ (k+1) + nu.toNat * base ^ k + ulow)
    (hulow : ulow < base ^ k) (hnorm : base ≤ 2 * dn1.toNat) (hWV : W < V * base) :
    (estimate dinv x y nu dn1 dn2).toNat < base ∧ W / V ≤ (estimate dinv x y nu dn1 dn2).toNat ∧
      (estimate dinv x y nu dn1 dn2).toNat ≤ W / V + 1 := by
  unfold estimate
  dsimp only
  split
  · next h =>
    obtain ⟨hN, hR⟩ := div32Ok_spec _ _ _ _ _ _ _ _ h
    refine ⟨UInt64.toNat_lt_size _, exact32_bounds x.toNat y.toNat nu.toNat dn1.toNat dn2.toNat _ _ k
      vrest ulow V W hV hvrest hW hulow nu.toNat_lt_size (by simp only [base_eq] at hnorm; lia)
      (UInt64.toNat_lt_size _) hN hR⟩
  · exact trial_spec dn1 dn2 nu x y k vrest ulow V W hV hvrest hW hulow hnorm hWV

/-! ## Two quotient digits -/

public theorem add_carry_right (a b : UInt64) :
    (a + b).toNat + (if a + b < b then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  split <;> lia

public theorem sub_borrow (a b : UInt64) :
    (a - b).toNat + b.toNat = a.toNat + (if a < b then (1 : UInt64) else 0).toNat * 2 ^ 64 := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, toNat_ite_01, two_pow_64] at *
  split <;> lia

public theorem ite01_lt (c : Prop) [Decidable c] : (if c then (1 : UInt64) else 0).toNat < 2 := by
  split <;> decide

public theorem test2_spec (q0 q1 r0 r1 v3 w : UInt64) (h : test2 q0 q1 r0 r1 v3 w = true) :
    (r0.toNat + r1.toNat * base) * base + w.toNat < (q0.toNat + q1.toNat * base) * v3.toNat := by
  unfold test2 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hP0 := UInt64.toNat_mulHi_mul_add q0 v3
  have hP1 := UInt64.toNat_mulHi_mul_add q1 v3
  obtain ⟨c1, b1⟩ := add_carry (q0.mulHi v3) (q1 * v3)
  have s := UInt64.toNat_add (q1.mulHi v3) (if q0.mulHi v3 + q1 * v3 < q0.mulHi v3 then 1 else 0)
  -- the high product digit is at most `2^64 - 2`
  have hH : (q1.mulHi v3).toNat ≤ 18446744073709551614 := by
    have h1 : q1.toNat * v3.toNat ≤ 18446744073709551615 * 18446744073709551615 :=
      Nat.mul_le_mul (by have := q1.toNat_lt; simp only [two_pow_64] at this; lia)
        (by have := v3.toNat_lt; simp only [two_pow_64] at this; lia)
    have := (q1 * v3).toNat_lt
    simp only [two_pow_64] at *
    lia
  have hsplit : (q0.toNat + q1.toNat * base) * v3.toNat = q0.toNat * v3.toNat + q1.toNat * v3.toNat * base := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  rw [hsplit]
  have := r0.toNat_lt; have := w.toNat_lt; have := (q0 * v3).toNat_lt
  have := (q0.mulHi v3 + q1 * v3).toNat_lt
  simp only [two_pow_64] at *
  simp only [base_eq]
  generalize q0.toNat * v3.toNat = P0 at *
  generalize q1.toNat * v3.toNat = P1 at *
  rcases h with h | ⟨e, h | ⟨e', h⟩⟩
  · have := UInt64.lt_iff_toNat_lt.mp h; lia
  · have := UInt64.lt_iff_toNat_lt.mp h; rw [e]; lia
  · have := UInt64.lt_iff_toNat_lt.mp h; rw [e, e']; lia

/-- Knuth's Theorem A against the top three divisor digits and the top five window digits. -/
public theorem le_top5 (k V3 T5 vlow wlow V W : Nat) (hV : V = V3 * base ^ k + vlow) (hvlow : vlow < base ^ k)
    (hW : W = T5 * base ^ k + wlow) (hwlow : wlow < base ^ k) (hV3 : 0 < V3) : W / V ≤ T5 / V3 := by
  have hP : 0 < base ^ k := Nat.pow_pos (by decide)
  have hVd : V / base ^ k = V3 := by
    rw [hV, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hvlow, Nat.add_zero]
  have hWd : W / base ^ k = T5 := by
    rw [hW, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hwlow, Nat.add_zero]
  have := KnuthD.le_qhat (u := W) (v := V) hP (by rw [hVd]; exact hV3)
  rwa [hVd, hWd] at this

/-- An exact quotient of the top four digits by the top two bounds the five-by-three quotient. -/
public theorem top5_le (T4 Q R D2 v3 w0 : Nat) (hw0 : w0 < base) (h : T4 = Q * D2 + R) (hR : R < D2) :
    (T4 * base + w0) / (D2 * base + v3) ≤ Q := by
  have hpos : 0 < D2 * base + v3 := by
    have : 0 < D2 * base := Nat.mul_pos (by lia) (by decide)
    lia
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hpos]
  have h1 : (R + 1) * base ≤ D2 * base := Nat.mul_le_mul_right _ hR
  have e1 : T4 * base + w0 = Q * (D2 * base) + R * base + w0 := by rw [h]; grind
  have e2 : (Q + 1) * (D2 * base + v3) = Q * (D2 * base) + D2 * base + (Q + 1) * v3 := by grind
  rw [e1, e2, Nat.add_mul, Nat.one_mul] at *
  lia

/-- When the test of `test2` fires, the estimate is above the five-by-three quotient. -/
public theorem top5_lt (T4 Q R D2 v3 w0 : Nat) (h : T4 = Q * D2 + R) (hf : R * base + w0 < Q * v3)
    (hpos : 0 < D2 * base + v3) : (T4 * base + w0) / (D2 * base + v3) < Q := by
  rw [Nat.div_lt_iff_lt_mul hpos]
  have e1 : T4 * base + w0 = Q * (D2 * base) + R * base + w0 := by rw [h]; grind
  have e2 : Q * (D2 * base + v3) = Q * (D2 * base) + Q * v3 := Nat.mul_add _ _ _
  rw [e1, e2]
  lia

/-- Decrementing a two-digit number `lo + hi * 2^64 ≥ 1`. -/
public theorem dec2 (lo hi : UInt64) (h : 1 ≤ lo.toNat + hi.toNat * base) :
    (lo - 1).toNat + (if lo == 0 then hi - 1 else hi).toNat * base = lo.toNat + hi.toNat * base - 1 := by
  by_cases h0 : lo = 0
  · subst h0
    have h' : 1 ≤ hi.toNat * base := by simpa using h
    have hhi : 1 ≤ hi.toNat := by lia
    have e : ((0 : UInt64) == 0) = true := rfl
    rw [e]
    simp only [↓reduceIte]
    rw [show (0 - 1 : UInt64).toNat = 18446744073709551615 from rfl,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; exact hhi)),
      UInt64.toNat_one, UInt64.toNat_zero]
    simp only [base_eq] at *
    lia
  · have hlo : 1 ≤ lo.toNat := by
      rcases Nat.eq_zero_or_pos lo.toNat with e | e
      · exact absurd (UInt64.toNat_inj.mp (by rw [e]; rfl)) h0
      · exact e
    have : (lo == 0) = false := by simpa using h0
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hlo)),
      UInt64.toNat_one]
    lia

public theorem estimate2_ok (dinv w4 w3 w2 w1 w0 v1 v2 v3 : UInt64) :
    (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).2.2 =
      (div32Ok w4 w3 w2 v1 v2 (div32 dinv w4 w3 w2 v1 v2).1 (div32 dinv w4 w3 w2 v1 v2).2.1
          (div32 dinv w4 w3 w2 v1 v2).2.2 &&
        div32Ok (div32 dinv w4 w3 w2 v1 v2).2.1 (div32 dinv w4 w3 w2 v1 v2).2.2 w1 v1 v2
          (div32 dinv (div32 dinv w4 w3 w2 v1 v2).2.1 (div32 dinv w4 w3 w2 v1 v2).2.2 w1 v1 v2).1
          (div32 dinv (div32 dinv w4 w3 w2 v1 v2).2.1 (div32 dinv w4 w3 w2 v1 v2).2.2 w1 v1 v2).2.1
          (div32 dinv (div32 dinv w4 w3 w2 v1 v2).2.1 (div32 dinv w4 w3 w2 v1 v2).2.2 w1 v1 v2).2.2) := by
  unfold estimate2
  dsimp only
  simp only [apply_ite (fun p : UInt64 × UInt64 × Bool => p.2.2), ite_self]

/-- The two-digit estimate of `estimate2`, when its steps check, is never too small. -/
public theorem estimate2_spec (dinv w4 w3 w2 w1 w0 v1 v2 v3 : UInt64) (k vlow wlow V W : Nat)
    (hV : V = ((v1.toNat * base + v2.toNat) * base + v3.toNat) * base ^ k + vlow) (hvlow : vlow < base ^ k)
    (hW : W = ((((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat) * base + w0.toNat) *
      base ^ k + wlow) (hwlow : wlow < base ^ k) (hv1 : 0 < v1.toNat)
    (hok : (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).2.2 = true) :
    W / V ≤ (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).2.1.toNat +
      (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).1.toNat * base := by
  rw [estimate2_ok] at hok
  unfold estimate2
  dsimp only
  generalize div32 dinv w4 w3 w2 v1 v2 = A at *
  generalize div32 dinv A.2.1 A.2.2 w1 v1 v2 = C at *
  obtain ⟨qa, ra1, ra0⟩ := A
  obtain ⟨qb, rb1, rb0⟩ := C
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨sA, hA⟩ := div32Ok_spec _ _ _ _ _ _ _ _ hok.1
  obtain ⟨sB, hB⟩ := div32Ok_spec _ _ _ _ _ _ _ _ hok.2
  have hw0 := w0.toNat_lt
  have hv2 := v2.toNat_lt
  simp only [two_pow_64] at hw0 hv2
  -- the top four digits divided exactly by the top two divisor digits
  have htop : ((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat =
      (qb.toNat + qa.toNat * base) * (v1.toNat * base + v2.toNat) + (rb1.toNat * base + rb0.toNat) := by
    have e : ((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat =
        (w4.toNat * base ^ 2 + w3.toNat * base + w2.toNat) * base + w1.toNat := by grind
    rw [e, sA]
    have e2 : (qa.toNat * (v1.toNat * base + v2.toNat) + (ra1.toNat * base + ra0.toNat)) * base + w1.toNat =
        qa.toNat * (v1.toNat * base + v2.toNat) * base +
          (ra1.toNat * base ^ 2 + ra0.toNat * base + w1.toNat) := by grind
    rw [e2, sB]
    grind
  have hD2 : 0 < v1.toNat * base + v2.toNat := Nat.lt_of_lt_of_le (Nat.mul_pos hv1 (by decide)) (Nat.le_add_right _ _)
  have hpos : 0 < (v1.toNat * base + v2.toNat) * base + v3.toNat :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hD2 (by decide)) (Nat.le_add_right _ _)
  have hle := le_top5 k _ _ vlow wlow V W hV hvlow hW hwlow hpos
  split
  · next hf =>
    have hf := test2_spec _ _ _ _ _ _ hf
    have hlt := Nat.lt_of_le_of_lt hle (top5_lt _ _ _ _ _ _ htop (by grind) hpos)
    have hQ1 : 1 ≤ qb.toNat + qa.toNat * base := by lia
    have hd := dec2 qb qa hQ1
    generalize hcy : (if rb0 + v2 < v2 then (1 : UInt64) else 0) = cy
    generalize (if qb == 0 then qa - 1 else qa) = q1' at hd ⊢
    generalize qb - 1 = q0' at hd ⊢
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
      obtain ⟨⟨hc1, hc2⟩, hf2⟩ := hc
      have hf2 := test2_spec _ _ _ _ _ _ hf2
      -- without a carry, the remainder plus the divisor's top two digits is exact
      obtain ⟨a0, b0⟩ := add_carry' rb0 v2
      obtain ⟨a1, _⟩ := add_carry' rb1 v1
      obtain ⟨a3, _⟩ := add_carry (rb1 + v1) cy
      rw [hcy] at a0 b0
      simp only [hc1, ↓reduceIte, UInt64.toNat_zero] at a1
      simp only [hc2, ↓reduceIte, UInt64.toNat_zero] at a3
      have hr : (rb0 + v2).toNat + (rb1 + v1 + cy).toNat * base =
          rb1.toNat * base + rb0.toNat + (v1.toNat * base + v2.toNat) := by
        simp only [two_pow_64, base_eq] at *
        lia
      rw [hr, hd] at hf2
      have htop' : ((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat =
          (qb.toNat + qa.toNat * base - 1) * (v1.toNat * base + v2.toNat) +
            (rb1.toNat * base + rb0.toNat + (v1.toNat * base + v2.toNat)) := by
        rw [htop, Nat.sub_mul, Nat.one_mul]
        have : v1.toNat * base + v2.toNat ≤ (qb.toNat + qa.toNat * base) * (v1.toNat * base + v2.toNat) :=
          Nat.le_mul_of_pos_left _ (by lia)
        lia
      have hlt2 := Nat.lt_of_le_of_lt hle (top5_lt _ _ _ _ _ _ htop' (by grind) hpos)
      have hQ2 : 1 ≤ q0'.toNat + q1'.toNat * base := by lia
      have hd2 := dec2 _ _ hQ2
      try dsimp only
      rw [hd2, hd]
      lia
    · try dsimp only
      rw [hd]
      lia
  · exact Nat.le_trans hle (top5_le _ _ _ _ _ _ hw0 htop hB)

/--
An estimate `Q` of the quotient `W / V` by the exact quotient `T / D` of the top digits, with
`T M ≤ W`, `V < (D + 1) M`, `W < V base²` and `D ≥ base² / 2`, is at most two too big.
-/
public theorem quot_est_le (T Q R D M V W : Nat) (hT : T = Q * D + R) (hTW : T * M ≤ W)
    (hV : V < (D + 1) * M) (hWV : W < V * (base * base)) (hD : base * base ≤ 2 * D) :
    Q ≤ W / V + 2 := by
  have hVpos : 0 < V := Nat.pos_of_ne_zero fun h => by simp [h] at hWV
  refine Nat.le_of_not_lt fun hlt => ?_
  generalize hq : W / V = q at hlt
  have hdm := Nat.div_add_mod W V
  have hmod := Nat.mod_lt W hVpos
  rw [hq] at hdm
  -- `T < (D + 1) (q + 1)`, so that `2 D < q + 1`
  have h1 : W < V * (q + 1) := by rw [Nat.mul_succ]; lia
  have h2 : V * (q + 1) < (D + 1) * M * (q + 1) := Nat.mul_lt_mul_of_pos_right hV (by lia)
  have h3 : T * M < (D + 1) * (q + 1) * M := by rw [Nat.mul_right_comm]; lia
  have h4 : T < (D + 1) * (q + 1) := Nat.lt_of_mul_lt_mul_right h3
  have h5 : (q + 3) * D ≤ Q * D := Nat.mul_le_mul_right _ (by lia)
  have e1 : (q + 3) * D = (q + 1) * D + 2 * D := by grind
  have e2 : (D + 1) * (q + 1) = (q + 1) * D + (q + 1) := by grind
  have hQD : Q * D ≤ T := by lia
  have h6 : 2 * D < q + 1 := by lia
  -- and `T < (D + 1) base² ≤ (D + 1) 2 D`, while `Q ≥ 2 D + 3`
  have h7 : V * (base * base) < (D + 1) * M * (base * base) :=
    Nat.mul_lt_mul_of_pos_right hV (by decide)
  have h8 : T * M < (D + 1) * (base * base) * M := by rw [Nat.mul_right_comm]; lia
  have h9 : T < (D + 1) * (base * base) := Nat.lt_of_mul_lt_mul_right h8
  have h10 : (D + 1) * (base * base) ≤ (D + 1) * (2 * D) := Nat.mul_le_mul_left _ hD
  have h11 : (2 * D + 3) * D ≤ Q * D := Nat.mul_le_mul_right _ (by lia)
  have e3 : (D + 1) * (2 * D) = 2 * (D * D) + 2 * D := by grind
  have e4 : (2 * D + 3) * D = 2 * (D * D) + 3 * D := by grind
  lia

/--
The two-digit estimate of `estimate2`, when its steps check, is at most two above the quotient, for
a normalized divisor and a window below `V base²`: so two corrections suffice.
-/
public theorem estimate2_le (dinv w4 w3 w2 w1 w0 v1 v2 v3 : UInt64) (k vlow wlow V W : Nat)
    (hV : V = ((v1.toNat * base + v2.toNat) * base + v3.toNat) * base ^ k + vlow) (hvlow : vlow < base ^ k)
    (hW : W = ((((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat) * base + w0.toNat) *
      base ^ k + wlow) (hnorm : base ≤ 2 * v1.toNat) (hWV : W < V * (base * base))
    (hok : (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).2.2 = true) :
    (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).2.1.toNat +
      (estimate2 dinv w4 w3 w2 w1 w0 v1 v2 v3).1.toNat * base ≤ W / V + 2 := by
  rw [estimate2_ok] at hok
  unfold estimate2
  dsimp only
  generalize div32 dinv w4 w3 w2 v1 v2 = A at *
  generalize div32 dinv A.2.1 A.2.2 w1 v1 v2 = C at *
  obtain ⟨qa, ra1, ra0⟩ := A
  obtain ⟨qb, rb1, rb0⟩ := C
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨sA, -⟩ := div32Ok_spec _ _ _ _ _ _ _ _ hok.1
  obtain ⟨sB, -⟩ := div32Ok_spec _ _ _ _ _ _ _ _ hok.2
  have htop : ((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat =
      (qb.toNat + qa.toNat * base) * (v1.toNat * base + v2.toNat) + (rb1.toNat * base + rb0.toNat) := by
    have e : ((w4.toNat * base + w3.toNat) * base + w2.toNat) * base + w1.toNat =
        (w4.toNat * base ^ 2 + w3.toNat * base + w2.toNat) * base + w1.toNat := by grind
    rw [e, sA]
    have e2 : (qa.toNat * (v1.toNat * base + v2.toNat) + (ra1.toNat * base + ra0.toNat)) * base + w1.toNat =
        qa.toNat * (v1.toNat * base + v2.toNat) * base +
          (ra1.toNat * base ^ 2 + ra0.toNat * base + w1.toNat) := by grind
    rw [e2, sB]
    grind
  -- the estimate before the corrections is at most two too big
  have hQ : qb.toNat + qa.toNat * base ≤ W / V + 2 := by
    have hv3 := v3.toNat_lt
    have hw0 := w0.toNat_lt
    simp only [two_pow_64] at hv3 hw0
    refine quot_est_le _ _ _ _ (base * base ^ k) V W htop ?_ ?_ hWV ?_
    · rw [hW, ← Nat.mul_assoc]
      exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · rw [hV]
      have h1 : ((v1.toNat * base + v2.toNat) * base + v3.toNat + 1) * base ^ k ≤
          (v1.toNat * base + v2.toNat + 1) * (base * base ^ k) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by simp only [base_eq] at *; lia)
      rw [Nat.add_mul (_ * base + v3.toNat) 1, Nat.one_mul] at h1
      lia
    · have := Nat.mul_le_mul_right base hnorm
      have := Nat.mul_le_mul_right base (Nat.le_add_right (v1.toNat * base) v2.toNat)
      grind
  -- and the corrections only decrease it
  split
  · next hf =>
    have hf := test2_spec _ _ _ _ _ _ hf
    have hQ1 : 1 ≤ qb.toNat + qa.toNat * base := by
      rcases Nat.eq_zero_or_pos (qb.toNat + qa.toNat * base) with h | h
      · rw [h, Nat.zero_mul] at hf; lia
      · exact h
    have hd := dec2 qb qa hQ1
    generalize (if rb0 + v2 < v2 then (1 : UInt64) else 0) = cy
    generalize (if qb == 0 then qa - 1 else qa) = q1' at hd ⊢
    generalize qb - 1 = q0' at hd ⊢
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hf2 := test2_spec _ _ _ _ _ _ hc.2
      have hQ2 : 1 ≤ q0'.toNat + q1'.toNat * base := by
        rcases Nat.eq_zero_or_pos (q0'.toNat + q1'.toNat * base) with h | h
        · rw [h, Nat.zero_mul] at hf2; lia
        · exact h
      rw [dec2 _ _ hQ2, hd]
      lia
    · rw [hd]; lia
  · exact hQ

end Lean.Runtime.Big
