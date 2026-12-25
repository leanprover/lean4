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
        lia
    _ ≤ qhat * vtop * (b ^ k * b) + (qhat * vsnd) * b ^ k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by lia)) _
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
    have h1 : qhat * vrest ≤ b * b ^ k := Nat.mul_le_mul (by lia) (by lia)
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
    rw [hv]; lia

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
    rw [hv]; lia
  rcases qhat with _ | m
  · exact Nat.zero_le _
  · have hm : m * v ≤ u := by
      have : (m+1) * v = m * v + v := by grind
      lia
    have := (Nat.le_div_iff_mul_le hvpos).mpr hm
    lia

end KnuthD

public theorem q_le_of_inv {q r vtop u2 : Nat} (hinv : u2 = q * vtop + r)
    (hu2 : u2 ≤ vtop * base + (base - 1)) (hnorm : base ≤ 2 * vtop) : q ≤ base + 1 := by
  rcases Nat.lt_or_ge q (base + 2) with h | h
  · lia
  · exfalso
    have h1 : (base + 2) * vtop ≤ q * vtop := Nat.mul_le_mul_right _ h
    simp only [base_eq] at *
    lia

end Lean.Runtime.Big
