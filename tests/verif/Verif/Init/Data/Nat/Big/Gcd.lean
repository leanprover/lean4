/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Verif.Init.Data.Nat.Big.Bits
public import Verif.Init.Data.Nat.Big.Div.Barrett

/-!
Correctness of `gcd`.

None of the proofs looks at how `hgcd2` computes its matrix: a Lehmer step checks the matrix and the
results, and the checks alone imply that the step preserves the greatest common divisor and makes
progress. Half-gcd is proved to compute a matrix of determinant `1` that relates the numbers exactly
(`hgcd_post`), whatever its quotients; a step of half-gcd checks only that it makes progress.
-/

namespace Lean.Runtime.Big

/-! ## Digits -/

public theorem gcdDigit_toNat (a b : UInt64) :
    (gcdDigit a b).toNat = Nat.gcd a.toNat b.toNat := by
  fun_induction gcdDigit a b with
  | case1 => simp
  | case2 a b h ih =>
    rw [ih, UInt64.toNat_mod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The value of a digit in two's complement. -/
@[expose] public def sval (k : UInt64) : Int :=
  if k.toNat < 2 ^ 63 then k.toNat else (k.toNat : Int) - 2 ^ 64

public theorem sval_zero : sval 0 = 0 := rfl

public theorem shr63_iff (k : UInt64) : (k >>> 63 == 1) = true ↔ 2 ^ 63 ≤ k.toNat := by
  have h : (k >>> 63).toNat = k.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have := k.toNat_lt
  rw [beq_iff_eq, ← UInt64.toNat_inj, h, UInt64.toNat_one]
  lia

public theorem prod_le (u x : UInt64) (hu : u.toNat < 2 ^ 63) :
    u.toNat * x.toNat ≤ (2 ^ 63 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by lia) (by have := x.toNat_lt; lia)

/-- One step of the signed carry chain of `lehmerLoop`. -/
public theorem lehmer_step (u v x y k : UInt64) (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63) :
    ((u * x - v * y + k).toNat : Int) +
        sval (u.mulHi x - v.mulHi y - (if u * x < v * y then 1 else 0) +
          (if k >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) +
          (if u * x - v * y + k < u * x - v * y then 1 else 0)) * 2 ^ 64 =
      (u.toNat * x.toNat : Int) - v.toNat * y.toNat + sval k := by
  have hP := UInt64.toNat_mulHi_mul_add u x
  have hQ := UInt64.toNat_mulHi_mul_add v y
  have hPb := prod_le u x hu
  have hQb := prod_le v y hv
  have hk : (k >>> 63 == 1) = decide (2 ^ 63 ≤ k.toNat) := by
    rw [Bool.eq_iff_iff, shr63_iff]; simp
  rw [hk]
  have hF : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  generalize u.toNat * x.toNat = P at *
  generalize v.toNat * y.toNat = Q at *
  generalize u * x = Pl at *
  generalize v * y = Ql at *
  generalize u.mulHi x = Ph at *
  generalize v.mulHi y = Qh at *
  have := k.toNat_lt; have := Pl.toNat_lt; have := Ql.toNat_lt
  have := Ph.toNat_lt; have := Qh.toNat_lt
  simp only [sval, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, hF] at *
  split <;> split <;> split <;> rename_i h1 h2 h3 <;>
    simp only [UInt64.toNat_zero, UInt64.toNat_one, UInt64.reduceToNat, decide_eq_true_eq] at * <;>
    split <;> split <;> lia

/-- The determinant check of `DigitMat.detOne`. -/
public theorem detOne_spec (m : DigitMat) (ha : m.u00.toNat < 2 ^ 63) (hb : m.u01.toNat < 2 ^ 63)
    (hc : m.u10.toNat < 2 ^ 63) (hd : m.u11.toNat < 2 ^ 63) (h : m.detOne = true) :
    m.u00.toNat * m.u11.toNat = m.u01.toNat * m.u10.toNat + 1 := by
  unfold DigitMat.detOne at h
  generalize m.u00 = a at *
  generalize m.u01 = b at *
  generalize m.u10 = c at *
  generalize m.u11 = d at *
  have hA := UInt64.toNat_mulHi_mul_add a d
  have hB := UInt64.toNat_mulHi_mul_add b c
  have hAb : a.toNat * d.toNat ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := Nat.mul_le_mul (by lia) (by lia)
  have hBb : b.toNat * c.toNat ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := Nat.mul_le_mul (by lia) (by lia)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := congrArg UInt64.toNat h1
  have h2 := congrArg UInt64.toNat h2
  have hl : b * c + 1 = 0 ↔ (b * c).toNat = 2 ^ 64 - 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero]
    have := (b * c).toNat_lt; lia
  generalize a.toNat * d.toNat = A at *
  generalize b.toNat * c.toNat = B at *
  generalize a * d = Al at *
  generalize b * c = Bl at *
  generalize a.mulHi d = Ah at *
  generalize b.mulHi c = Bh at *
  have := Al.toNat_lt; have := Bl.toNat_lt; have := Ah.toNat_lt; have := Bh.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_one] at h1 h2
  split at h1 <;> simp only [UInt64.toNat_one, UInt64.toNat_zero] at h1 <;> rename_i h3 <;>
    rw [hl] at h3 <;> lia

public theorem lt_of_or_shr (a b c d : UInt64) (h : ((a ||| b ||| c ||| d) >>> 63 == 0) = true) :
    a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 ∧ c.toNat < 2 ^ 63 ∧ d.toNat < 2 ^ 63 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_zero, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or] at h
  have h' : a.toNat ||| b.toNat ||| c.toNat ||| d.toNat < 2 ^ 63 := by
    have : (2 : Nat) ^ (UInt64.toNat 63 % 64) = 2 ^ 63 := rfl
    rw [this] at h
    have := Nat.two_pow_pos 63
    exact (Nat.div_eq_zero_iff_lt this).mp h
  have h2 := Nat.le_trans (Nat.left_le_or (n := a.toNat ||| b.toNat) (m := c.toNat))
    (Nat.left_le_or (m := d.toNat))
  have h3 := Nat.right_le_or (n := a.toNat ||| b.toNat) (m := c.toNat)
  have h4 := Nat.right_le_or (n := a.toNat ||| b.toNat ||| c.toNat) (m := d.toNat)
  have h5 := Nat.left_le_or (n := a.toNat) (m := b.toNat)
  have h6 := Nat.right_le_or (n := a.toNat) (m := b.toNat)
  have h7 := Nat.left_le_or (n := a.toNat ||| b.toNat ||| c.toNat) (m := d.toNat)
  lia

/-- Applying a matrix of determinant `1` preserves the greatest common divisor. -/
public theorem gcd_of_det (a b c d u v w z : Nat) (hc : c + v * b = u * a) (hd : d + z * a = w * b)
    (hdet : w * u = v * z + 1) : Nat.gcd c d = Nat.gcd a b := by
  have ha : a = w * c + v * d := by
    have h1 : w * c + w * v * b = (v * z + 1) * a := by
      rw [← hdet, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, hc]
    have h2 : v * d + v * z * a = v * w * b := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, hd]
    grind
  have hb : b = z * c + u * d := by
    have h1 : z * c + z * v * b = z * u * a := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, hc]
    have h2 : u * d + u * z * a = (v * z + 1) * b := by
      rw [← hdet, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, hd, Nat.mul_left_comm]
    grind
  have hc' : c = u * a - v * b := by lia
  have hd' : d = w * b - z * a := by lia
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rw [ha]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
    · rw [hb]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
  · apply Nat.dvd_gcd
    · rw [hc']; exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
    · rw [hd']; exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _)

/-! ## Lehmer's step -/

/-- One digit of the invariant of `lehmerLoop`, for the digits `xi` of `x` and `yi` of `y`. -/
public theorem lehmer_inv_succ (c : BigNat) (x y : BigNat) (i : USize) (h) (u v k xi yi : UInt64)
    (hx : xi.toNat = x.digit i.toNat) (hy : yi.toNat = y.digit i.toNat)
    (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63)
    (hinv : (c.valUpTo i.toNat : Int) + sval k * 2 ^ (64 * i.toNat) =
      u.toNat * x.valUpTo i.toNat - v.toNat * y.valUpTo i.toNat) :
    let sl := u * xi - v * yi + k
    let sh := u.mulHi xi - v.mulHi yi - (if u * xi < v * yi then 1 else 0) +
      (if k >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) +
      (if sl < u * xi - v * yi then 1 else 0)
    ((c.set i h sl).valUpTo (i.toNat + 1) : Int) + sval sh * 2 ^ (64 * (i.toNat + 1)) =
      u.toNat * x.valUpTo (i.toNat + 1) - v.toNat * y.valUpTo (i.toNat + 1) := by
  intro sl sh
  have hs := lehmer_step u v xi yi k hu hv
  rw [BigNat.valUpTo_set_succ]
  simp only [BigNat.valUpTo]
  rw [show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Int.pow_add]
  rw [← hx, ← hy]
  push_cast
  generalize ((2 : Nat) ^ (64 * i.toNat) : Int) = T at *
  generalize sval sh = S at *
  generalize sval k = K at *
  generalize (sl.toNat : Int) = L at *
  grind

public theorem lehmerLoop_spec (x y : BigNat) (n : USize) (u v w z : UInt64)
    (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63) (hw : w.toNat < 2 ^ 63)
    (hz : z.toNat < 2 ^ 63) (i : USize) (k1 k2 : UInt64) (c d : BigNat) (hc hd hi)
    (h1 : (c.valUpTo i.toNat : Int) + sval k1 * 2 ^ (64 * i.toNat) =
      u.toNat * x.valUpTo i.toNat - v.toNat * y.valUpTo i.toNat)
    (h2 : (d.valUpTo i.toNat : Int) + sval k2 * 2 ^ (64 * i.toNat) =
      w.toNat * y.valUpTo i.toNat - z.toNat * x.valUpTo i.toNat) :
    (lehmerLoop x y n u v w z i k1 k2 c d hc hd hi).1.n = c.n ∧
      (lehmerLoop x y n u v w z i k1 k2 c d hc hd hi).2.1.n = d.n ∧
      ((lehmerLoop x y n u v w z i k1 k2 c d hc hd hi).2.2 = true →
        ((lehmerLoop x y n u v w z i k1 k2 c d hc hd hi).1.valUpTo n.toNat : Int) =
            u.toNat * x.valUpTo n.toNat - v.toNat * y.valUpTo n.toNat ∧
          ((lehmerLoop x y n u v w z i k1 k2 c d hc hd hi).2.1.valUpTo n.toNat : Int) =
            w.toNat * y.valUpTo n.toNat - z.toNat * x.valUpTo n.toNat) := by
  fun_induction lehmerLoop x y n u v w z i k1 k2 c d hc hd hi with
  | case1 i k1 k2 c d hc hd hi h hi' xi yi dl dh sl sh el eh fl fh ih =>
    have e := toNat_succ_of_lt h
    obtain ⟨r1, r2, r3⟩ := ih (by
        rw [e]; exact lehmer_inv_succ c x y i _ u v k1 _ _ (getOr0_toNat x i) (getOr0_toNat y i)
          hu hv h1)
      (by
        rw [e]; exact lehmer_inv_succ d y x i _ w z k2 _ _ (getOr0_toNat y i) (getOr0_toNat x i)
          hw hz h2)
    exact ⟨by simpa using r1, by simpa using r2, r3⟩
  | case2 i k1 k2 c d hc hd hi h =>
    refine ⟨rfl, rfl, fun hok => ?_⟩
    have hin : i.toNat = n.toNat := by have := not_lt_toNat h; lia
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    rw [sval_zero] at h1 h2
    rw [← hin]
    exact ⟨by simpa using h1, by simpa using h2⟩

public theorem lehmerLoopFull_spec (x y : BigNat) (n : USize) (hx hy) (u v w z : UInt64)
    (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63) (hw : w.toNat < 2 ^ 63)
    (hz : z.toNat < 2 ^ 63) (i : USize) (k1 k2 : UInt64) (c d : BigNat) (hc hd hi)
    (h1 : (c.valUpTo i.toNat : Int) + sval k1 * 2 ^ (64 * i.toNat) =
      u.toNat * x.valUpTo i.toNat - v.toNat * y.valUpTo i.toNat)
    (h2 : (d.valUpTo i.toNat : Int) + sval k2 * 2 ^ (64 * i.toNat) =
      w.toNat * y.valUpTo i.toNat - z.toNat * x.valUpTo i.toNat) :
    (lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi).1.n = c.n ∧
      (lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi).2.1.n = d.n ∧
      ((lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi).2.2 = true →
        ((lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi).1.valUpTo n.toNat : Int) =
            u.toNat * x.valUpTo n.toNat - v.toNat * y.valUpTo n.toNat ∧
          ((lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi).2.1.valUpTo n.toNat : Int) =
            w.toNat * y.valUpTo n.toNat - z.toNat * x.valUpTo n.toNat) := by
  fun_induction lehmerLoopFull x y n hx hy u v w z i k1 k2 c d hc hd hi with
  | case1 i k1 k2 c d hc hd hi h hi' xi yi dl dh sl sh el eh fl fh ih =>
    have e := toNat_succ_of_lt h
    obtain ⟨r1, r2, r3⟩ := ih (by
        rw [e]; exact lehmer_inv_succ c x y i _ u v k1 _ _ (BigNat.get_toNat x i _)
          (BigNat.get_toNat y i _) hu hv h1)
      (by
        rw [e]; exact lehmer_inv_succ d y x i _ w z k2 _ _ (BigNat.get_toNat y i _)
          (BigNat.get_toNat x i _) hw hz h2)
    exact ⟨by simpa using r1, by simpa using r2, r3⟩
  | case2 i k1 k2 c d hc hd hi h =>
    refine ⟨rfl, rfl, fun hok => ?_⟩
    have hin : i.toNat = n.toNat := by have := not_lt_toNat h; lia
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    rw [sval_zero] at h1 h2
    rw [← hin]
    exact ⟨by simpa using h1, by simpa using h2⟩

/-! ## Guarded operations -/

public theorem mulO_spec {a b c : BigNat} (ha : a.IsNorm) (hb : b.IsNorm) (h : mulO a b = some c) :
    c.val = a.val * b.val ∧ c.IsNorm := by
  unfold mulO at h
  split at h
  · rename_i hfit
    obtain rfl := Option.some.inj h
    exact mul_spec a b ha hb (mul_ok a b ha hb hfit)
  · exact absurd h (by simp)

public theorem addO_spec {a b c : BigNat} (h : addO a b = some c) :
    c.val = a.val + b.val ∧ c.IsNorm := by
  unfold addO at h
  split at h
  · rename_i hfit
    obtain rfl := Option.some.inj h
    exact add_spec a b (add_ok a b hfit)
  · exact absurd h (by simp)

public theorem addMulO_spec {a q b c : BigNat} (hq : q.IsNorm) (hb : b.IsNorm)
    (h : addMulO a q b = some c) : c.val = a.val + q.val * b.val ∧ c.IsNorm := by
  unfold addMulO at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨vp, -⟩ := mulO_spec hq hb hp
  obtain ⟨vc, nc⟩ := addO_spec hc
  exact ⟨by rw [vc, vp], nc⟩

public theorem shiftO_spec {a c : BigNat} {k : USize} (h : shiftO a k = some c) :
    c.val = a.val * 2 ^ (64 * k.toNat) := by
  unfold shiftO at h
  split at h
  · rename_i hfit
    obtain rfl := Option.some.inj h
    exact (val_shiftDigits a k (shiftDigits_ok a k hfit)).1
  · exact absurd h (by simp)

public theorem divModO_spec {a b q r : BigNat} (ha : a.IsNorm) (hb : b.IsNorm)
    (h : divModO a b = some (q, r)) :
    q.val = a.val / b.val ∧ r.val = a.val % b.val ∧ q.IsNorm ∧ r.IsNorm := by
  unfold divModO at h
  split at h
  · rename_i hfit
    have e := Option.some.inj h
    have := divMod_spec a b ha hb (divMod_ok a b ha hb hfit)
    rw [e] at this
    exact this
  · exact absurd h (by simp)

/-! ## Products by two digits -/

public theorem mulAdd2_step (u v x y k : UInt64) (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63) :
    (u * x + v * y + k).toNat +
        (u.mulHi x + v.mulHi y + (if u * x + v * y < u * x then 1 else 0) +
          (if u * x + v * y + k < u * x + v * y then 1 else 0)).toNat * 2 ^ 64 =
      u.toNat * x.toNat + v.toNat * y.toNat + k.toNat := by
  have hP := UInt64.toNat_mulHi_mul_add u x
  have hQ := UInt64.toNat_mulHi_mul_add v y
  have hPb := prod_le u x hu
  have hQb := prod_le v y hv
  generalize u.toNat * x.toNat = P at *
  generalize v.toNat * y.toNat = Q at *
  generalize u * x = Pl at *
  generalize v * y = Ql at *
  generalize u.mulHi x = Ph at *
  generalize v.mulHi y = Qh at *
  have := k.toNat_lt; have := Pl.toNat_lt; have := Ql.toNat_lt
  have := Ph.toNat_lt; have := Qh.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at *
  split <;> split <;> rename_i h1 h2 <;>
    simp only [UInt64.toNat_zero, UInt64.toNat_one] at * <;> lia

public theorem mulAdd2Loop_spec (x y : BigNat) (n : USize) (u v : UInt64)
    (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63) (i : USize) (k : UInt64) (c : BigNat) (hc hi)
    (hinv : c.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) =
      u.toNat * x.valUpTo i.toNat + v.toNat * y.valUpTo i.toNat) :
    (mulAdd2Loop x y n u v i k c hc hi).n = c.n ∧
      ∃ k' : UInt64, (mulAdd2Loop x y n u v i k c hc hi).valUpTo n.toNat +
          k'.toNat * 2 ^ (64 * n.toNat) =
        u.toNat * x.valUpTo n.toNat + v.toNat * y.valUpTo n.toNat := by
  fun_induction mulAdd2Loop x y n u v i k c hc hi with
  | case1 i k c hc hi h hi' xi yi pl l1 h1 l2 ih =>
    have e := toNat_succ_of_lt h
    obtain ⟨r1, r2⟩ := ih (by
      rw [e, BigNat.valUpTo_set_succ]
      simp only [BigNat.valUpTo]
      have hs := mulAdd2_step u v xi yi k hu hv
      have hx : xi.toNat = x.digit i.toNat := getOr0_toNat x i
      have hy : yi.toNat = y.digit i.toNat := getOr0_toNat y i
      rw [hx, hy] at hs
      rw [show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = T at *
      simp only [pl, l1, h1, l2] at *
      grind)
    exact ⟨by simpa using r1, r2⟩
  | case2 i k c hc hi h =>
    have hin : i.toNat = n.toNat := by have := not_lt_toNat h; lia
    exact ⟨rfl, k, by rw [← hin]; exact hinv⟩

public theorem mulAdd2_spec {x y z : BigNat} {u v : UInt64} (hu : u.toNat < 2 ^ 63)
    (hv : v.toNat < 2 ^ 63) (h : mulAdd2 x y u v = some z) :
    z.val = u.toNat * x.val + v.toNat * y.val ∧ z.IsNorm := by
  unfold mulAdd2 at h
  dsimp only at h
  split at h
  · rename_i hfit
    obtain rfl := Option.some.inj h
    have hm : (maxUsize x y + 1).toNat = max x.n y.n + 1 := by
      have := maxUsize_le x y
      have := maxBytes_lt
      have := one_le_maxBytes
      rw [toNat_succ_of_lt_size (by lia), maxUsize_toNat]
    obtain ⟨n1, k', hv'⟩ := mulAdd2Loop_spec x y (maxUsize x y + 1) u v hu hv 0 0
      (BigNat.zeros (maxUsize x y + 1) hfit) (by simp) (by simp) (by simp [BigNat.valUpTo])
    simp only [BigNat.n_zeros] at n1
    generalize mulAdd2Loop _ _ _ _ _ _ _ _ _ _ = c at n1 hv'
    rw [hm] at hv' n1
    rw [BigNat.valUpTo_of_n_le x _ (by lia), BigNat.valUpTo_of_n_le y _ (by lia)] at hv'
    have hc : c.valUpTo (max x.n y.n + 1) = c.val := by rw [BigNat.val, n1]
    rw [hc] at hv'
    have hx := x.val_lt
    have hy := y.val_lt
    have px : 2 ^ (64 * x.n) ≤ 2 ^ (64 * max x.n y.n) := Nat.pow_le_pow_right (by lia) (by lia)
    have py : 2 ^ (64 * y.n) ≤ 2 ^ (64 * max x.n y.n) := Nat.pow_le_pow_right (by lia) (by lia)
    have bx : u.toNat * x.val ≤ (2 ^ 63 - 1) * 2 ^ (64 * max x.n y.n) :=
      Nat.mul_le_mul (by lia) (by lia)
    have by' : v.toNat * y.val ≤ (2 ^ 63 - 1) * 2 ^ (64 * max x.n y.n) :=
      Nat.mul_le_mul (by lia) (by lia)
    have e : 2 ^ (64 * (max x.n y.n + 1)) = 2 ^ (64 * max x.n y.n) * 2 ^ 64 := by
      rw [show 64 * (max x.n y.n + 1) = 64 * max x.n y.n + 64 by lia, Nat.pow_add]
    rw [e] at hv'
    have hk : k'.toNat = 0 := by
      generalize 2 ^ (64 * max x.n y.n) = T at *
      rcases Nat.eq_zero_or_pos k'.toNat with h0 | h0
      · exact h0
      · exfalso
        have : T * 2 ^ 64 ≤ k'.toNat * (T * 2 ^ 64) := Nat.le_mul_of_pos_left _ h0
        have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
        lia
    rw [hk, Nat.zero_mul, Nat.add_zero] at hv'
    exact ⟨by rw [BigNat.val_normalize, hv'], BigNat.isNorm_normalize _⟩
  · exact absurd h (by simp)

/-! ## Matrix algebra -/

public theorem det_mul_nat (a b c d e f g h : Nat) (h1 : a * d = b * c + 1)
    (h2 : e * h = f * g + 1) :
    (a * e + b * g) * (c * f + d * h) = (a * f + b * h) * (c * e + d * g) + 1 := by
  have h1' : (a : Int) * d = b * c + 1 := by exact_mod_cast h1
  have h2' : (e : Int) * h = f * g + 1 := by exact_mod_cast h2
  have : ((a * e + b * g) * (c * f + d * h) : Int) = (a * f + b * h) * (c * e + d * g) + 1 := by
    grind
  exact_mod_cast this

public theorem fwd_of_inv (a b x y u00 u01 u10 u11 : Nat) (hdet : u00 * u11 = u01 * u10 + 1)
    (hx : x + u01 * b = u11 * a) (hy : y + u10 * a = u00 * b) :
    a = u00 * x + u01 * y ∧ b = u10 * x + u11 * y := by
  have hdet' : (u00 : Int) * u11 = u01 * u10 + 1 := by exact_mod_cast hdet
  have hx' : (x : Int) = u11 * a - u01 * b := by lia
  have hy' : (y : Int) = u00 * b - u10 * a := by lia
  constructor
  · have : (a : Int) = u00 * x + u01 * y := by rw [hx', hy']; grind
    exact_mod_cast this
  · have : (b : Int) = u10 * x + u11 * y := by rw [hx', hy']; grind
    exact_mod_cast this

public theorem inv_of_fwd (a b x y u00 u01 u10 u11 : Nat) (hdet : u00 * u11 = u01 * u10 + 1)
    (ha : a = u00 * x + u01 * y) (hb : b = u10 * x + u11 * y) :
    x + u01 * b = u11 * a ∧ y + u10 * a = u00 * b := by
  have hdet' : (u00 : Int) * u11 = u01 * u10 + 1 := by exact_mod_cast hdet
  constructor
  · have : (x : Int) + u01 * b = u11 * a := by subst ha hb; push_cast; grind
    exact_mod_cast this
  · have : (y : Int) + u10 * a = u00 * b := by subst ha hb; push_cast; grind
    exact_mod_cast this

public theorem split_fwd (a b ah bh al bl α β x y u00 u01 u10 u11 P : Nat)
    (ha : a = ah * P + al) (hb : b = bh * P + bl)
    (hah : ah = u00 * α + u01 * β) (hbh : bh = u10 * α + u11 * β)
    (hdet : u00 * u11 = u01 * u10 + 1)
    (hx : x + u01 * bl = α * P + u11 * al) (hy : y + u10 * al = β * P + u00 * bl) :
    a = u00 * x + u01 * y ∧ b = u10 * x + u11 * y := by
  have hx' : (x : Int) = α * P + u11 * al - u01 * bl := by lia
  have hy' : (y : Int) = β * P + u00 * bl - u10 * al := by lia
  have hdet' : (u00 : Int) * u11 = u01 * u10 + 1 := by exact_mod_cast hdet
  constructor
  · have : (a : Int) = u00 * x + u01 * y := by rw [hx', hy']; subst ha hah; push_cast; grind
    exact_mod_cast this
  · have : (b : Int) = u10 * x + u11 * y := by rw [hx', hy']; subst hb hbh; push_cast; grind
    exact_mod_cast this

/-- A matrix of normalized entries and determinant `1`. -/
@[expose] public def BigMat.Ok (M : BigMat) : Prop :=
  M.u00.IsNorm ∧ M.u01.IsNorm ∧ M.u10.IsNorm ∧ M.u11.IsNorm ∧
    M.u00.val * M.u11.val = M.u01.val * M.u10.val + 1

/--
What half-gcd computes from `a` and `b`: a matrix `M` of determinant `1` and normalized `x` and `y`
with `(a, b) = M (x, y)`.
-/
@[expose] public def HgcdPost (a b : Nat) (r : BigMat × BigNat × BigNat) : Prop :=
  r.1.Ok ∧ r.2.1.IsNorm ∧ r.2.2.IsNorm ∧
    a = r.1.u00.val * r.2.1.val + r.1.u01.val * r.2.2.val ∧
    b = r.1.u10.val * r.2.1.val + r.1.u11.val * r.2.2.val

public theorem one_post (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) :
    HgcdPost a.val b.val (BigMat.one (), a, b) := by
  obtain ⟨v1, n1⟩ := val_ofUInt64 1
  simp only [HgcdPost, BigMat.Ok, BigMat.one, v1, BigNat.val_empty, UInt64.toNat_one]
  exact ⟨⟨n1, BigNat.isNorm_empty, BigNat.isNorm_empty, n1, trivial⟩, ha, hb, by lia, by lia⟩

/-- A matrix of determinant `1` keeps the greatest common divisor. -/
public theorem gcd_of_post (a b : Nat) (r : BigMat × BigNat × BigNat) (h : HgcdPost a b r) :
    Nat.gcd r.2.1.val r.2.2.val = Nat.gcd a b := by
  obtain ⟨⟨-, -, -, -, hdet⟩, -, -, ha, hb⟩ := h
  obtain ⟨hx, hy⟩ := inv_of_fwd _ _ _ _ _ _ _ _ hdet ha hb
  exact gcd_of_det _ _ _ _ _ _ _ _ hx hy hdet

public theorem mulDigit_post (a0 b0 : Nat) (M : BigMat) (a b x y : BigNat) (S : DigitMat)
    (M' : BigMat) (hM : HgcdPost a0 b0 (M, a, b)) (h00 : S.u00.toNat < 2 ^ 63)
    (h01 : S.u01.toNat < 2 ^ 63) (h10 : S.u10.toNat < 2 ^ 63) (h11 : S.u11.toNat < 2 ^ 63)
    (hdet : S.u00.toNat * S.u11.toNat = S.u01.toNat * S.u10.toNat + 1) (nx : x.IsNorm)
    (ny : y.IsNorm) (ha : a.val = S.u00.toNat * x.val + S.u01.toNat * y.val)
    (hb : b.val = S.u10.toNat * x.val + S.u11.toNat * y.val) (h : M.mulDigit S = some M') :
    HgcdPost a0 b0 (M', x, y) := by
  obtain ⟨⟨-, -, -, -, hdM⟩, -, -, ha0, hb0⟩ := hM
  unfold BigMat.mulDigit at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e00, he00, e01, he01, e10, he10, e11, he11, rfl⟩ := h
  obtain ⟨v00, n00⟩ := mulAdd2_spec h00 h10 he00
  obtain ⟨v01, n01⟩ := mulAdd2_spec h01 h11 he01
  obtain ⟨v10, n10⟩ := mulAdd2_spec h00 h10 he10
  obtain ⟨v11, n11⟩ := mulAdd2_spec h01 h11 he11
  simp only at ha0 hb0
  refine ⟨⟨n00, n01, n10, n11, ?_⟩, nx, ny, ?_, ?_⟩ <;> simp only [v00, v01, v10, v11]
  · have := det_mul_nat _ _ _ _ _ _ _ _ hdM hdet
    grind
  · rw [ha0, ha, hb]; grind
  · rw [hb0, ha, hb]; grind

public theorem mul_post (a0 b0 : Nat) (M N P : BigMat) (a b x y : BigNat)
    (hM : HgcdPost a0 b0 (M, a, b)) (hN : HgcdPost a.val b.val (N, x, y)) (h : M.mul N = some P) :
    HgcdPost a0 b0 (P, x, y) := by
  obtain ⟨⟨m00, m01, m10, m11, hdM⟩, -, -, ha0, hb0⟩ := hM
  obtain ⟨⟨k00, k01, k10, k11, hdN⟩, nx, ny, ha, hb⟩ := hN
  unfold BigMat.mul at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨p1, hp1, p2, hp2, e00, he00, p3, hp3, p4, hp4, e01, he01, p5, hp5, p6, hp6, e10, he10,
    p7, hp7, p8, hp8, e11, he11, rfl⟩ := h
  obtain ⟨v1, -⟩ := mulO_spec m00 k00 hp1
  obtain ⟨v2, -⟩ := mulO_spec m01 k10 hp2
  obtain ⟨v3, -⟩ := mulO_spec m00 k01 hp3
  obtain ⟨v4, -⟩ := mulO_spec m01 k11 hp4
  obtain ⟨v5, -⟩ := mulO_spec m10 k00 hp5
  obtain ⟨v6, -⟩ := mulO_spec m11 k10 hp6
  obtain ⟨v7, -⟩ := mulO_spec m10 k01 hp7
  obtain ⟨v8, -⟩ := mulO_spec m11 k11 hp8
  obtain ⟨w00, n00⟩ := addO_spec he00
  obtain ⟨w01, n01⟩ := addO_spec he01
  obtain ⟨w10, n10⟩ := addO_spec he10
  obtain ⟨w11, n11⟩ := addO_spec he11
  simp only at ha0 hb0 ha hb
  refine ⟨⟨n00, n01, n10, n11, ?_⟩, nx, ny, ?_, ?_⟩ <;>
    simp only [w00, w01, w10, w11, v1, v2, v3, v4, v5, v6, v7, v8]
  · exact det_mul_nat _ _ _ _ _ _ _ _ hdM hdN
  · rw [ha0, ha, hb]; grind
  · rw [hb0, ha, hb]; grind

/-! ## Lehmer steps -/

public theorem lehmerWin_spec (a b : BigNat) (ah al bh bl : UInt64) (sa sb : BigNat) (S : DigitMat)
    (x y : BigNat) (h : lehmerWin a b ah al bh bl sa sb = some (S, x, y)) :
    S.u00.toNat < 2 ^ 63 ∧ S.u01.toNat < 2 ^ 63 ∧ S.u10.toNat < 2 ^ 63 ∧ S.u11.toNat < 2 ^ 63 ∧
      S.u00.toNat * S.u11.toNat = S.u01.toNat * S.u10.toNat + 1 ∧ x.IsNorm ∧ y.IsNorm ∧
      a.val = S.u00.toNat * x.val + S.u01.toNat * y.val ∧
      b.val = S.u10.toNat * x.val + S.u11.toNat * y.val := by
  unfold lehmerWin at h
  dsimp only at h
  generalize hm : hgcd2 _ _ _ _ = m at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨-, hlt⟩, hdet⟩ := hc
  obtain ⟨h00, h01, h10, h11⟩ := lt_of_or_shr _ _ _ _ hlt
  have hdet := detOne_spec m h00 h01 h10 h11 hdet
  have hn := maxUsize_toNat a b
  generalize hr : @dite (BigNat × BigNat × Bool) (maxUsize a b ≤ a.usize ∧ maxUsize a b ≤ b.usize) _ _ _ = r at h
  obtain ⟨n1, n2, hv⟩ : r.1.n = (maxUsize a b).toNat ∧ r.2.1.n = (maxUsize a b).toNat ∧
      (r.2.2 = true →
        (r.1.valUpTo (maxUsize a b).toNat : Int) =
            m.u11.toNat * a.valUpTo (maxUsize a b).toNat -
              m.u01.toNat * b.valUpTo (maxUsize a b).toNat ∧
          (r.2.1.valUpTo (maxUsize a b).toNat : Int) =
            m.u00.toNat * b.valUpTo (maxUsize a b).toNat -
              m.u10.toNat * a.valUpTo (maxUsize a b).toNat) := by
    subst hr
    split
    · obtain ⟨r1, r2, r3⟩ := lehmerLoopFull_spec a b (maxUsize a b) _ _ m.u11 m.u01 m.u00 m.u10
        h11 h01 h00 h10 0 0 0 _ _ _ _ _ (by simp [BigNat.valUpTo, sval_zero])
        (by simp [BigNat.valUpTo, sval_zero])
      exact ⟨r1.trans (n_scratch ..), r2.trans (n_scratch ..), r3⟩
    · obtain ⟨r1, r2, r3⟩ := lehmerLoop_spec a b (maxUsize a b) m.u11 m.u01 m.u00 m.u10
        h11 h01 h00 h10 0 0 0 _ _ _ _ _ (by simp [BigNat.valUpTo, sval_zero])
        (by simp [BigNat.valUpTo, sval_zero])
      exact ⟨r1.trans (n_scratch ..), r2.trans (n_scratch ..), r3⟩
  clear hr
  obtain ⟨c, d, ok⟩ := r
  simp only at h n1 n2 hv
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hok
  obtain ⟨hc, hd⟩ := hv hok
  have va : a.valUpTo (maxUsize a b).toNat = a.val := BigNat.valUpTo_of_n_le _ _ (by lia)
  have vb : b.valUpTo (maxUsize a b).toNat = b.val := BigNat.valUpTo_of_n_le _ _ (by lia)
  have vc : c.valUpTo (maxUsize a b).toNat = c.val := by rw [BigNat.val, n1]
  have vd : d.valUpTo (maxUsize a b).toNat = d.val := by rw [BigNat.val, n2]
  rw [va, vb, vc] at hc
  rw [va, vb, vd] at hd
  have hc' : c.val + m.u01.toNat * b.val = m.u11.toNat * a.val := by
    have := congrArg (· + (m.u01.toNat * b.val : Int)) hc
    simp only [Int.sub_add_cancel] at this
    exact_mod_cast this
  have hd' : d.val + m.u10.toNat * a.val = m.u00.toNat * b.val := by
    have := congrArg (· + (m.u10.toNat * a.val : Int)) hd
    simp only [Int.sub_add_cancel] at this
    exact_mod_cast this
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨fa, fb⟩ := fwd_of_inv _ _ _ _ _ _ _ _ hdet hc' hd'
  refine ⟨h00, h01, h10, h11, hdet, BigNat.isNorm_normalize _, BigNat.isNorm_normalize _, ?_,
    ?_⟩ <;>
    rw [BigNat.val_normalize, BigNat.val_normalize] <;> assumption

public theorem lehmerTop_spec (a b : BigNat) (n : USize) (sa sb : BigNat) (S : DigitMat)
    (x y : BigNat) (h : lehmerTop a b n sa sb = some (S, x, y)) :
    S.u00.toNat < 2 ^ 63 ∧ S.u01.toNat < 2 ^ 63 ∧ S.u10.toNat < 2 ^ 63 ∧ S.u11.toNat < 2 ^ 63 ∧
      S.u00.toNat * S.u11.toNat = S.u01.toNat * S.u10.toNat + 1 ∧ x.IsNorm ∧ y.IsNorm ∧
      a.val = S.u00.toNat * x.val + S.u01.toNat * y.val ∧
      b.val = S.u10.toNat * x.val + S.u11.toNat * y.val :=
  lehmerWin_spec _ _ _ _ _ _ _ _ _ _ _ h

public theorem compare_ne_gt {a b : Nat} : (compare a b != .gt) = true ↔ a ≤ b := by
  rw [bne_iff_ne, ne_eq, Nat.compare_eq_gt]; lia

public theorem compare_eq_lt' {a b : Nat} : (compare a b == .lt) = true ↔ a < b := by
  rw [beq_iff_eq, Nat.compare_eq_lt]

/-- A successful Lehmer step preserves the greatest common divisor and makes progress. -/
public theorem lehmerStep_spec (a b sa sb : BigNat) (r : GcdNext) (ha : a.IsNorm) (hb : b.IsNorm)
    (h : lehmerStep a b sa sb = some r) :
    r.x.IsNorm ∧ r.y.IsNorm ∧ Nat.gcd r.x.val r.y.val = Nat.gcd a.val b.val ∧ r.x.val ≤ a.val ∧
      r.y.val ≤ b.val ∧ (r.x.val < a.val ∨ r.y.val < b.val) := by
  unfold lehmerStep at h
  split at h
  · rename_i S x' y' hw
    split at h
    · cases Option.some.inj h
      rename_i hcmp
      obtain ⟨-, -, -, -, hdet, nx, ny, fa, fb⟩ := lehmerTop_spec _ _ _ _ _ _ _ _ hw
      rw [cmp_spec _ _ nx ha, cmp_spec _ _ ny hb] at hcmp
      simp only [Bool.and_eq_true, Bool.or_eq_true, compare_ne_gt, compare_eq_lt'] at hcmp
      obtain ⟨hx, hy⟩ := inv_of_fwd _ _ _ _ _ _ _ _ hdet fa fb
      exact ⟨nx, ny, gcd_of_det _ _ _ _ _ _ _ _ hx hy hdet, by lia⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

public theorem hgcdLehmer_spec (s : USize) (a b sa sb : BigNat) (S : DigitMat) (x y : BigNat)
    (h : hgcdLehmer s a b sa sb = some (S, x, y)) :
    S.u00.toNat < 2 ^ 63 ∧ S.u01.toNat < 2 ^ 63 ∧ S.u10.toNat < 2 ^ 63 ∧ S.u11.toNat < 2 ^ 63 ∧
      S.u00.toNat * S.u11.toNat = S.u01.toNat * S.u10.toNat + 1 ∧ x.IsNorm ∧ y.IsNorm ∧
      a.val = S.u00.toNat * x.val + S.u01.toNat * y.val ∧
      b.val = S.u10.toNat * x.val + S.u11.toNat * y.val := by
  unfold hgcdLehmer at h
  split at h
  · exact absurd h (by simp)
  dsimp only at h
  split at h
  · rename_i S' x' y' hw
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      split at hw
      · exact lehmerWin_spec _ _ _ _ _ _ _ _ _ _ _ hw
      · exact lehmerTop_spec _ _ _ _ _ _ _ _ hw
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## Steps of Euclid's algorithm -/

public theorem euclidStep_post (s : USize) (a0 b0 : Nat) (M : BigMat) (a b : BigNat)
    (hM : HgcdPost a0 b0 (M, a, b)) (r : Bool × BigMat × BigNat × BigNat)
    (h : euclidStep s a b M = some r) : HgcdPost a0 b0 (r.2.1, r.2.2.1, r.2.2.2) := by
  have hM' := hM
  obtain ⟨⟨m00, m01, m10, m11, hdM⟩, na, nb, ha0, hb0⟩ := hM
  unfold euclidStep at h
  split at h
  · simp only [bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, rr⟩, hqr, h⟩ := h
    obtain ⟨vq, vr, nq, nr⟩ := divModO_spec nb na hqr
    split at h
    · obtain rfl := Option.some.inj h
      exact hM'
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e00, he00, e10, he10, h⟩ := h
      subst h
      obtain ⟨v00, n00⟩ := addMulO_spec nq m01 he00
      obtain ⟨v10, n10⟩ := addMulO_spec nq m11 he10
      simp only at ha0 hb0
      have hbq := Nat.div_add_mod b.val a.val
      refine ⟨⟨n00, m01, n10, m11, ?_⟩, na, nr, ?_, ?_⟩ <;> simp only [v00, v10, vq, vr]
      · grind
      · rw [ha0]; rw [← hbq]; grind
      · rw [hb0]; rw [← hbq]; grind
  · simp only [bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, rr⟩, hqr, h⟩ := h
    obtain ⟨vq, vr, nq, nr⟩ := divModO_spec na nb hqr
    split at h
    · obtain rfl := Option.some.inj h
      exact hM'
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e01, he01, e11, he11, h⟩ := h
      subst h
      obtain ⟨v01, n01⟩ := addMulO_spec nq m00 he01
      obtain ⟨v11, n11⟩ := addMulO_spec nq m10 he11
      simp only at ha0 hb0
      have haq := Nat.div_add_mod a.val b.val
      refine ⟨⟨m00, n01, m10, n11, ?_⟩, nr, nb, ?_, ?_⟩ <;> simp only [v01, v11, vq, vr]
      · grind
      · rw [ha0]; rw [← haq]; grind
      · rw [hb0]; rw [← haq]; grind

public theorem hgcdBase_post (s : USize) (a0 b0 : Nat) : ∀ (fuel : Nat) (a b : BigNat) (M : BigMat)
    (sa sb : BigNat) (r : BigMat × BigNat × BigNat), HgcdPost a0 b0 (M, a, b) →
      hgcdBase s fuel a b M sa sb = some r → HgcdPost a0 b0 r := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b M sa sb r hM h
    simp only [hgcdBase, Option.some.injEq] at h
    subst h; exact hM
  | succ fuel ih =>
    intro a b M sa sb r hM h
    simp only [hgcdBase] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h; exact hM
    split at h
    · rename_i S x y hl
      obtain ⟨h00, h01, h10, h11, hdet, nx, ny, ha, hb⟩ := hgcdLehmer_spec s a b sa sb S x y hl
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨M', hM', h⟩ := h
      exact ih x y M' a b r
        (mulDigit_post a0 b0 M a b x y S M' hM h00 h01 h10 h11 hdet nx ny ha hb hM') h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ok, M', a', b'⟩, he, h⟩ := h
      have := euclidStep_post s a0 b0 M a b hM _ he
      dsimp only at h this
      split at h
      · exact ih a' b' M' _ _ r this h
      · simp only [Option.some.injEq] at h
        subst h; exact hM

/-! ## Half-gcd -/

public theorem slice_hi (a : BigNat) (p m : USize) (hm : a.n ≤ m.toNat) :
    (slice a p m).val = a.val / 2 ^ (64 * p.toNat) ∧ (slice a p m).IsNorm := by
  have hlt := a.val_lt
  by_cases hp : p.toNat ≤ m.toNat
  · obtain ⟨v, nm⟩ := val_slice' a p m hp
    refine ⟨?_, nm⟩
    rw [v, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by lia) (by lia))
  · have h0 := (n_slice_le a p m).1
    have hn : (slice a p m).n = 0 := by lia
    have hv : (slice a p m).val = 0 := by rw [BigNat.val, hn]; rfl
    refine ⟨?_, Or.inl hn⟩
    rw [hv, Nat.div_eq_of_lt]
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by lia) (by lia))

public theorem slice_lo (a : BigNat) (p : USize) :
    (slice a 0 p).val = a.val % 2 ^ (64 * p.toNat) ∧ (slice a 0 p).IsNorm := by
  obtain ⟨v, nm⟩ := val_slice' a 0 p (by simp)
  simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.sub_zero] at v
  exact ⟨v, nm⟩

public theorem applySplit_post (M : BigMat) (α β a b : BigNat) (p : USize) (x y : BigNat)
    (hM : HgcdPost (a.val / 2 ^ (64 * p.toNat)) (b.val / 2 ^ (64 * p.toNat)) (M, α, β))
    (h : applySplit M α β a b p = some (x, y)) : HgcdPost a.val b.val (M, x, y) := by
  have hOk' : M.Ok := hM.1
  simp only [HgcdPost, BigMat.Ok] at hM
  obtain ⟨⟨m00, m01, m10, m11, hdM⟩, nα, nβ, hah, hbh⟩ := hM
  unfold applySplit at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, hs1, t1, ht1, X, hX, X', hX', s2, hs2, t2, ht2, Y, hY, Y', hY', h⟩ := h
  obtain ⟨val_al, nal⟩ := slice_lo a p
  obtain ⟨val_bl, nbl⟩ := slice_lo b p
  have vs1 := shiftO_spec hs1
  obtain ⟨vt1, -⟩ := mulO_spec m11 nal ht1
  obtain ⟨vX, nX⟩ := addO_spec hX
  obtain ⟨vX', nX'⟩ := mulO_spec m01 nbl hX'
  have vs2 := shiftO_spec hs2
  obtain ⟨vt2, -⟩ := mulO_spec m00 nbl ht2
  obtain ⟨vY, nY⟩ := addO_spec hY
  obtain ⟨vY', nY'⟩ := mulO_spec m10 nal hY'
  split at h
  · exact absurd h (by simp)
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or, cmp_spec _ _ nX nX', cmp_spec _ _ nY nY',
    Nat.compare_eq_lt, Nat.not_lt] at hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨vx, nx⟩ := sub_spec X X' nX nX'
  obtain ⟨vy, ny⟩ := sub_spec Y Y' nY nY'
  refine ⟨hOk', nx, ny, ?_⟩
  simp only
  rw [vx, vy]
  exact split_fwd a.val b.val (a.val / 2 ^ (64 * p.toNat)) (b.val / 2 ^ (64 * p.toNat))
    (slice a 0 p).val (slice b 0 p).val α.val β.val (X.val - X'.val) (Y.val - Y'.val)
    M.u00.val M.u01.val M.u10.val M.u11.val (2 ^ (64 * p.toNat))
    (by rw [val_al]; exact (Nat.div_add_mod' _ _).symm)
    (by rw [val_bl]; exact (Nat.div_add_mod' _ _).symm)
    hah hbh hdM
    (by rw [vX, vs1, vt1] at hc1 ⊢; rw [vX'] at hc1 ⊢; lia)
    (by rw [vY, vs2, vt2] at hc2 ⊢; rw [vY'] at hc2 ⊢; lia)

public theorem hgcd_post : ∀ (fuel : Nat) (a b : BigNat) (r : BigMat × BigNat × BigNat),
    a.IsNorm → b.IsNorm → hgcd fuel a b = some r → HgcdPost a.val b.val r := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b r ha hb h
    simp only [hgcd, Option.some.injEq] at h
    subst h; exact one_post a b ha hb
  | succ fuel ih =>
    intro a b r ha hb h
    simp only [hgcd] at h
    have hn := maxUsize_toNat a b
    split at h
    · simp only [Option.some.injEq] at h
      subst h; exact one_post a b ha hb
    split at h
    · exact hgcdBase_post _ _ _ _ _ _ _ _ _ r (one_post a b ha hb) h
    simp only [bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨M₁, α, β⟩, h1, h⟩ := h
    obtain ⟨vas, nas⟩ := slice_hi a ((maxUsize a b >>> 1) + 1) (maxUsize a b) (by lia)
    obtain ⟨vbs, nbs⟩ := slice_hi b ((maxUsize a b >>> 1) + 1) (maxUsize a b) (by lia)
    have P1 := ih _ _ _ nas nbs h1
    rw [vas, vbs] at P1
    obtain ⟨⟨a₁, b₁⟩, h2, h⟩ := h
    have P2 := applySplit_post M₁ α β a b _ a₁ b₁ P1 h2
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h; exact P2
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨ok, M₂, a₂, b₂⟩, h3, h⟩ := h
    have P3 := euclidStep_post _ _ _ M₁ a₁ b₁ P2 _ h3
    dsimp only at P3
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h; exact P3
    simp only [Option.bind_eq_some_iff] at h
    have na₂ := P3.2.1
    have nb₂ := P3.2.2.1
    have hm := maxUsize_toNat a₂ b₂
    obtain ⟨⟨M₃, γ, δ⟩, h4, h⟩ := h
    obtain ⟨vas₂, nas₂⟩ := slice_hi a₂ ((2 : USize) * ((maxUsize a b >>> 1) + 1) - maxUsize a₂ b₂)
      (maxUsize a₂ b₂) (by lia)
    obtain ⟨vbs₂, nbs₂⟩ := slice_hi b₂ ((2 : USize) * ((maxUsize a b >>> 1) + 1) - maxUsize a₂ b₂)
      (maxUsize a₂ b₂) (by lia)
    have P4 := ih _ _ _ nas₂ nbs₂ h4
    rw [vas₂, vbs₂] at P4
    obtain ⟨⟨a₃, b₃⟩, h5, h⟩ := h
    have P5 := applySplit_post M₃ γ δ a₂ b₂ _ a₃ b₃ P4 h5
    obtain ⟨P, h6, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    exact mul_post _ _ M₂ M₃ P a₂ b₂ a₃ b₃ P3 P5 h6

/-- A successful step of half-gcd preserves the greatest common divisor and makes progress. -/
public theorem hgcdStep_spec (a b x y : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (h : hgcdStep a b = some (x, y)) :
    x.IsNorm ∧ y.IsNorm ∧ Nat.gcd x.val y.val = Nat.gcd a.val b.val ∧ x.val ≤ a.val ∧
      y.val ≤ b.val ∧ (x.val < a.val ∨ y.val < b.val) := by
  unfold hgcdStep at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨M, α, β⟩, h1, h⟩ := h
  have hn := maxUsize_toNat a b
  obtain ⟨vas, nas⟩ := slice_hi a (maxUsize a b - maxUsize a b / 3) (maxUsize a b) (by lia)
  obtain ⟨vbs, nbs⟩ := slice_hi b (maxUsize a b - maxUsize a b / 3) (maxUsize a b) (by lia)
  have P1 := hgcd_post _ _ _ _ nas nbs h1
  rw [vas, vbs] at P1
  obtain ⟨⟨x', y'⟩, h2, h⟩ := h
  have P2 := applySplit_post M α β a b _ x' y' P1 h2
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rename_i hcmp
    have nx := P2.2.1
    have ny := P2.2.2.1
    rw [cmp_spec _ _ nx ha, cmp_spec _ _ ny hb] at hcmp
    simp only [Bool.and_eq_true, Bool.or_eq_true, compare_ne_gt, compare_eq_lt'] at hcmp
    exact ⟨nx, ny, gcd_of_post _ _ _ P2, by lia⟩
  · exact absurd h (by simp)

/-! ## The algorithm -/

public theorem pos_of_one_lt (a : BigNat) (ha : a.IsNorm) (h : 1 < a.n) : 0 < a.val := by
  have := a.pow_le_val ha (by lia)
  have := Nat.two_pow_pos (64 * (a.n - 1))
  lia

/-- What a step of `gcd` computes. -/
@[expose] public def GcdStepPost (a b : BigNat) (r : GcdNext) : Prop :=
  r.x.IsNorm ∧ r.y.IsNorm ∧ Nat.gcd r.x.val r.y.val = Nat.gcd a.val b.val ∧
    r.x.val + 2 * r.y.val < a.val + 2 * b.val ∧ (r.x.val ≤ a.val ∨ r.x.val ≤ b.val) ∧
    (r.y.val ≤ a.val ∨ r.y.val ≤ b.val)

public theorem gcdDigit_post (a b : BigNat) (x y : UInt64) (sa sb : BigNat) (hb : 0 < b.val)
    (h : Nat.gcd x.toNat y.toNat = Nat.gcd a.val b.val) :
    GcdStepPost a b ⟨ofUInt64 (gcdDigit x y), BigNat.empty, sa, sb⟩ := by
  obtain ⟨v, n⟩ := val_ofUInt64 (gcdDigit x y)
  rw [gcdDigit_toNat, h] at v
  have := Nat.gcd_le_right a.val hb
  refine ⟨n, BigNat.isNorm_empty, ?_, ?_, ?_, ?_⟩ <;>
    simp only [v, BigNat.val_empty, Nat.gcd_zero_right] <;> lia

/-- A step of `gcd` preserves the greatest common divisor and makes progress. -/
public theorem gcdStep_spec (a b sa sb : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hb0 : 0 < b.val)
    (hok : (gcdStep a b sa sb).ok) : GcdStepPost a b (gcdStep a b sa sb).get := by
  revert hok
  unfold gcdStep
  dsimp only
  split
  · next h1 =>
    rw [usize_le_one] at h1
    have va := val_of_n_le_one a h1
    split
    · next h2 =>
      rw [usize_le_one] at h2
      intro _
      exact gcdDigit_post a b _ _ _ _ hb0 (by rw [va, val_of_n_le_one b h2])
    · split
      · next h0 =>
        intro _
        have h0' : low64 a = 0 := by simpa using h0
        have : a.val = 0 := by rw [← va, h0']; rfl
        refine ⟨hb, BigNat.isNorm_empty, ?_, ?_, ?_, ?_⟩ <;>
          simp [this] <;> lia
      · next h0 =>
        intro _
        have h0' : 0 < (low64 a).toNat := by
          have : low64 a ≠ 0 := by simpa using h0
          have : (low64 a).toNat ≠ 0 := fun h' => this (UInt64.toNat_inj.mp (by rw [h']; rfl))
          lia
        apply gcdDigit_post a b _ _ _ _ hb0
        rw [(val_divModSmall b _ h0').2.1, va, Nat.gcd_comm, ← Nat.gcd_rec]
  · next h1 =>
    rw [usize_le_one] at h1
    split
    · next h2 =>
      rw [usize_le_one] at h2
      intro _
      have vb := val_of_n_le_one b h2
      apply gcdDigit_post a b _ _ _ _ hb0
      rw [(val_divModSmall a _ (by lia)).2.1, vb, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    · next h2 =>
      rw [usize_le_one] at h2
      have ha0 := pos_of_one_lt a ha (by lia)
      generalize hp : reduceStep a b sa sb = p
      have hp' : ∀ r, p = some r → r.x.IsNorm ∧ r.y.IsNorm ∧
          Nat.gcd r.x.val r.y.val = Nat.gcd a.val b.val ∧ r.x.val ≤ a.val ∧ r.y.val ≤ b.val ∧
            (r.x.val < a.val ∨ r.y.val < b.val) := by
        intro r hq; subst hq; unfold reduceStep at hp; split at hp
        · exact absurd hp (by simp)
        split at hp
        · split at hp
          · rename_i x y hq
            cases Option.some.inj hp
            exact hgcdStep_spec a b x y ha hb hq
          · exact lehmerStep_spec a b sa sb r ha hb hp
        · exact lehmerStep_spec a b sa sb r ha hb hp
      split
      · next _ q =>
        intro _
        obtain ⟨nx, ny, hg, hx, hy, hxy⟩ := hp' q rfl
        simp only [Res.pure_get]
        refine ⟨nx, ny, hg, ?_, ?_, ?_⟩ <;> lia
      · split
        · next hlt =>
          rw [cmp_spec _ _ ha hb] at hlt
          simp only [beq_iff_eq, Nat.compare_eq_lt] at hlt
          simp only [Res.bind_ok, Res.bind_get]
          split
          · simp only [Res.pure_get, Res.pure_ok, and_true]
            intro hok
            obtain ⟨-, hr, -, nr⟩ := divMod_spec b a hb ha hok
            have := Nat.mod_lt b.val ha0
            refine ⟨ha, nr, ?_, ?_, ?_, ?_⟩ <;> simp only [hr]
            · rw [Nat.gcd_comm, ← Nat.gcd_rec]
            all_goals lia
          · -- `remainderNotBelowDivisor` is unreachable
            next hc =>
            simp only [Res.pure_ok, and_true]
            intro hok
            obtain ⟨-, hr, -, nr⟩ := divMod_spec b a hb ha hok
            rw [cmp_spec _ _ nr ha, hr, Nat.compare_eq_lt.mpr (Nat.mod_lt _ ha0)] at hc
            exact absurd rfl hc
        · next hlt =>
          rw [cmp_spec _ _ ha hb] at hlt
          simp only [beq_iff_eq, Nat.compare_eq_lt] at hlt
          simp only [Res.bind_ok, Res.bind_get]
          split
          · simp only [Res.pure_get, Res.pure_ok, and_true]
            intro hok
            obtain ⟨-, hr, -, nr⟩ := divMod_spec a b ha hb hok
            have := Nat.mod_lt a.val hb0
            refine ⟨hb, nr, ?_, ?_, ?_, ?_⟩ <;> simp only [hr]
            · rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
            all_goals lia
          · -- `remainderNotBelowDivisor` is unreachable
            next hc =>
            simp only [Res.pure_ok, and_true]
            intro hok
            obtain ⟨-, hr, -, nr⟩ := divMod_spec a b ha hb hok
            rw [cmp_spec _ _ nr hb, hr, Nat.compare_eq_lt.mpr (Nat.mod_lt _ hb0)] at hc
            exact absurd rfl hc

/-- A step of `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcdStep_ok (a b sa sb : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcdStep a b sa sb).ok := by
  unfold gcdStep
  dsimp only
  split
  · split
    · simp
    · split <;> simp
  · next h1 =>
    rw [usize_le_one] at h1
    split
    · simp
    · next h2 =>
      rw [usize_le_one] at h2
      have ha0 := pos_of_one_lt a ha (by lia)
      have hb0 := pos_of_one_lt b hb (by lia)
      split
      · simp
      · split
        · have hok := divMod_ok b a hb ha (by lia)
          obtain ⟨-, hr, -, nr⟩ := divMod_spec b a hb ha hok
          have hc : cmp (divMod b a).get.2 a = .lt := by
            rw [cmp_spec _ _ nr ha, hr]; exact Nat.compare_eq_lt.mpr (Nat.mod_lt _ ha0)
          simp [hok, hc]
        · have hok := divMod_ok a b ha hb (by lia)
          obtain ⟨-, hr, -, nr⟩ := divMod_spec a b ha hb hok
          have hc : cmp (divMod a b).get.2 b = .lt := by
            rw [cmp_spec _ _ nr hb, hr]; exact Nat.compare_eq_lt.mpr (Nat.mod_lt _ hb0)
          simp [hok, hc]

open Std.WP in
public theorem gcdStep_triple (a b sa sb : BigNat) (E : Unit → Prop) :
    ⦃ a.IsNorm ∧ b.IsNorm ∧ 0 < b.val ∧ (¬(gcdStep a b sa sb).ok → E ()) ⦄ gcdStep a b sa sb
    ⦃ fun r => GcdStepPost a b r; E ⦄ :=
  ⟨fun ⟨ha, hb, hb0, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨gcdStep_spec a b sa sb ha hb hb0, hE⟩⟩

public theorem val_of_usize_eq_zero (b : BigNat) (h : b.usize = 0) : b.val = 0 := by
  have : b.n = 0 := by rw [← b.usize_toNat, h]; rfl
  simp [BigNat.val, this, BigNat.valUpTo]

/-- `gcdLoop` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcdLoop_spec (a b sa sb : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hok : (gcdLoop a b sa sb).ok) :
    (gcdLoop a b sa sb).get.val = Nat.gcd a.val b.val ∧ (gcdLoop a b sa sb).get.IsNorm := by
  fun_induction gcdLoop a b sa sb with
  | case1 a b sa sb h0 =>
    rw [val_of_usize_eq_zero b h0, Nat.gcd_zero_right]
    exact ⟨rfl, ha⟩
  | case2 a b sa sb h0 ih =>
    simp only [Res.bind_ok, Res.bind_get, Res.attach_ok, Res.attach_get] at hok ⊢
    have hb0 : 0 < b.val := (usize_bne_zero_iff b hb).mp (by simpa using h0)
    obtain ⟨n1, n2, hg, -⟩ := gcdStep_spec a b sa sb ha hb hb0 hok.1
    obtain ⟨e1, e2⟩ := ih ⟨_, rfl⟩ n1 n2 hok.2
    exact ⟨e1.trans hg, e2⟩

/-- `gcdLoop` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcdLoop_ok (a b sa sb : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcdLoop a b sa sb).ok := by
  fun_induction gcdLoop a b sa sb with
  | case1 => trivial
  | case2 a b sa sb h0 ih =>
    simp only [Res.bind_ok, Res.attach_ok, Res.attach_get]
    have hb0 : 0 < b.val := (usize_bne_zero_iff b hb).mp (by simpa using h0)
    have hs := gcdStep_ok a b sa sb ha hb hfit
    have hp := gcdStep_spec a b sa sb ha hb hb0 hs
    refine ⟨hs, ih ⟨_, rfl⟩ hp.1 hp.2.1 ?_⟩
    unfold GcdStepPost at hp
    grind

/-! ## Two digits -/

public theorem rem21_toNat (hi lo d : UInt64) (hd : d ≠ 0) :
    (rem21 hi lo d).toNat = val21 hi lo % d.toNat := by
  have hd' : 0 < d.toNat := Nat.pos_of_ne_zero fun h => hd (UInt64.toNat_inj.mp (by simp [h]))
  have hr : (hi % d).toNat = hi.toNat % d.toNat := UInt64.toNat_mod hi d
  have hrl : (hi % d).toNat < d.toNat := by rw [hr]; exact Nat.mod_lt _ hd'
  have hq := UInt64.toNat_divWide (lo := lo) hrl
  rw [hr] at hq
  have hmod : val21 hi lo % d.toNat = ((hi.toNat % d.toNat) * 2 ^ 64 + lo.toNat) % d.toNat := by
    unfold val21
    simp only [Nat.add_mod (_ * 2 ^ 64), Nat.mul_mod _ (2 ^ 64), Nat.mod_mod]
  rw [hmod]
  unfold rem21
  generalize hN : (hi.toNat % d.toNat) * 2 ^ 64 + lo.toNat = N at hq
  have hdm := Nat.div_add_mod N d.toNat
  have hml := Nat.mod_lt N hd'
  have hdl := d.toNat_lt
  have hll := lo.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq]
  generalize N / d.toNat = Q at *
  generalize N % d.toNat = R at *
  have : d.toNat * Q = Q * d.toNat := Nat.mul_comm _ _
  generalize Q * d.toNat = P at *
  generalize hi.toNat % d.toNat = H at *
  lia

public theorem lt21_iff (ah al bh bl : UInt64) :
    lt21 ah al bh bl = true ↔ val21 ah al < val21 bh bl := by
  have := al.toNat_lt; have := bl.toNat_lt
  simp only [lt21, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, val21]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      lia
    · rw [h1]; lia
  · intro h
    rcases Nat.lt_or_ge ah.toNat bh.toNat with h' | h'
    · exact Or.inl h'
    · right
      rcases Nat.eq_or_lt_of_le h' with e | e
      · rw [e] at h; exact ⟨e.symm, by lia⟩
      · have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt e)
        rw [Nat.succ_mul] at this
        lia

public theorem quot21_spec (ah al bh bl : UInt64) (_hb : bh ≠ 0) (hle : val21 bh bl ≤ val21 ah al) :
    1 ≤ (quot21 ah bh).toNat ∧ (quot21 ah bh).toNat * val21 bh bl ≤ val21 ah al := by
  unfold quot21
  dsimp only
  have hbl := bl.toNat_lt
  split
  · exact ⟨by simp, by simpa using hle⟩
  · next hq =>
    have hq' : (ah / (bh + 1)).toNat ≠ 0 := fun e => hq (by
      rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [e]; rfl))
    rw [UInt64.toNat_div] at hq' ⊢
    have hb1 : (bh + 1).toNat = bh.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      rcases Nat.lt_or_ge (bh.toNat + 1) (2 ^ 64) with e | e
      · exact Nat.mod_eq_of_lt e
      · exfalso; apply hq'
        rw [UInt64.toNat_add, UInt64.toNat_one, show bh.toNat + 1 = 2 ^ 64 by
          have := bh.toNat_lt; lia]
        simp
    rw [hb1] at hq' ⊢
    refine ⟨Nat.pos_of_ne_zero hq', ?_⟩
    have hd := Nat.div_mul_le_self ah.toNat (bh.toNat + 1)
    unfold val21
    have h1 : ah.toNat / (bh.toNat + 1) * (bh.toNat * 2 ^ 64 + bl.toNat) ≤
        ah.toNat / (bh.toNat + 1) * ((bh.toNat + 1) * 2 ^ 64) :=
      Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul]; lia)
    have h2 : ah.toNat / (bh.toNat + 1) * ((bh.toNat + 1) * 2 ^ 64) ≤ ah.toNat * 2 ^ 64 := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hd
    lia

public theorem mul21_spec (q bh bl : UInt64) (h : q.toNat * val21 bh bl < 2 ^ 128) :
    val21 (q * bh + UInt64.mulHi q bl) (q * bl) = q.toNat * val21 bh bl := by
  unfold val21 at *
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mulHi, UInt64.toNat_mul]
  rw [Nat.mul_add, ← Nat.mul_assoc] at h ⊢
  generalize q.toNat * bh.toNat = H at *
  generalize q.toNat * bl.toNat = P at *
  lia

public theorem sub21_spec (ah al ph pl : UInt64) (h : val21 ph pl ≤ val21 ah al) :
    val21 (ah - ph - (if al < pl then 1 else 0)) (al - pl) = val21 ah al - val21 ph pl := by
  unfold val21 at *
  have := ah.toNat_lt; have := al.toNat_lt; have := ph.toNat_lt; have := pl.toNat_lt
  split
  · next hc =>
    rw [UInt64.lt_iff_toNat_lt] at hc
    rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_one]
    lia
  · next hc =>
    rw [UInt64.lt_iff_toNat_lt] at hc
    rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_zero]
    lia

/-- `gcd21` computes `Nat.gcd` unless it returns `0`. -/
public theorem gcd21_spec (fuel : Nat) :
    ∀ ah al bh bl, gcd21 fuel ah al bh bl ≠ 0 →
      (gcd21 fuel ah al bh bl).toNat = Nat.gcd (val21 ah al) (val21 bh bl) := by
  induction fuel with
  | zero => intro _ _ _ _ h; exact absurd rfl h
  | succ fuel ih =>
    intro ah al bh bl hne
    have e0 : (0 : UInt64).toNat = 0 := rfl
    revert hne
    simp only [gcd21]
    split
    · next hb =>
      have hb' : bh = 0 := by simpa using hb
      split
      · next hl =>
        have hl' : bl = 0 := by simpa using hl
        split
        · next ha =>
          have ha' : ah = 0 := by simpa using ha
          intro _
          simp [val21, ha', hb', hl', e0]
        · intro h; exact absurd rfl h
      · next hl =>
        have hl' : bl ≠ 0 := by simpa using hl
        intro _
        rw [gcdDigit_toNat, rem21_toNat _ _ _ hl', Nat.gcd_comm, ← Nat.gcd_rec]
        simp [val21, hb', e0, Nat.gcd_comm]
    · next hb =>
      have hb' : bh ≠ 0 := by simpa using hb
      split
      · next hlt =>
        intro hne
        rw [ih _ _ _ _ hne, Nat.gcd_comm]
      · next hlt =>
        intro hne
        rw [ih _ _ _ _ hne]
        have hle : val21 bh bl ≤ val21 ah al :=
          Nat.le_of_not_lt fun h' => hlt ((lt21_iff _ _ _ _).mpr h')
        obtain ⟨q1, qle⟩ := quot21_spec ah al bh bl hb' hle
        have hm := mul21_spec (quot21 ah bh) bh bl (Nat.lt_of_le_of_lt qle (val21_lt _ _))
        have hs := sub21_spec ah al _ _ (by rw [hm]; exact qle)
        rw [hs, hm]
        rw [← Nat.gcd_add_mul_right_right (val21 bh bl) (val21 ah al - _) (quot21 ah bh).toNat,
          Nat.sub_add_cancel qle, Nat.gcd_comm]

/-- `gcd` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcd_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (gcd a b).ok) :
    (gcd a b).get.val = Nat.gcd a.val b.val ∧ (gcd a b).get.IsNorm := by
  revert hok
  unfold gcd
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only
    split
    · next hg =>
      intro _
      have hg' : gcd21 gcd21Fuel (getOr0 a 1) (getOr0 a 0) (getOr0 b 1) (getOr0 b 0) ≠ 0 := by
        simpa using hg
      obtain ⟨v, n⟩ := val_ofUInt64 (gcd21 gcd21Fuel (getOr0 a 1) (getOr0 a 0) (getOr0 b 1) (getOr0 b 0))
      refine ⟨?_, n⟩
      rw [Res.pure_get, v, gcd21_spec _ _ _ _ _ hg', val21_getOr0 a (n_le_two a h.1),
        val21_getOr0 b (n_le_two b h.2)]
    · exact gcdLoop_spec a b a b ha hb
  · exact gcdLoop_spec a b a b ha hb

/-- `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcd_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcd a b).ok := by
  unfold gcd
  split
  · dsimp only
    split
    · trivial
    · exact gcdLoop_ok a b a b ha hb hfit
  · exact gcdLoop_ok a b a b ha hb hfit

end Lean.Runtime.Big
