/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Verif.Init.Data.Nat.Big.Bits

/-!
Correctness of `gcd`.

None of the proofs looks at how `hgcd2` computes its matrix: a Lehmer step checks the matrix and the
results, and the checks alone imply that the step preserves the greatest common divisor and makes
progress.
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
  omega

public theorem prod_le (u x : UInt64) (hu : u.toNat < 2 ^ 63) :
    u.toNat * x.toNat ≤ (2 ^ 63 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by have := x.toNat_lt; omega)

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
    split <;> split <;> omega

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
  have hAb : a.toNat * d.toNat ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hBb : b.toNat * c.toNat ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := congrArg UInt64.toNat h1
  have h2 := congrArg UInt64.toNat h2
  have hl : b * c + 1 = 0 ↔ (b * c).toNat = 2 ^ 64 - 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero]
    have := (b * c).toNat_lt; omega
  generalize a.toNat * d.toNat = A at *
  generalize b.toNat * c.toNat = B at *
  generalize a * d = Al at *
  generalize b * c = Bl at *
  generalize a.mulHi d = Ah at *
  generalize b.mulHi c = Bh at *
  have := Al.toNat_lt; have := Bl.toNat_lt; have := Ah.toNat_lt; have := Bh.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_one] at h1 h2
  split at h1 <;> simp only [UInt64.toNat_one, UInt64.toNat_zero] at h1 <;> rename_i h3 <;>
    rw [hl] at h3 <;> omega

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
  omega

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
  have hc' : c = u * a - v * b := by omega
  have hd' : d = w * b - z * a := by omega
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

/-- One digit of the invariant of `lehmerLoop`. -/
public theorem lehmer_inv_succ (c : BigNat) (x y : BigNat) (i : USize) (h) (u v k : UInt64)
    (hu : u.toNat < 2 ^ 63) (hv : v.toNat < 2 ^ 63)
    (hinv : (c.valUpTo i.toNat : Int) + sval k * 2 ^ (64 * i.toNat) =
      u.toNat * x.valUpTo i.toNat - v.toNat * y.valUpTo i.toNat) :
    let xi := getOr0 x i
    let yi := getOr0 y i
    let sl := u * xi - v * yi + k
    let sh := u.mulHi xi - v.mulHi yi - (if u * xi < v * yi then 1 else 0) +
      (if k >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) +
      (if sl < u * xi - v * yi then 1 else 0)
    ((c.set i h sl).valUpTo (i.toNat + 1) : Int) + sval sh * 2 ^ (64 * (i.toNat + 1)) =
      u.toNat * x.valUpTo (i.toNat + 1) - v.toNat * y.valUpTo (i.toNat + 1) := by
  intro xi yi sl sh
  have hs := lehmer_step u v xi yi k hu hv
  rw [BigNat.valUpTo_set_succ]
  simp only [BigNat.valUpTo]
  rw [show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by omega, Int.pow_add]
  have hx : xi.toNat = x.digit i.toNat := getOr0_toNat x i
  have hy : yi.toNat = y.digit i.toNat := getOr0_toNat y i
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
    obtain ⟨r1, r2, r3⟩ := ih (by rw [e]; exact lehmer_inv_succ c x y i _ u v k1 hu hv h1)
      (by rw [e]; exact lehmer_inv_succ d y x i _ w z k2 hw hz h2)
    exact ⟨by simpa using r1, by simpa using r2, r3⟩
  | case2 i k1 k2 c d hc hd hi h =>
    refine ⟨rfl, rfl, fun hok => ?_⟩
    have hin : i.toNat = n.toNat := by have := not_lt_toNat h; omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    rw [sval_zero] at h1 h2
    rw [← hin]
    exact ⟨by simpa using h1, by simpa using h2⟩

public theorem compare_ne_gt {a b : Nat} : (compare a b != .gt) = true ↔ a ≤ b := by
  rw [bne_iff_ne, ne_eq, Nat.compare_eq_gt]; omega

public theorem compare_eq_lt' {a b : Nat} : (compare a b == .lt) = true ↔ a < b := by
  rw [beq_iff_eq, Nat.compare_eq_lt]

/-- A successful Lehmer step preserves the greatest common divisor and makes progress. -/
public theorem lehmerStep_spec (a b x y : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (h : lehmerStep a b = some (x, y)) :
    x.IsNorm ∧ y.IsNorm ∧ Nat.gcd x.val y.val = Nat.gcd a.val b.val ∧ x.val ≤ a.val ∧
      y.val ≤ b.val ∧ (x.val < a.val ∨ y.val < b.val) := by
  unfold lehmerStep at h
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
  obtain ⟨n1, n2, hv⟩ := lehmerLoop_spec a b (maxUsize a b) m.u11 m.u01 m.u00 m.u10 h11 h01 h00 h10
    0 0 0 (BigNat.zeros (maxUsize a b) (maxUsize_le a b)) (BigNat.zeros (maxUsize a b) (maxUsize_le a b))
    (by simp) (by simp) (by simp) (by simp [BigNat.valUpTo, sval_zero])
    (by simp [BigNat.valUpTo, sval_zero])
  revert n1 n2 hv h
  generalize lehmerLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = r
  obtain ⟨c, d, ok⟩ := r
  intro h n1 n2 hv
  simp only at h n1 n2 hv
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hok
  obtain ⟨hc, hd⟩ := hv hok
  simp only [BigNat.n_zeros] at n1 n2
  have va : a.valUpTo (maxUsize a b).toNat = a.val := BigNat.valUpTo_of_n_le _ _ (by omega)
  have vb : b.valUpTo (maxUsize a b).toNat = b.val := BigNat.valUpTo_of_n_le _ _ (by omega)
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
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hcmp
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have nx := BigNat.isNorm_normalize c
  have ny := BigNat.isNorm_normalize d
  rw [cmp_spec _ _ nx ha, cmp_spec _ _ ny hb, BigNat.val_normalize, BigNat.val_normalize] at hcmp
  simp only [Bool.and_eq_true, Bool.or_eq_true, compare_ne_gt, compare_eq_lt'] at hcmp
  refine ⟨nx, ny, ?_, ?_⟩
  · rw [BigNat.val_normalize, BigNat.val_normalize]
    exact gcd_of_det _ _ _ _ _ _ _ _ hc' hd' (by rw [Nat.mul_comm] at hdet; grind)
  · rw [BigNat.val_normalize, BigNat.val_normalize]; omega

/-! ## The algorithm -/

public theorem one_toNat : (1 : USize).toNat = 1 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem usize_le_one (a : BigNat) : a.usize ≤ 1 ↔ a.n ≤ 1 := by
  rw [USize.le_iff_toNat_le, a.usize_toNat, one_toNat]

public theorem val_of_n_le_one (a : BigNat) (h : a.n ≤ 1) : (low64 a).toNat = a.val := by
  rw [low64_spec, Nat.mod_eq_of_lt]
  have := a.val_lt
  have : 2 ^ (64 * a.n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

public theorem pos_of_one_lt (a : BigNat) (ha : a.IsNorm) (h : 1 < a.n) : 0 < a.val := by
  have := a.pow_le_val ha (by omega)
  have := Nat.two_pow_pos (64 * (a.n - 1))
  omega

/-- What a step of `gcd` computes. -/
@[expose] public def GcdStepPost (a b : BigNat) (r : BigNat × BigNat) : Prop :=
  r.1.IsNorm ∧ r.2.IsNorm ∧ Nat.gcd r.1.val r.2.val = Nat.gcd a.val b.val ∧
    r.1.val + 2 * r.2.val < a.val + 2 * b.val ∧ (r.1.val ≤ a.val ∨ r.1.val ≤ b.val) ∧
    (r.2.val ≤ a.val ∨ r.2.val ≤ b.val)

public theorem gcdDigit_post (a b : BigNat) (x y : UInt64) (hb : 0 < b.val)
    (h : Nat.gcd x.toNat y.toNat = Nat.gcd a.val b.val) :
    GcdStepPost a b (ofUInt64 (gcdDigit x y), BigNat.empty) := by
  obtain ⟨v, n⟩ := val_ofUInt64 (gcdDigit x y)
  rw [gcdDigit_toNat, h] at v
  have := Nat.gcd_le_right a.val hb
  refine ⟨n, BigNat.isNorm_empty, ?_, ?_, ?_, ?_⟩ <;>
    simp only [v, BigNat.val_empty, Nat.gcd_zero_right] <;> omega

/-- A step of `gcd` preserves the greatest common divisor and makes progress. -/
public theorem gcdStep_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hb0 : 0 < b.val)
    (hok : (gcdStep a b).ok) : GcdStepPost a b (gcdStep a b).get := by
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
      exact gcdDigit_post a b _ _ hb0 (by rw [va, val_of_n_le_one b h2])
    · split
      · next h0 =>
        intro _
        have h0' : low64 a = 0 := by simpa using h0
        have : a.val = 0 := by rw [← va, h0']; rfl
        refine ⟨hb, BigNat.isNorm_empty, ?_, ?_, ?_, ?_⟩ <;>
          simp [this] <;> omega
      · next h0 =>
        intro _
        have h0' : 0 < (low64 a).toNat := by
          have : low64 a ≠ 0 := by simpa using h0
          have : (low64 a).toNat ≠ 0 := fun h' => this (UInt64.toNat_inj.mp (by rw [h']; rfl))
          omega
        apply gcdDigit_post a b _ _ hb0
        rw [(val_divModSmall b _ h0').2.1, va, Nat.gcd_comm, ← Nat.gcd_rec]
  · next h1 =>
    rw [usize_le_one] at h1
    split
    · next h2 =>
      rw [usize_le_one] at h2
      intro _
      have vb := val_of_n_le_one b h2
      apply gcdDigit_post a b _ _ hb0
      rw [(val_divModSmall a _ (by omega)).2.1, vb, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    · next h2 =>
      rw [usize_le_one] at h2
      have ha0 := pos_of_one_lt a ha (by omega)
      generalize hp : (if b.usize + 1 < a.usize || a.usize + 1 < b.usize then none else lehmerStep a b) = p
      have hp' : ∀ q, p = some q → lehmerStep a b = some q := by
        intro q hq; subst hq; split at hp
        · exact absurd hp (by simp)
        · exact hp
      split
      · next _ q =>
        intro _
        obtain ⟨x, y⟩ := q
        obtain ⟨nx, ny, hg, hx, hy, hxy⟩ := lehmerStep_spec a b x y ha hb (hp' _ rfl)
        simp only [Res.pure_get]
        refine ⟨nx, ny, hg, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · split
        · next hlt =>
          rw [cmp_spec _ _ ha hb] at hlt
          simp only [beq_iff_eq, Nat.compare_eq_lt] at hlt
          simp only [Res.bind_ok, Res.bind_get, Res.pure_get, Res.pure_ok, and_true]
          intro hok
          obtain ⟨-, hr, -, nr⟩ := divMod_spec b a hb ha hok
          have := Nat.mod_lt b.val ha0
          refine ⟨ha, nr, ?_, ?_, ?_, ?_⟩ <;> simp only [hr]
          · rw [Nat.gcd_comm, ← Nat.gcd_rec]
          all_goals omega
        · next hlt =>
          rw [cmp_spec _ _ ha hb] at hlt
          simp only [beq_iff_eq, Nat.compare_eq_lt] at hlt
          simp only [Res.bind_ok, Res.bind_get, Res.pure_get, Res.pure_ok, and_true]
          intro hok
          obtain ⟨-, hr, -, nr⟩ := divMod_spec a b ha hb hok
          have := Nat.mod_lt a.val hb0
          refine ⟨hb, nr, ?_, ?_, ?_, ?_⟩ <;> simp only [hr]
          · rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
          all_goals omega

/-- A step of `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcdStep_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcdStep a b).ok := by
  unfold gcdStep
  dsimp only
  split
  · split
    · simp
    · split <;> simp
  · split
    · simp
    · split
      · simp
      · split <;> simp only [Res.bind_ok, Res.pure_ok, and_true] <;> apply divMod_ok <;>
          first | assumption | omega

open Std.WP in
public theorem gcdStep_triple (a b : BigNat) (E : Unit → Prop) :
    ⦃ a.IsNorm ∧ b.IsNorm ∧ 0 < b.val ∧ (¬(gcdStep a b).ok → E ()) ⦄ gcdStep a b
    ⦃ fun r => GcdStepPost a b r; E ⦄ :=
  ⟨fun ⟨ha, hb, hb0, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨gcdStep_spec a b ha hb hb0, hE⟩⟩

set_option experimental.vcgen true

open Std.WP in
/-- `gcd` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcd_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (gcd a b).ok) :
    (gcd a b).get.val = Nat.gcd a.val b.val ∧ (gcd a b).get.IsNorm := by
  refine Res.of_triple (P := fun r => r.val = Nat.gcd a.val b.val ∧ r.IsNorm) ?_ hok
  vcgen [gcd, gcdStep_triple] invariants
  | inv1 => WhileInvariant.mk fun exit (s : BigNat × BigNat) =>
      if exit then s.1.val = Nat.gcd a.val b.val ∧ s.1.IsNorm
      else s.1.IsNorm ∧ s.2.IsNorm ∧ Nat.gcd s.1.val s.2.val = Nat.gcd a.val b.val
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.1.val + 2 * s.2.val
  case vc9 =>
    rename_i s1 s2 _ _ hinv hne
    simp only [WhileInvariant.mk, ↓reduceIte, Bool.false_eq_true] at hinv ⊢
    obtain ⟨n1, n2, hg⟩ := hinv
    rw [usize_bne_zero_iff _ n2] at hne
    rw [← hg, show s2.val = 0 by omega, Nat.gcd_zero_right]
    exact ⟨rfl, n1⟩
  all_goals grind [usize_bne_zero_iff, GcdStepPost]

open Std.WP in
/-- `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcd_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcd a b).ok := by
  apply Res.ok_of_triple
  vcgen [gcd, gcdStep_triple] invariants
  | inv1 => WhileInvariant.mk fun _ (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ (2 * max s.1.n s.2.n + 8) * 8 ≤ maxBytes
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.1.val + 2 * s.2.val
  all_goals grind [usize_bne_zero_iff, GcdStepPost, gcdStep_ok]

end Lean.Runtime.Big
