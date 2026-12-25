module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Mul.Toom3

/-! Correctness of the Toom-4 recomposition. -/

namespace Lean.Runtime.Big

open BigNat

private theorem toom4c_frame_valFrom {c c' : BigNat} {o l : Nat} (hf : Frame c c' o l) (q L : Nat)
    (h : q ≤ o ∧ o + l ≤ q + L) :
    c'.valFrom q L + 2 ^ (64 * (o - q)) * c.valFrom o l =
      c.valFrom q L + 2 ^ (64 * (o - q)) * c'.valFrom o l := by
  obtain ⟨r, hr⟩ : ∃ r, L = (o - q) + (l + r) := ⟨q + L - o - l, by lia⟩
  subst hr
  rw [c.valFrom_add q (o - q) (l + r), c'.valFrom_add q (o - q) (l + r),
    show q + (o - q) = o by lia, c.valFrom_add o l r, c'.valFrom_add o l r,
    hf.valFrom q (o - q) (Or.inl (by lia)), hf.valFrom (o + l) r (Or.inr (by lia))]
  generalize (2 : Nat) ^ (64 * (o - q)) = Y
  generalize (2 : Nat) ^ (64 * l) = Z
  grind

/-- A window holding a value below `2^(64 m)` splits into that value and zeros. -/
private theorem toom4c_split_lt (c : BigNat) (o l m V : Nat) (h : c.valFrom o l = V)
    (hV : V < 2 ^ (64 * m)) (hm : m ≤ l) :
    c.valFrom o m = V ∧ c.valFrom (o + m) (l - m) = 0 := by
  have e := c.valFrom_add o m (l - m)
  rw [show m + (l - m) = l by lia, h] at e
  have hlo := c.valFrom_lt o m
  have hz : c.valFrom (o + m) (l - m) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    have : 2 ^ (64 * m) ≤ 2 ^ (64 * m) * c.valFrom (o + m) (l - m) :=
      Nat.le_mul_of_pos_right _ hp
    lia
  rw [hz, Nat.mul_zero, Nat.add_zero] at e
  exact ⟨e.symm, hz⟩

private theorem toom4c_mod_aux (L Y D M : Nat) (hL : L < D) :
    L + D * (Y % M) = (L + D * Y) % (D * M) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hd := Nat.div_add_mod Y M
  have hr := Nat.mod_lt Y hM
  have e : L + D * Y = (L + D * (Y % M)) + (D * M) * (Y / M) := by
    rw [Nat.mul_assoc]
    conv => lhs; rw [← hd]
    rw [Nat.mul_add]; lia
  have : D * (Y % M + 1) ≤ D * M := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one] at this
  have hlt : L + D * (Y % M) < D * M := by lia
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Adding into the top part `[o + d, o + l)` of a window adds `2^(64 d)` times as much. -/
private theorem toom4c_shift_add {c c' : BigNat} {o l d x : Nat} (hd : d ≤ l)
    (hv : c'.valFrom (o + d) (l - d) = (c.valFrom (o + d) (l - d) + x) % 2 ^ (64 * (l - d)))
    (hf : Frame c c' (o + d) (l - d)) :
    c'.valFrom o l = (c.valFrom o l + 2 ^ (64 * d) * x) % 2 ^ (64 * l) := by
  have e := c.valFrom_add o d (l - d)
  have e' := c'.valFrom_add o d (l - d)
  rw [show d + (l - d) = l by lia] at e e'
  rw [e', e, hf.valFrom o d (Or.inl (by lia)), hv,
    show 64 * l = 64 * d + 64 * (l - d) by lia, Nat.pow_add,
    toom4c_mod_aux _ _ _ _ (c.valFrom_lt o d)]
  congr 1
  rw [Nat.mul_add]; lia

private theorem toom4c_compose_aux {c C1 C2 C3 C4 C5 C6 C7 C8 : BigNat} {o : USize} {n k : Nat}
    {r0 ri : BigNat} {x1 x2 x3 x4 x5 : Nat}
    {L0 z2 q2 p3 z3 q3 p4 q4 p5 q5 p6 q6 p7 q7 p8 q8 : USize}
    (hk : 6 * k ≤ 2 * n) (h0 : r0.n ≤ 2 * k) (hi : ri.n + 6 * k ≤ 2 * n)
    (z : C1.valFrom o.toNat L0.toNat = 0 ∧ Frame c C1 o.toNat L0.toNat) (hL0 : L0.toNat = 2 * n)
    (s2 : C2.valFrom o.toNat q2.toNat = r0.valFrom z2.toNat q2.toNat ∧ Frame C1 C2 o.toNat q2.toNat)
    (hz2 : z2.toNat = 0) (hq2 : q2.toNat = r0.n)
    (s3 : C3.valFrom p3.toNat q3.toNat = ri.valFrom z3.toNat q3.toNat ∧
      Frame C2 C3 p3.toNat q3.toNat)
    (hp3 : p3.toNat = o.toNat + 6 * k) (hz3 : z3.toNat = 0) (hq3 : q3.toNat = ri.n)
    (s4 : C4.valFrom p4.toNat q4.toNat = (C3.valFrom p4.toNat q4.toNat + x1) % 2 ^ (64 * q4.toNat) ∧
      Frame C3 C4 p4.toNat q4.toNat)
    (hp4 : p4.toNat = o.toNat + 1 * k) (hq4 : q4.toNat = 2 * n - 1 * k)
    (s5 : C5.valFrom p5.toNat q5.toNat = (C4.valFrom p5.toNat q5.toNat + x2) % 2 ^ (64 * q5.toNat) ∧
      Frame C4 C5 p5.toNat q5.toNat)
    (hp5 : p5.toNat = o.toNat + 2 * k) (hq5 : q5.toNat = 2 * n - 2 * k)
    (s6 : C6.valFrom p6.toNat q6.toNat = (C5.valFrom p6.toNat q6.toNat + x3) % 2 ^ (64 * q6.toNat) ∧
      Frame C5 C6 p6.toNat q6.toNat)
    (hp6 : p6.toNat = o.toNat + 3 * k) (hq6 : q6.toNat = 2 * n - 3 * k)
    (s7 : C7.valFrom p7.toNat q7.toNat = (C6.valFrom p7.toNat q7.toNat + x4) % 2 ^ (64 * q7.toNat) ∧
      Frame C6 C7 p7.toNat q7.toNat)
    (hp7 : p7.toNat = o.toNat + 4 * k) (hq7 : q7.toNat = 2 * n - 4 * k)
    (s8 : C8.valFrom p8.toNat q8.toNat = (C7.valFrom p8.toNat q8.toNat + x5) % 2 ^ (64 * q8.toNat) ∧
      Frame C7 C8 p8.toNat q8.toNat)
    (hp8 : p8.toNat = o.toNat + 5 * k) (hq8 : q8.toNat = 2 * n - 5 * k) :
    C8.valFrom o.toNat (2 * n) =
        (r0.val + x1 * 2 ^ (64 * k) + x2 * 2 ^ (64 * (2 * k)) + x3 * 2 ^ (64 * (3 * k)) +
          x4 * 2 ^ (64 * (4 * k)) + x5 * 2 ^ (64 * (5 * k)) + ri.val * 2 ^ (64 * (6 * k))) %
          2 ^ (64 * (2 * n)) ∧
      Frame c C8 o.toNat (2 * n) := by
  rw [hL0] at z
  rw [hz2, hq2, ← BigNat.val_eq_valFrom] at s2
  rw [hz3, hq3, hp3, ← BigNat.val_eq_valFrom] at s3
  rw [hp4, hq4] at s4
  rw [hp5, hq5] at s5
  rw [hp6, hq6] at s6
  rw [hp7, hq7] at s7
  rw [hp8, hq8] at s8
  have hr0 : r0.val < 2 ^ (64 * (6 * k)) :=
    Nat.lt_of_lt_of_le r0.val_lt (Nat.pow_le_pow_right (by lia) (by lia))
  have v2 : C2.valFrom o.toNat (2 * n) = r0.val := by
    have f := toom4c_frame_valFrom s2.2 o.toNat (2 * n) (by lia)
    have := (toom4c_split_lt C1 o.toNat (2 * n) r0.n 0 z.1 (Nat.two_pow_pos _) (by lia)).1
    rw [this, s2.1, z.1] at f
    simpa using f
  have v2' : C2.valFrom (o.toNat + 6 * k) ri.n = 0 := by
    have a := (toom4c_split_lt C2 o.toNat (2 * n) (6 * k) r0.val v2 hr0 (by lia)).2
    exact (toom4c_split_lt C2 _ _ ri.n 0 a (Nat.two_pow_pos _) (by lia)).1
  have v3 : C3.valFrom o.toNat (2 * n) = r0.val + 2 ^ (64 * (6 * k)) * ri.val := by
    have f := toom4c_frame_valFrom s3.2 o.toNat (2 * n) (by lia)
    rw [v2', s3.1, v2, show o.toNat + 6 * k - o.toNat = 6 * k by lia] at f
    simpa using f
  have v4 := toom4c_shift_add (o := o.toNat) (l := 2 * n) (d := 1 * k) (by lia) s4.1 s4.2
  have v5 := toom4c_shift_add (o := o.toNat) (l := 2 * n) (d := 2 * k) (by lia) s5.1 s5.2
  have v6 := toom4c_shift_add (o := o.toNat) (l := 2 * n) (d := 3 * k) (by lia) s6.1 s6.2
  have v7 := toom4c_shift_add (o := o.toNat) (l := 2 * n) (d := 4 * k) (by lia) s7.1 s7.2
  have v8 := toom4c_shift_add (o := o.toNat) (l := 2 * n) (d := 5 * k) (by lia) s8.1 s8.2
  refine ⟨?_, ?_⟩
  · rw [v8, v7, v6, v5, v4, v3]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
    congr 1
    rw [Nat.one_mul]
    grind
  · exact ((((((z.2.trans s2.2 (by lia)).trans s3.2 (by lia)).trans s4.2 (by lia)).trans
      s5.2 (by lia)).trans s6.2 (by lia)).trans s7.2 (by lia)).trans s8.2 (by lia)

public theorem toom4Compose_spec (c : BigNat) (co n k : USize) (hc hk) (r0 e1 e2 e3 e4 e5 ri : BigNat)
    (h0 hi) :
    (toom4Compose c co n k hc hk r0 e1 e2 e3 e4 e5 ri h0 hi).valFrom co.toNat (2 * n.toNat) =
        (r0.val + e1.val * 2 ^ (64 * k.toNat) + e2.val * 2 ^ (64 * (2 * k.toNat)) +
          e3.val * 2 ^ (64 * (3 * k.toNat)) + e4.val * 2 ^ (64 * (4 * k.toNat)) +
          e5.val * 2 ^ (64 * (5 * k.toNat)) + ri.val * 2 ^ (64 * (6 * k.toNat))) %
            2 ^ (64 * (2 * n.toNat)) ∧
      Frame c (toom4Compose c co n k hc hk r0 e1 e2 e3 e4 e5 ri h0 hi) co.toNat (2 * n.toNat) := by
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by lia)).trans (by lia)
  have ek1 : (k * 1).toNat = 1 * k.toNat := by
    have e : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec1 : (co + k * 1).toNat = co.toNat + 1 * k.toNat := by
    rw [c.add_toNat (by rw [ek1]; lia), ek1]
  have el1 : (n + n - k * 1).toNat = 2 * n.toNat - 1 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek1]; lia)), en, ek1]
  have ek2 : (k * 2).toNat = 2 * k.toNat := by
    have e : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec2 : (co + k * 2).toNat = co.toNat + 2 * k.toNat := by
    rw [c.add_toNat (by rw [ek2]; lia), ek2]
  have el2 : (n + n - k * 2).toNat = 2 * n.toNat - 2 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek2]; lia)), en, ek2]
  have ek3 : (k * 3).toNat = 3 * k.toNat := by
    have e : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec3 : (co + k * 3).toNat = co.toNat + 3 * k.toNat := by
    rw [c.add_toNat (by rw [ek3]; lia), ek3]
  have el3 : (n + n - k * 3).toNat = 2 * n.toNat - 3 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek3]; lia)), en, ek3]
  have ek4 : (k * 4).toNat = 4 * k.toNat := by
    have e : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec4 : (co + k * 4).toNat = co.toNat + 4 * k.toNat := by
    rw [c.add_toNat (by rw [ek4]; lia), ek4]
  have el4 : (n + n - k * 4).toNat = 2 * n.toNat - 4 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek4]; lia)), en, ek4]
  have ek5 : (k * 5).toNat = 5 * k.toNat := by
    have e : (5 : USize).toNat = 5 := usize_lit_toNat 5 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec5 : (co + k * 5).toNat = co.toNat + 5 * k.toNat := by
    rw [c.add_toNat (by rw [ek5]; lia), ek5]
  have el5 : (n + n - k * 5).toNat = 2 * n.toNat - 5 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek5]; lia)), en, ek5]
  have ek6 : (k * 6).toNat = 6 * k.toNat := by
    have e : (6 : USize).toNat = 6 := usize_lit_toNat 6 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by have := c.n_small; lia), Nat.mul_comm]
  have ec6 : (co + k * 6).toNat = co.toNat + 6 * k.toNat := by
    rw [c.add_toNat (by rw [ek6]; lia), ek6]
  have el6 : (n + n - k * 6).toNat = 2 * n.toNat - 6 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek6]; lia)), en, ek6]
  dsimp only [toom4Compose]
  apply toom4c_compose_aux hk h0 hi
  case s8 => exact addClamp_spec _ _ _ _ _
  case s7 => exact addClamp_spec _ _ _ _ _
  case s6 => exact addClamp_spec _ _ _ _ _
  case s5 => exact addClamp_spec _ _ _ _ _
  case s4 => exact addClamp_spec _ _ _ _ _
  case s3 => exact copyWin_spec _ _ _ _ _ _ _
  case s2 => exact copyWin_spec _ _ _ _ _ _ _
  case z => exact zeroWin_spec _ _ _ _
  all_goals first | assumption | simp [usize_toNat]

end Lean.Runtime.Big
