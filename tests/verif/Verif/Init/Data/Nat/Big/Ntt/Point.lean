module

public import Verif.Init.Data.Nat.Big.Ntt.Coef

/-! The pointwise products. -/

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.mont_lt_2p (a b : UInt64) (ha : a.toNat < 2 * p.toNat) (hb : b.toNat < 2 * p.toNat) :
    a.toNat * b.toNat < 2 ^ 64 * p.toNat := by
  have := hP.lt
  have : a.toNat * b.toNat ≤ a.toNat * (2 * p.toNat) := Nat.mul_le_mul_left _ (by lia)
  have : a.toNat * (2 * p.toNat) < 2 ^ 64 * p.toNat := by
    rw [← Nat.mul_assoc, Nat.mul_comm a.toNat 2]
    exact Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
  lia

/-- The product of two residues below `4p` and `K`, below `2p`. -/
public theorem NttPrime.pmul (u v K : UInt64) (hu : u.toNat < 4 * p.toNat) (hv : v.toNat < 4 * p.toNat)
    (hK : K.toNat < p.toNat) :
    (mont p pinv (red (p + p) (mont p pinv (red (p + p) u) (red (p + p) v))) K).toNat < 2 * p.toNat ∧
      fp p.toNat (mont p pinv (red (p + p) (mont p pinv (red (p + p) u) (red (p + p) v))) K).toNat =
        fp p.toNat u.toNat * fp p.toNat v.toNat * rinv p pinv * mv p pinv K.toNat := by
  have h1 := hP.red2_lt u hu
  have h2 := hP.red2_lt v hv
  have hb := hP.mont_lt_2p _ _ h1 h2
  have h3 := hP.mont_lt _ _ hb
  have h4 := hP.red2_lt (mont p pinv (red (p + p) u) (red (p + p) v)) (by lia)
  have hb2 := hP.mont_lt_2p _ K h4 (by lia)
  refine ⟨hP.mont_lt _ _ hb2, ?_⟩
  rw [hP.mv_mont _ _ hb2, hP.fp_red2', hP.mv_mont _ _ hb]
  simp only [mv]; rw [hP.fp_red2', hP.fp_red2']; grind

public theorem pointMul_sem (K : UInt64) (hK : K.toNat < p.toNat) (b : BigNat) (g : Nat → Fin p.toNat)
    (hb : Sem p.toNat (4 * p.toNat) b g) (a : BigNat) (hab) (i : USize) :
    ∀ (f : Nat → Fin p.toNat), Sem p.toNat (4 * p.toNat) a (fun y => if y < i.toNat then
        f y * g y * rinv p pinv * mv p pinv K.toNat else f y) →
      (∀ y, y < i.toNat → y < a.n → a.digit y < 2 * p.toNat) →
      Sem p.toNat (2 * p.toNat) (pointMul p pinv K a b hab i)
        (fun y => f y * g y * rinv p pinv * mv p pinv K.toNat) := by
  fun_induction pointMul p pinv K a b hab i with
  | case1 a hab i hu h p2 c ih =>
    intro f hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by have := a.n_lt_size'; lia)
    have hm := hP.pmul (a.get i h) (b.get i (by lia)) K (hS.digit_lt _ _) (hb.digit_lt _ _) hK
    rw [hb.fp_get, hS.fp_get] at hm
    simp only [Nat.lt_irrefl, ite_false] at hm
    refine ih f ((hS.set i h _ _ (by have := hm.1; lia) hm.2).congr fun y hy => ?_) (fun y hy hyn => ?_)
    · simp only [upd, hi1]
      by_cases y0 : y = i.toNat
      · subst y0; simp
      · simp only [y0, ite_false]; grind
    · rw [n_set] at hyn
      rw [digit_set]; split
      · exact hm.1
      · exact hB y (by lia) hyn
  | case2 a hab i hu =>
    intro f hS hB
    have hi := not_lt_toNat hu
    rw [usize_toNat] at hi
    intro y hy
    refine ⟨hB y (by lia) hy, ?_⟩
    rw [(hS y hy).2]; simp only [show y < i.toNat by lia, ite_true]

public theorem NttPrime.psqr (u K : UInt64) (hu : u.toNat < 4 * p.toNat) (hK : K.toNat < p.toNat) :
    (mont p pinv (red (p + p) (mont p pinv (red (p + p) u) (red (p + p) u))) K).toNat < 2 * p.toNat ∧
      fp p.toNat (mont p pinv (red (p + p) (mont p pinv (red (p + p) u) (red (p + p) u))) K).toNat =
        fp p.toNat u.toNat * fp p.toNat u.toNat * rinv p pinv * mv p pinv K.toNat :=
  hP.pmul u u K hu hu hK

public theorem pointSqr_sem (K : UInt64) (hK : K.toNat < p.toNat) (a : BigNat) (i : USize) :
    ∀ (f : Nat → Fin p.toNat), Sem p.toNat (4 * p.toNat) a (fun y => if y < i.toNat then
        f y * f y * rinv p pinv * mv p pinv K.toNat else f y) →
      (∀ y, y < i.toNat → y < a.n → a.digit y < 2 * p.toNat) →
      Sem p.toNat (2 * p.toNat) (pointSqr p pinv K a i)
        (fun y => f y * f y * rinv p pinv * mv p pinv K.toNat) := by
  fun_induction pointSqr p pinv K a i with
  | case1 a i hu h p2 x ih =>
    intro f hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by have := a.n_lt_size'; lia)
    have hm := hP.psqr (a.get i h) K (hS.digit_lt _ _) hK
    rw [hS.fp_get] at hm
    simp only [Nat.lt_irrefl, ite_false] at hm
    refine ih f ((hS.set i h _ _ (by have := hm.1; lia) hm.2).congr fun y hy => ?_) (fun y hy hyn => ?_)
    · simp only [upd, hi1]
      by_cases y0 : y = i.toNat
      · subst y0; simp
      · simp only [y0, ite_false]; grind
    · rw [n_set] at hyn
      rw [digit_set]; split
      · exact hm.1
      · exact hB y (by lia) hyn
  | case2 a i hu =>
    intro f hS hB
    have hi := not_lt_toNat hu
    rw [usize_toNat] at hi
    intro y hy
    refine ⟨hB y (by lia) hy, ?_⟩
    rw [(hS y hy).2]; simp only [show y < i.toNat by lia, ite_true]

end

end Lean.Runtime.Big
