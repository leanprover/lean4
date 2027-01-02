module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Mul.Sqr
public import Verif.Init.Data.Nat.Big.Mul.Toom3
public import Verif.Init.Data.Nat.Big.Mul.Toom4Interp
public import Verif.Init.Data.Nat.Big.Mul.Toom4
public import Verif.Init.Data.Nat.Big.Ntt.Mul

/-!
Correctness of Karatsuba, Toom-3, Toom-4, transform and unbalanced multiplication into a window,
and of `mul`.
-/

namespace Lean.Runtime.Big

open BigNat

/-- A multiplication into a window computes the product and leaves the other digits alone. -/
@[expose] public def MulRec.Spec {N : Nat} (rec : MulRec N) : Prop :=
  ∀ x xo nx hx y yo ny hy c co hc hN,
    (rec x xo nx hx y yo ny hy c co hc hN).1.valFrom co.toNat (nx.toNat + ny.toNat) =
        x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat ∧
      Frame c (rec x xo nx hx y yo ny hy c co hc hN).1 co.toNat (nx.toNat + ny.toNat)

public theorem valFrom_mul_lt (x y : BigNat) (xo yo nx ny : Nat) :
    x.valFrom xo nx * y.valFrom yo ny < 2 ^ (64 * (nx + ny)) := by
  have h1 := x.valFrom_lt xo nx
  have h2 := y.valFrom_lt yo ny
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

public theorem lt_of_add_mul_lt {L X Y Z : Nat} (h : L + X * Y < X * Z) : Y < Z :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

public theorem val_normalize_prod (r x y : BigNat) (hn : r.n = x.n + y.n)
    (hs : r.valFrom 0 (x.n + y.n) = x.valFrom 0 x.n * y.valFrom 0 y.n) :
    r.normalize.val = x.val * y.val := by
  rw [val_normalize, BigNat.val_eq_valFrom, hn, hs, ← BigNat.val_eq_valFrom, ← BigNat.val_eq_valFrom]

public theorem MulRec.full_spec {N : Nat} (rec : MulRec N) (hrec : rec.Spec) (x y : BigNat) (h hN) :
    (rec.full x y h hN).val = x.val * y.val ∧ (rec.full x y h hN).IsNorm := by
  simp only [MulRec.full]
  refine ⟨?_, isNorm_normalize _⟩
  have hs := (hrec x 0 x.usize (by simp [usize_toNat]) y 0 y.usize (by simp [usize_toNat])
    (prodBuf x y h) 0 (by simp [usize_toNat]) (by simp [usize_toNat]; lia)).1
  have hn := (rec x 0 x.usize (by simp [usize_toNat]) y 0 y.usize (by simp [usize_toNat])
    (prodBuf x y h) 0 (by simp [usize_toNat]) (by simp [usize_toNat]; lia)).2
  simp only [USize.toNat_zero, usize_toNat] at hs
  exact val_normalize_prod _ x y (by rw [hn, n_prodBuf]) hs

public theorem unbalInto_spec {na nb : USize} (rec : MulRec (na.toNat + nb.toNat))
    (hrec : rec.Spec) (a : BigNat) (ao : USize) (ha) (b : BigNat) (bo : USize) (hb) (c : BigNat)
    (co : USize) (hc hn) :
    (unbalInto rec a ao ha b bo hb c co hc hn).1.valFrom co.toNat (na.toNat + nb.toNat) =
        a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c (unbalInto rec a ao ha b bo hb c co hc hn).1 co.toNat (na.toNat + nb.toNat) := by
  unfold unbalInto
  extract_lets eab ecb eab' c1 s c2
  have h1 : c1.1.valFrom co.toNat (nb.toNat + nb.toNat) =
        a.valFrom ao.toNat nb.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c c1.1 co.toNat (nb.toNat + nb.toNat) := hrec _ _ _ _ _ _ _ _ _ _ _ _
  have hs := (copyWin_spec (zeros nb (by have := b.n_le; lia)) 0 c1.1 (co + nb) nb
    (by rw [c1.2, ecb]; lia) (by simp)).1
  have h2 : c2.1.valFrom (co + nb).toNat ((na - nb).toNat + nb.toNat) =
        a.valFrom (ao + nb).toNat (na - nb).toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c1.1 c2.1 (co + nb).toNat ((na - nb).toNat + nb.toNat) := hrec _ _ _ _ _ _ _ _ _ _ _ _
  have h3 := addWin_spec c2.1 (co + nb) na (by rw [c2.2, c1.2, ecb]; lia) s 0 nb (by simp [s])
    (by lia) 0 (by simp) 0 (by simp)
  simp only [ecb, eab, eab'] at hs h2 h3
  simp only [USize.toNat_zero, UInt64.toNat_zero, Nat.sub_zero, Nat.add_zero,
    Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at hs h3
  dsimp only
  rw [show na.toNat - nb.toNat + nb.toNat = na.toNat by lia] at h2
  obtain ⟨h1, f1⟩ := h1
  obtain ⟨h2, f2⟩ := h2
  obtain ⟨h3, f3⟩ := h3
  generalize addWin c2.val (co + nb) na _ s 0 nb _ _ 0 _ 0 = r at h3 f3 ⊢
  have hA := a.valFrom_add ao.toNat nb.toNat (na.toNat - nb.toNat)
  rw [show nb.toNat + (na.toNat - nb.toNat) = na.toNat by lia] at hA
  have hR := r.valFrom_add co.toNat nb.toNat na.toNat
  have hC1 := c1.1.valFrom_add co.toNat nb.toNat nb.toNat
  have hL : r.valFrom co.toNat nb.toNat = c1.1.valFrom co.toNat nb.toNat := by
    rw [f3.valFrom _ _ (by lia), f2.valFrom _ _ (by lia)]
  have hsv : s.valFrom 0 nb.toNat = c1.1.valFrom (co.toNat + nb.toNat) nb.toNat := hs
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm na.toNat, hR, hL, h3, hsv, hA]
    have hlt := valFrom_mul_lt a b ao.toNat bo.toNat na.toNat nb.toNat
    rw [hA] at hlt
    generalize c1.1.valFrom co.toNat nb.toNat = L at *
    generalize c1.1.valFrom (co.toNat + nb.toNat) nb.toNat = S at *
    generalize a.valFrom ao.toNat nb.toNat = A0 at *
    generalize a.valFrom (ao.toNat + nb.toNat) (na.toNat - nb.toNat) = A1 at *
    generalize b.valFrom bo.toNat nb.toNat = B at *
    rw [h2]
    rw [show (A0 + 2 ^ (64 * nb.toNat) * A1) * B = L + 2 ^ (64 * nb.toNat) * (A1 * B + S) by
      rw [Nat.add_mul, ← h1, hC1]; grind] at hlt ⊢
    rw [Nat.mod_eq_of_lt]
    · rw [show 64 * (na.toNat + nb.toNat) = 64 * nb.toNat + 64 * na.toNat by lia,
        Nat.pow_add] at hlt
      exact lt_of_add_mul_lt hlt
  · exact (f1.mono (o' := co.toNat) (l' := na.toNat + nb.toNat) (by lia)).trans
      (f2.trans f3 (by lia)) (by lia)

public theorem eq_of_add_mod {W D M Q : Nat} (hW : W < Q) (hM : M + D < Q) (h : (W + D) % Q = M + D) :
    W = M := by
  by_cases hq : W + D < Q
  · rw [Nat.mod_eq_of_lt hq] at h; lia
  · rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)] at h; lia

/-- The middle coefficient of subtractive Karatsuba. -/
public theorem kara_mid (A0 A1 B0 B1 : Nat) :
    (decide (A0 < A1) = decide (B0 < B1) →
      A0 * B1 + A1 * B0 + (if A0 < A1 then A1 - A0 else A0 - A1) *
        (if B0 < B1 then B1 - B0 else B0 - B1) = A0 * B0 + A1 * B1) ∧
    (decide (A0 < A1) ≠ decide (B0 < B1) →
      A0 * B1 + A1 * B0 = A0 * B0 + A1 * B1 + (if A0 < A1 then A1 - A0 else A0 - A1) *
        (if B0 < B1 then B1 - B0 else B0 - B1)) := by
  by_cases h1 : A0 < A1 <;> by_cases h2 : B0 < B1 <;> simp only [h1, h2, ite_true, ite_false,
    decide_true, decide_false] <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> (try simp at h)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt h2
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; grind
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h2)
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; grind
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt h2
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; grind
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h2)
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; grind

public theorem kara_key (A0 A1 B0 B1 L H X : Nat) (h : L + X * H = A0 * B0 + X * X * (A1 * B1)) :
    (A0 + X * A1) * (B0 + X * B1) = L + X * (H + (A0 * B1 + A1 * B0)) := by
  grind

public theorem karaCombine_spec (c : BigNat) (co m h n : USize) (t : BigNat) (sa sb : Bool)
    (hmh hh hnm hc ht) (A0 A1 B0 B1 : Nat) (lA0 : A0 < 2 ^ (64 * m.toNat))
    (lA1 : A1 < 2 ^ (64 * h.toNat)) (lB0 : B0 < 2 ^ (64 * m.toNat)) (lB1 : B1 < 2 ^ (64 * h.toNat))
    (h1 : c.valFrom co.toNat (2 * m.toNat) = A0 * B0)
    (h2 : c.valFrom (co.toNat + 2 * m.toNat) (2 * h.toNat) = A1 * B1)
    (hsa : sa = decide (A0 < A1)) (hsb : sb = decide (B0 < B1))
    (h3 : t.valFrom 0 (2 * m.toNat) =
      (if sa then A1 - A0 else A0 - A1) * (if sb then B1 - B0 else B0 - B1))
    (hlt : (A0 + 2 ^ (64 * m.toNat) * A1) * (B0 + 2 ^ (64 * m.toNat) * B1) <
      2 ^ (64 * (n.toNat + n.toNat))) :
    (karaCombine c co m h n t sa sb hmh hh hnm hc ht).1.valFrom co.toNat (2 * n.toNat) =
        (A0 + 2 ^ (64 * m.toNat) * A1) * (B0 + 2 ^ (64 * m.toNat) * B1) ∧
      Frame c (karaCombine c co m h n t sa sb hmh hh hnm hc ht).1 co.toNat (2 * n.toNat) := by
  unfold karaCombine
  extract_lets ecm e2m e2m1 ecmm e2h enh hz1 w0 hw0 w1 hw1 w2 hw2
  dsimp only
  have g0 := copyWin_spec (zeros (m + m + 1) hz1) 0 c co (m + m) (by lia)
    (by rw [n_zeros, e2m1, e2m, USize.toNat_zero]; lia)
  simp only [e2m, USize.toNat_zero] at g0
  have g1 := addWin_spec w0 0 (m + m + 1) (by rw [hw0, e2m1, USize.toNat_zero]; lia) c
    (co + m + m) (h + h) (by rw [ecmm, e2h]; lia) (by rw [e2h, e2m1]; lia) 0 (by simp) 0
    (by simp)
  simp only [e2m1, ecmm, e2h, USize.toNat_zero, UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero,
    Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at g1
  have lA1' : A1 < 2 ^ (64 * m.toNat) :=
    Nat.lt_of_lt_of_le lA1 (Nat.pow_le_pow_right (by lia) (by lia))
  have lB1' : B1 < 2 ^ (64 * m.toNat) :=
    Nat.lt_of_lt_of_le lB1 (Nat.pow_le_pow_right (by lia) (by lia))
  have hQ : 2 ^ (64 * (2 * m.toNat + 1)) = 2 ^ (64 * m.toNat) * 2 ^ (64 * m.toNat) * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  have lP : ∀ x y z w : Nat, x < 2 ^ (64 * m.toNat) → y < 2 ^ (64 * m.toNat) →
      z < 2 ^ (64 * m.toNat) → w < 2 ^ (64 * m.toNat) →
      x * y + z * w < 2 ^ (64 * (2 * m.toNat + 1)) := by
    intro x y z w hx hy hz hw
    rw [hQ]
    have := Nat.mul_lt_mul_of_lt_of_lt hx hy
    have := Nat.mul_lt_mul_of_lt_of_lt hz hw
    have : 2 ^ (64 * m.toNat) * 2 ^ (64 * m.toNat) * 2 ≤ 2 ^ (64 * m.toNat) * 2 ^ (64 * m.toNat) * 2 ^ 64 :=
      Nat.mul_le_mul_left _ (by decide)
    lia
  -- `w0` holds `A0 B0`, `w1` holds `A0 B0 + A1 B1`
  have ew0 : w0.valFrom 0 (2 * m.toNat + 1) = A0 * B0 := by
    rw [BigNat.valFrom, g0.1, h1, g0.2 _ (by lia), BigNat.digit_zeros]
    simp
  rw [ew0, h2, Nat.mod_eq_of_lt (lP _ _ _ _ lA0 lB0 lA1' lB1')] at g1
  obtain ⟨km1, km2⟩ := kara_mid A0 A1 B0 B1
  have ew2 : w2.valFrom 0 (2 * m.toNat + 1) = A0 * B1 + A1 * B0 := by
    simp only [w2]
    split
    · next hs =>
      have g2 := (subWin_spec w1 0 (m + m + 1) (by rw [hw1, e2m1, USize.toNat_zero]; lia) t 0
        (m + m) (by rw [ht, e2m, USize.toNat_zero]; lia) (by rw [e2m, e2m1]; lia) 0
        (by simp) 0 (by simp)).1
      simp only [e2m1, e2m, USize.toNat_zero, UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero,
        Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at g2
      rw [h3, g1.1] at g2
      rw [hsa, hsb] at hs
      have := km1 (by simpa using hs)
      rw [hsa, hsb] at g2
      simp only [decide_eq_true_eq] at g2
      apply eq_of_add_mod (BigNat.valFrom_lt _ _ _) _ (g2.trans this.symm)
      rw [this]; exact lP _ _ _ _ lA0 lB0 lA1' lB1'
    · next hs =>
      have g2 := (addWin_spec w1 0 (m + m + 1) (by rw [hw1, e2m1, USize.toNat_zero]; lia) t 0
        (m + m) (by rw [ht, e2m, USize.toNat_zero]; lia) (by rw [e2m, e2m1]; lia) 0
        (by simp) 0 (by simp)).1
      simp only [e2m1, e2m, USize.toNat_zero, UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero,
        Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at g2
      rw [h3, g1.1] at g2
      rw [hsa, hsb] at hs
      have := km2 (by simpa using hs)
      rw [hsa, hsb] at g2
      simp only [decide_eq_true_eq] at g2
      rw [g2, ← this, Nat.mod_eq_of_lt (lP _ _ _ _ lA0 lB1' lA1' lB0)]
  have g3 := addWin_spec c (co + m) (n + h) (by rw [ecm, enh]; lia) w2 0 (m + m + 1)
    (by rw [hw2, e2m1, USize.toNat_zero]; lia) (by rw [e2m1, enh]; lia) 0 (by simp) 0 (by simp)
  simp only [e2m1, ecm, enh, USize.toNat_zero, UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero,
    Nat.mul_zero, Nat.pow_zero, Nat.one_mul, ew2] at g3
  obtain ⟨g3, f3⟩ := g3
  generalize addWin c (co + m) (n + h) _ w2 0 (m + m + 1) _ _ 0 _ 0 = r at g3 f3 ⊢
  have hR := r.valFrom_add co.toNat m.toNat (n.toNat + h.toNat)
  have hC := c.valFrom_add co.toNat m.toNat (n.toNat + h.toNat)
  have hC' := c.valFrom_add co.toNat (2 * m.toNat) (2 * h.toNat)
  rw [show m.toNat + (n.toNat + h.toNat) = 2 * n.toNat by lia] at hR hC
  rw [show 2 * m.toNat + 2 * h.toNat = 2 * n.toNat by lia, h1, h2] at hC'
  have hL : r.valFrom co.toNat m.toNat = c.valFrom co.toNat m.toNat := f3.valFrom _ _ (by lia)
  refine ⟨?_, f3.mono (by lia)⟩
  rw [hR, hL, g3]
  generalize c.valFrom co.toNat m.toNat = L at *
  generalize c.valFrom (co.toNat + m.toNat) (n.toNat + h.toNat) = H at *
  have hX2 : 2 ^ (64 * (2 * m.toNat)) = 2 ^ (64 * m.toNat) * 2 ^ (64 * m.toNat) := by
    rw [← Nat.pow_add, show 64 * m.toNat + 64 * m.toNat = 64 * (2 * m.toNat) by lia]
  have key : (A0 + 2 ^ (64 * m.toNat) * A1) * (B0 + 2 ^ (64 * m.toNat) * B1) =
      L + 2 ^ (64 * m.toNat) * (H + (A0 * B1 + A1 * B0)) := by
    have : L + 2 ^ (64 * m.toNat) * H = A0 * B0 + 2 ^ (64 * m.toNat) * 2 ^ (64 * m.toNat) * (A1 * B1) := by
      rw [← hC, hC', hX2]
    exact kara_key _ _ _ _ _ _ _ this
  rw [key] at hlt ⊢
  rw [Nat.mod_eq_of_lt]
  rw [show 64 * (n.toNat + n.toNat) = 64 * m.toNat + 64 * (n.toNat + h.toNat) by lia, Nat.pow_add] at hlt
  exact lt_of_add_mul_lt hlt

public theorem karaInto_spec {n : USize} (rec : MulRec (2 * n.toNat)) (hrec : rec.Spec) (a : BigNat)
    (ao : USize) (ha) (b : BigNat) (bo : USize) (hb) (c : BigNat) (co : USize) (hc hn) :
    (karaInto rec a ao ha b bo hb c co hc hn).1.valFrom co.toNat (2 * n.toNat) =
        a.valFrom ao.toNat n.toNat * b.valFrom bo.toNat n.toNat ∧
      Frame c (karaInto rec a ao ha b bo hb c co hc hn).1 co.toNat (2 * n.toNat) := by
  unfold karaInto
  extract_lets hh hm h m eh em ham hbm hmh eam ebm ecm e2m ecmm sa sb da db c1 c2 hz t r
  dsimp only
  -- the values of the halves
  have hsa : sa = decide (a.valFrom ao.toNat m.toNat < a.valFrom (ao.toNat + m.toNat) h.toNat) :=
    ltHalves_spec a ao m h ham hmh
  have hsb : sb = decide (b.valFrom bo.toNat m.toNat < b.valFrom (bo.toNat + m.toNat) h.toNat) :=
    ltHalves_spec b bo m h hbm hmh
  have hda := absDiffHalves_spec a ao m h ham hmh.1 sa hsa
  have hdb := absDiffHalves_spec b bo m h hbm hmh.1 sb hsb
  -- the three products
  have h1 : c1.1.valFrom co.toNat (m.toNat + m.toNat) =
        a.valFrom ao.toNat m.toNat * b.valFrom bo.toNat m.toNat ∧
      Frame c c1.1 co.toNat (m.toNat + m.toNat) := hrec _ _ _ _ _ _ _ _ _ _ _ _
  have h2 : c2.1.valFrom (co + m + m).toNat (h.toNat + h.toNat) =
        a.valFrom (ao + m).toNat h.toNat * b.valFrom (bo + m).toNat h.toNat ∧
      Frame c1.1 c2.1 (co + m + m).toNat (h.toNat + h.toNat) := hrec _ _ _ _ _ _ _ _ _ _ _ _
  have h3 : t.1.valFrom (0 : USize).toNat (m.toNat + m.toNat) =
        da.valFrom (0 : USize).toNat m.toNat * db.valFrom (0 : USize).toNat m.toNat ∧
      Frame (zeros (m + m) hz) t.1 (0 : USize).toNat (m.toNat + m.toNat) := hrec _ _ _ _ _ _ _ _ _ _ _ _
  simp only [ecmm, eam, ebm, USize.toNat_zero, ← Nat.two_mul] at h1 h2 h3
  obtain ⟨h1, f1⟩ := h1
  obtain ⟨h2, f2⟩ := h2
  obtain ⟨h3, -⟩ := h3
  have hA := a.valFrom_add ao.toNat m.toNat h.toNat
  have hB := b.valFrom_add bo.toNat m.toNat h.toNat
  have hnm : n.toNat = m.toNat + h.toNat := by lia
  rw [← hnm] at hA hB
  have hlt := valFrom_mul_lt a b ao.toNat bo.toNat n.toNat n.toNat
  rw [hA, hB] at hlt
  have h1' : c2.1.valFrom co.toNat (2 * m.toNat) =
      a.valFrom ao.toNat m.toNat * b.valFrom bo.toNat m.toNat := by
    rw [f2.valFrom co.toNat (2 * m.toNat) (by lia), h1]
  obtain ⟨v, fr⟩ := karaCombine_spec c2.1 co m h n t.1 sa sb hmh _ _ _ _ _ _ _ _
    (a.valFrom_lt _ _) (a.valFrom_lt _ _) (b.valFrom_lt _ _) (b.valFrom_lt _ _) h1' h2 hsa hsb
    (by rw [h3, hda, hdb]) hlt
  refine ⟨by rw [v, hA, hB], ?_⟩
  exact (f1.mono (o' := co.toNat) (l' := 2 * n.toNat) (by lia)).trans
    ((f2.mono (o' := co.toNat) (l' := 2 * n.toNat) (by lia)).trans fr (by lia)) (by lia)

public theorem slice_val_eq (a : BigNat) (lo hi : USize) {l : Nat} (hl : lo.toNat + l ≤ a.n)
    (hhi : hi.toNat = lo.toNat + l) :
    (slice a lo hi).val = a.valFrom lo.toNat l ∧ (slice a lo hi).IsNorm := by
  have := val_slice a lo hi (by lia)
  rw [show min hi.toNat a.n - lo.toNat = l by lia] at this
  exact this

public theorem toom3_one (A0 A1 A2 B0 B1 B2 : Nat) :
    (A0 + A1 + A2) * (B0 + B1 + B2) = A0 * B0 + (A0 * B1 + A1 * B0) + (A0 * B2 + A1 * B1 + A2 * B0) +
      (A1 * B2 + A2 * B1) + A2 * B2 := by grind

public theorem toom3_two (A0 A1 A2 B0 B1 B2 : Nat) :
    (A0 + 2 * A1 + 4 * A2) * (B0 + 2 * B1 + 4 * B2) = A0 * B0 + 2 * (A0 * B1 + A1 * B0) +
      4 * (A0 * B2 + A1 * B1 + A2 * B0) + 8 * (A1 * B2 + A2 * B1) + 16 * (A2 * B2) := by grind

public theorem toom3_neg (A0 A1 A2 B0 B1 B2 : Nat) (sa sb : Bool) (pa pb : Nat)
    (ha : (if sa then -1 else 1) * (pa : Int) = (A0 : Int) - A1 + A2)
    (hb : (if sb then -1 else 1) * (pb : Int) = (B0 : Int) - B1 + B2) :
    (if (sa != sb) then -1 else 1) * ((pa * pb : Nat) : Int) = ((A0 * B0 : Nat) : Int) -
      ((A0 * B1 + A1 * B0 : Nat) : Int) + ((A0 * B2 + A1 * B1 + A2 * B0 : Nat) : Int) -
      ((A1 * B2 + A2 * B1 : Nat) : Int) + ((A2 * B2 : Nat) : Int) := by
  have : (if (sa != sb) then -1 else 1) * ((pa * pb : Nat) : Int) =
      ((if sa then -1 else 1) * (pa : Int)) * ((if sb then -1 else 1) * (pb : Int)) := by
    cases sa <;> cases sb <;> simp <;> grind
  rw [this, ha, hb]; push_cast; grind

public theorem toom3_X (A0 A1 A2 B0 B1 B2 X : Nat) :
    (A0 + X * (A1 + X * A2)) * (B0 + X * (B1 + X * B2)) = A0 * B0 + (A0 * B1 + A1 * B0) * X +
      (A0 * B2 + A1 * B1 + A2 * B0) * (X * X) + (A1 * B2 + A2 * B1) * (X * X * X) +
      A2 * B2 * (X * X * X * X) := by grind

public theorem toom3Into_spec {n : USize} (rec : MulRec (2 * n.toNat)) (hrec : rec.Spec) (a : BigNat)
    (ao : USize) (ha) (b : BigNat) (bo : USize) (hb) (c : BigNat) (co : USize) (hc hn) :
    (toom3Into rec a ao ha b bo hb c co hc hn).1.valFrom co.toNat (2 * n.toNat) =
        a.valFrom ao.toNat n.toNat * b.valFrom bo.toNat n.toNat ∧
      Frame c (toom3Into rec a ao ha b bo hb c co hc hn).1 co.toNat (2 * n.toNat) := by
  unfold toom3Into
  extract_lets hk k ek e2k eak eak2 ean ebk ebk2 ebn a0 a1 a2 b0 b1 b2 sa0 sa1 sa2 sb0 sb1 sb2 pa pb
    hpa hpb hcn r0 r1 rm r2 ri hr0 hri e
  dsimp only
  -- the pieces
  have va0 := slice_val_eq a ao (ao + k) (l := k.toNat) (by lia) eak
  have va1 := slice_val_eq a (ao + k) (ao + (k + k)) (l := k.toNat) (by lia) (by lia)
  have va2 := slice_val_eq a (ao + (k + k)) (ao + n) (l := n.toNat - 2 * k.toNat) (by lia) (by lia)
  have vb0 := slice_val_eq b bo (bo + k) (l := k.toNat) (by lia) ebk
  have vb1 := slice_val_eq b (bo + k) (bo + (k + k)) (l := k.toNat) (by lia) (by lia)
  have vb2 := slice_val_eq b (bo + (k + k)) (bo + n) (l := n.toNat - 2 * k.toNat) (by lia) (by lia)
  rw [eak] at va1
  rw [eak2] at va2
  rw [ebk] at vb1
  rw [ebk2] at vb2
  have hsz : (k.toNat + 5) * 8 ≤ maxBytes := by lia
  have ea := toom3Eval_spec a0 a1 a2 va1.2 (k := k.toNat) (by lia) (by lia) (by lia) hsz
  have eb := toom3Eval_spec b0 b1 b2 vb1.2 (k := k.toNat) (by lia) (by lia) (by lia) hsz
  -- the five products
  have q0 := MulRec.full_spec rec hrec a0 b0 (by lia) (by lia)
  have q1 := MulRec.full_spec rec hrec pa.v1 pb.v1 (by lia) (by lia)
  have qm := MulRec.full_spec rec hrec pa.vm pb.vm (by lia) (by lia)
  have q2 := MulRec.full_spec rec hrec pa.v2 pb.v2 (by lia) (by lia)
  have qi := MulRec.full_spec rec hrec a2 b2 (by lia) (by lia)
  have l1 : r1.n ≤ pa.v1.n + pb.v1.n := rec.n_full_le pa.v1 pb.v1 (by lia) (by lia)
  have lm : rm.n ≤ pa.vm.n + pb.vm.n := rec.n_full_le pa.vm pb.vm (by lia) (by lia)
  have li : ri.n ≤ a2.n + b2.n := rec.n_full_le a2 b2 (by lia) (by lia)
  generalize a0.val = A0 at *
  generalize a1.val = A1 at *
  generalize a2.val = A2 at *
  generalize b0.val = B0 at *
  generalize b1.val = B1 at *
  generalize b2.val = B2 at *
  obtain ⟨ea1, -, eam, -, ea2, -⟩ := ea
  obtain ⟨eb1, -, ebm, -, eb2, -⟩ := eb
  have hneg := toom3_neg A0 A1 A2 B0 B1 B2 pa.neg pb.neg pa.vm.val pb.vm.val eam ebm
  have he := toom3Interp_spec r0 r1 rm (pa.neg != pb.neg) r2 ri q0.2 q1.2 qm.2 q2.2 qi.2
    (A0 * B0) (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) (A1 * B2 + A2 * B1) (A2 * B2)
    q0.1 (by rw [q1.1, ea1, eb1, toom3_one]) (by rw [qm.1]; exact hneg)
    (by rw [q2.1, ea2, eb2, toom3_two]) qi.1 (L := 2 * n.toNat) (by lia) (by lia) (by lia)
    (by lia)
  have hco := toom3Compose_spec c co n k hc (by lia) r0 e.1 e.2.1 e.2.2 ri hr0 hri
  obtain ⟨hco, fco⟩ := hco
  refine ⟨?_, fco⟩
  rw [hco, he.1, he.2.1, he.2.2, q0.1, qi.1]
  have hA := a.valFrom_add ao.toNat k.toNat (k.toNat + (n.toNat - 2 * k.toNat))
  have hA' := a.valFrom_add (ao.toNat + k.toNat) k.toNat (n.toNat - 2 * k.toNat)
  have hB := b.valFrom_add bo.toNat k.toNat (k.toNat + (n.toNat - 2 * k.toNat))
  have hB' := b.valFrom_add (bo.toNat + k.toNat) k.toNat (n.toNat - 2 * k.toNat)
  rw [show k.toNat + (k.toNat + (n.toNat - 2 * k.toNat)) = n.toNat by lia] at hA hB
  rw [hA', show ao.toNat + k.toNat + k.toNat = ao.toNat + 2 * k.toNat by lia, ← va0.1, ← va1.1,
    ← va2.1] at hA
  rw [hB', show bo.toNat + k.toNat + k.toNat = bo.toNat + 2 * k.toNat by lia, ← vb0.1, ← vb1.1,
    ← vb2.1] at hB
  have hlt := valFrom_mul_lt a b ao.toNat bo.toNat n.toNat n.toNat
  rw [hA, hB, Nat.mod_eq_of_lt]
  · have p2 : 2 ^ (64 * (2 * k.toNat)) = 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
      rw [← Nat.pow_add]; congr 1; lia
    have p3 : 2 ^ (64 * (3 * k.toNat)) = 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
    have p4 : 2 ^ (64 * (4 * k.toNat)) =
        2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
    rw [p2, p3, p4, toom3_X]
  · rw [hA, hB, show n.toNat + n.toNat = 2 * n.toNat by lia] at hlt
    rw [show (A0 * B0 + (A0 * B1 + A1 * B0) * 2 ^ (64 * k.toNat) +
        (A0 * B2 + A1 * B1 + A2 * B0) * 2 ^ (64 * (2 * k.toNat)) +
        (A1 * B2 + A2 * B1) * 2 ^ (64 * (3 * k.toNat)) + A2 * B2 * 2 ^ (64 * (4 * k.toNat))) =
        (A0 + 2 ^ (64 * k.toNat) * (A1 + 2 ^ (64 * k.toNat) * A2)) *
          (B0 + 2 ^ (64 * k.toNat) * (B1 + 2 ^ (64 * k.toNat) * B2)) by
      have p2 : 2 ^ (64 * (2 * k.toNat)) = 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
        rw [← Nat.pow_add]; congr 1; lia
      have p3 : 2 ^ (64 * (3 * k.toNat)) = 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
      have p4 : 2 ^ (64 * (4 * k.toNat)) =
          2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) * 2 ^ (64 * k.toNat) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
      rw [p2, p3, p4, toom3_X]]
    exact hlt

public theorem sign_mul (sa sb : Bool) (pa pb : Nat) :
    (if (sa != sb) then -1 else 1) * ((pa * pb : Nat) : Int) =
      ((if sa then -1 else 1) * (pa : Int)) * ((if sb then -1 else 1) * (pb : Int)) := by
  cases sa <;> cases sb <;> simp <;> grind

public theorem toom4_one (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (A0 + A1 + A2 + A3) * (B0 + B1 + B2 + B3) = A0 * B0 + (A0 * B1 + A1 * B0) +
      (A0 * B2 + A1 * B1 + A2 * B0) + (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) +
      (A1 * B3 + A2 * B2 + A3 * B1) + (A2 * B3 + A3 * B2) + A3 * B3 := by grind

public theorem toom4_two (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (A0 + 2 * A1 + 4 * A2 + 8 * A3) * (B0 + 2 * B1 + 4 * B2 + 8 * B3) = A0 * B0 +
      2 * (A0 * B1 + A1 * B0) + 4 * (A0 * B2 + A1 * B1 + A2 * B0) +
      8 * (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) + 16 * (A1 * B3 + A2 * B2 + A3 * B1) +
      32 * (A2 * B3 + A3 * B2) + 64 * (A3 * B3) := by grind

public theorem toom4_half (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (8 * A0 + 4 * A1 + 2 * A2 + A3) * (8 * B0 + 4 * B1 + 2 * B2 + B3) = 64 * (A0 * B0) +
      32 * (A0 * B1 + A1 * B0) + 16 * (A0 * B2 + A1 * B1 + A2 * B0) +
      8 * (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) + 4 * (A1 * B3 + A2 * B2 + A3 * B1) +
      2 * (A2 * B3 + A3 * B2) + A3 * B3 := by grind

public theorem toom4_m1 (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1 + B2 - B3) = ((A0 * B0 : Nat) : Int) -
      ((A0 * B1 + A1 * B0 : Nat) : Int) + ((A0 * B2 + A1 * B1 + A2 * B0 : Nat) : Int) -
      ((A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0 : Nat) : Int) +
      ((A1 * B3 + A2 * B2 + A3 * B1 : Nat) : Int) - ((A2 * B3 + A3 * B2 : Nat) : Int) +
      ((A3 * B3 : Nat) : Int) := by push_cast; grind

public theorem toom4_m2 (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 : Int) - 2 * A1 + 4 * A2 - 8 * A3) * ((B0 : Int) - 2 * B1 + 4 * B2 - 8 * B3) =
      ((A0 * B0 : Nat) : Int) - 2 * ((A0 * B1 + A1 * B0 : Nat) : Int) +
      4 * ((A0 * B2 + A1 * B1 + A2 * B0 : Nat) : Int) -
      8 * ((A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0 : Nat) : Int) +
      16 * ((A1 * B3 + A2 * B2 + A3 * B1 : Nat) : Int) - 32 * ((A2 * B3 + A3 * B2 : Nat) : Int) +
      64 * ((A3 * B3 : Nat) : Int) := by push_cast; grind

public theorem toom4_X (A0 A1 A2 A3 B0 B1 B2 B3 X : Nat) :
    (A0 + X * (A1 + X * (A2 + X * A3))) * (B0 + X * (B1 + X * (B2 + X * B3))) =
      A0 * B0 + (A0 * B1 + A1 * B0) * X + (A0 * B2 + A1 * B1 + A2 * B0) * (X * X) +
      (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) * (X * X * X) +
      (A1 * B3 + A2 * B2 + A3 * B1) * (X * X * X * X) + (A2 * B3 + A3 * B2) * (X * X * X * X * X) +
      A3 * B3 * (X * X * X * X * X * X) := by grind

public theorem toom4_final (A0 A1 A2 A3 B0 B1 B2 B3 X M : Nat)
    (h : (A0 + X * (A1 + X * (A2 + X * A3))) * (B0 + X * (B1 + X * (B2 + X * B3))) < M) :
    (A0 * B0 + (A0 * B1 + A1 * B0) * X + (A0 * B2 + A1 * B1 + A2 * B0) * X ^ 2 +
      (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) * X ^ 3 + (A1 * B3 + A2 * B2 + A3 * B1) * X ^ 4 +
      (A2 * B3 + A3 * B2) * X ^ 5 + A3 * B3 * X ^ 6) % M =
      (A0 + X * (A1 + X * (A2 + X * A3))) * (B0 + X * (B1 + X * (B2 + X * B3))) := by
  have e : A0 * B0 + (A0 * B1 + A1 * B0) * X + (A0 * B2 + A1 * B1 + A2 * B0) * X ^ 2 +
      (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) * X ^ 3 + (A1 * B3 + A2 * B2 + A3 * B1) * X ^ 4 +
      (A2 * B3 + A3 * B2) * X ^ 5 + A3 * B3 * X ^ 6 =
      (A0 + X * (A1 + X * (A2 + X * A3))) * (B0 + X * (B1 + X * (B2 + X * B3))) := by
    rw [toom4_X]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [e, Nat.mod_eq_of_lt h]

public theorem pow_mul_k (k j : Nat) : 2 ^ (64 * (j * k)) = (2 ^ (64 * k)) ^ j := by
  rw [← Nat.pow_mul]; congr 1; rw [Nat.mul_comm j k, Nat.mul_assoc]

public theorem toom4Into_spec {n : USize} (rec : MulRec (2 * n.toNat)) (hrec : rec.Spec) (a : BigNat)
    (ao : USize) (ha) (b : BigNat) (bo : USize) (hb) (c : BigNat) (co : USize) (hc hn) :
    (toom4Into rec a ao ha b bo hb c co hc hn).1.valFrom co.toNat (2 * n.toNat) =
        a.valFrom ao.toNat n.toNat * b.valFrom bo.toNat n.toNat ∧
      Frame c (toom4Into rec a ao ha b bo hb c co hc hn).1 co.toNat (2 * n.toNat) := by
  unfold toom4Into
  extract_lets hk k ek e2k e3k eak eak2 eak3 ean ebk ebk2 ebk3 ebn a0 a1 a2 a3 b0 b1 b2 b3
    sa0 sa1 sa2 sa3 sb0 sb1 sb2 sb3 pa pb hpa hpb hcn r0 r1 rm1 r2 rm2 rh ri hr0 hri e
  dsimp only
  have va0 := slice_val_eq a ao (ao + k) (l := k.toNat) (by lia) eak
  have va1 := slice_val_eq a (ao + k) (ao + (k + k)) (l := k.toNat) (by lia) (by lia)
  have va2 := slice_val_eq a (ao + (k + k)) (ao + (k + k + k)) (l := k.toNat) (by lia) (by lia)
  have va3 := slice_val_eq a (ao + (k + k + k)) (ao + n) (l := n.toNat - 3 * k.toNat) (by lia)
    (by lia)
  have vb0 := slice_val_eq b bo (bo + k) (l := k.toNat) (by lia) ebk
  have vb1 := slice_val_eq b (bo + k) (bo + (k + k)) (l := k.toNat) (by lia) (by lia)
  have vb2 := slice_val_eq b (bo + (k + k)) (bo + (k + k + k)) (l := k.toNat) (by lia) (by lia)
  have vb3 := slice_val_eq b (bo + (k + k + k)) (bo + n) (l := n.toNat - 3 * k.toNat) (by lia)
    (by lia)
  rw [eak] at va1
  rw [eak2] at va2
  rw [eak3] at va3
  rw [ebk] at vb1
  rw [ebk2] at vb2
  rw [ebk3] at vb3
  have hsz : (k.toNat + 8) * 8 ≤ maxBytes := by lia
  have ea := toom4Eval_spec a0 a1 a2 a3 (k := k.toNat) (by lia) (by lia) (by lia) (by lia) hsz
  have eb := toom4Eval_spec b0 b1 b2 b3 (k := k.toNat) (by lia) (by lia) (by lia) (by lia) hsz
  have q0 := MulRec.full_spec rec hrec a0 b0 (by lia) (by lia)
  have q1 := MulRec.full_spec rec hrec pa.v1 pb.v1 (by lia) (by lia)
  have qm1 := MulRec.full_spec rec hrec pa.vm1.1 pb.vm1.1 (by lia) (by lia)
  have q2 := MulRec.full_spec rec hrec pa.v2 pb.v2 (by lia) (by lia)
  have qm2 := MulRec.full_spec rec hrec pa.vm2.1 pb.vm2.1 (by lia) (by lia)
  have qh := MulRec.full_spec rec hrec pa.vh pb.vh (by lia) (by lia)
  have qi := MulRec.full_spec rec hrec a3 b3 (by lia) (by lia)
  have l0 : r0.n ≤ a0.n + b0.n := rec.n_full_le a0 b0 (by lia) (by lia)
  have l1 : r1.n ≤ pa.v1.n + pb.v1.n := rec.n_full_le pa.v1 pb.v1 (by lia) (by lia)
  have lm1 : rm1.n ≤ pa.vm1.1.n + pb.vm1.1.n := rec.n_full_le _ _ (by lia) (by lia)
  have l2 : r2.n ≤ pa.v2.n + pb.v2.n := rec.n_full_le _ _ (by lia) (by lia)
  have lm2 : rm2.n ≤ pa.vm2.1.n + pb.vm2.1.n := rec.n_full_le _ _ (by lia) (by lia)
  have lh : rh.n ≤ pa.vh.n + pb.vh.n := rec.n_full_le _ _ (by lia) (by lia)
  have li : ri.n ≤ a3.n + b3.n := rec.n_full_le a3 b3 (by lia) (by lia)
  generalize a0.val = A0 at *
  generalize a1.val = A1 at *
  generalize a2.val = A2 at *
  generalize a3.val = A3 at *
  generalize b0.val = B0 at *
  generalize b1.val = B1 at *
  generalize b2.val = B2 at *
  generalize b3.val = B3 at *
  obtain ⟨ea1, -, eam1, -, ea2, -, eam2, -, eah, -⟩ := ea
  obtain ⟨eb1, -, ebm1, -, eb2, -, ebm2, -, ebh, -⟩ := eb
  have he := toom4Interp_spec r0 r1 rm1 (pa.vm1.2 != pb.vm1.2) r2 rm2 (pa.vm2.2 != pb.vm2.2)
    rh ri q0.2 q1.2 qm1.2 q2.2 qm2.2 qh.2 qi.2
    (A0 * B0) (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0)
    (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) (A1 * B3 + A2 * B2 + A3 * B1) (A2 * B3 + A3 * B2)
    (A3 * B3) q0.1 (by rw [q1.1, ea1, eb1, toom4_one])
    (by rw [qm1.1, sign_mul, eam1, ebm1, toom4_m1])
    (by rw [q2.1, ea2, eb2, toom4_two])
    (by rw [qm2.1, sign_mul, eam2, ebm2, toom4_m2])
    (by rw [qh.1, eah, ebh, toom4_half]) qi.1 (L := 2 * n.toNat) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia)
  have hco := toom4Compose_spec c co n k hc (by lia) r0 e.c1 e.c2 e.c3 e.c4 e.c5 ri
    hr0 hri
  obtain ⟨hco, fco⟩ := hco
  refine ⟨?_, fco⟩
  rw [hco, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2, q0.1, qi.1]
  have hA := a.valFrom_add ao.toNat k.toNat (k.toNat + (k.toNat + (n.toNat - 3 * k.toNat)))
  have hA' := a.valFrom_add (ao.toNat + k.toNat) k.toNat (k.toNat + (n.toNat - 3 * k.toNat))
  have hA'' := a.valFrom_add (ao.toNat + k.toNat + k.toNat) k.toNat (n.toNat - 3 * k.toNat)
  have hB := b.valFrom_add bo.toNat k.toNat (k.toNat + (k.toNat + (n.toNat - 3 * k.toNat)))
  have hB' := b.valFrom_add (bo.toNat + k.toNat) k.toNat (k.toNat + (n.toNat - 3 * k.toNat))
  have hB'' := b.valFrom_add (bo.toNat + k.toNat + k.toNat) k.toNat (n.toNat - 3 * k.toNat)
  rw [show k.toNat + (k.toNat + (k.toNat + (n.toNat - 3 * k.toNat))) = n.toNat by lia] at hA hB
  rw [show ao.toNat + k.toNat + k.toNat + k.toNat = ao.toNat + 3 * k.toNat by lia,
    show ao.toNat + k.toNat + k.toNat = ao.toNat + 2 * k.toNat by lia] at hA''
  rw [show ao.toNat + k.toNat + k.toNat = ao.toNat + 2 * k.toNat by lia] at hA'
  rw [show bo.toNat + k.toNat + k.toNat + k.toNat = bo.toNat + 3 * k.toNat by lia,
    show bo.toNat + k.toNat + k.toNat = bo.toNat + 2 * k.toNat by lia] at hB''
  rw [show bo.toNat + k.toNat + k.toNat = bo.toNat + 2 * k.toNat by lia] at hB'
  rw [hA', hA'', ← va0.1, ← va1.1, ← va2.1, ← va3.1] at hA
  rw [hB', hB'', ← vb0.1, ← vb1.1, ← vb2.1, ← vb3.1] at hB
  have hlt := valFrom_mul_lt a b ao.toNat bo.toNat n.toNat n.toNat
  rw [hA, hB, show n.toNat + n.toNat = 2 * n.toNat by lia] at hlt
  rw [hA, hB]
  rw [pow_mul_k k.toNat 2, pow_mul_k k.toNat 3, pow_mul_k k.toNat 4, pow_mul_k k.toNat 5,
    pow_mul_k k.toNat 6]
  exact toom4_final _ _ _ _ _ _ _ _ _ _ hlt

/-- The specification of `mulInto`. -/
@[expose] public def MulIntoSpec (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (c : BigNat) (co : USize)
    (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) : Prop :=
  (mulInto a ao na ha b bo nb hb c co hc).1.valFrom co.toNat (na.toNat + nb.toNat) =
      a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
    Frame c (mulInto a ao na ha b bo nb hb c co hc).1 co.toNat (na.toNat + nb.toNat)

public theorem mulInto_spec_aux (S : Nat) : ∀ (a : BigNat) (ao na : USize)
    (ha : ao.toNat + na.toNat ≤ a.n) (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n)
    (c : BigNat) (co : USize) (hc : co.toNat + na.toNat + nb.toNat ≤ c.n),
    na.toNat + nb.toNat = S → MulIntoSpec a ao na ha b bo nb hb c co hc := by
  induction S using Nat.strongRecOn with
  | _ S ih =>
  have hrec : ∀ N, N ≤ S → MulRec.Spec (N := N)
      (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc) := by
    intro N hN x xo nx hx y yo ny hy c co hc hlt
    exact ih _ (by lia) x xo nx hx y yo ny hy c co hc rfl
  have main : ∀ (a : BigNat) (ao na : USize)
      (ha : ao.toNat + na.toNat ≤ a.n) (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n)
      (c : BigNat) (co : USize) (hc : co.toNat + na.toNat + nb.toNat ≤ c.n), na.toNat + nb.toNat = S → ¬ na < nb →
      MulIntoSpec a ao na ha b bo nb hb c co hc := by
    intro a ao na ha b bo nb hb c co hc hS hab
    unfold MulIntoSpec
    rw [mulInto]
    simp only [hab, dite_false]
    split
    · next h0 =>
      subst h0
      have hz := zeroWin_spec c co na (by lia)
      simp only [USize.toNat_zero, Nat.add_zero, BigNat.valFrom, Nat.mul_zero]
      exact hz
    · next h0 =>
      have h0' : 0 < nb.toNat := by
        have : nb.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by simpa using e))
        lia
      have hab' := not_lt_toNat hab
      split
      · next hn =>
        subst hn
        rw [show na.toNat + na.toNat = 2 * na.toNat by lia]
        split
        · next heq =>
          have hab' := eqWin_spec a ao b bo na ha hb na (Nat.le_refl _) heq
          split
          · rw [← hab']; exact sqrBaseInto_spec _ _ _ _ (by lia) _ _ (by lia)
          · next hs =>
            have := Nat.le_trans sqrKaratsubaThreshold_le (not_lt_toNat hs)
            rw [← hab']
            split
            · exact karaInto_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia) (by lia)
            · split
              · exact toom3Into_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia)
                  (Nat.le_trans sqrToom3Threshold_le (not_lt_toNat ‹¬na < sqrToom3Threshold›))
              · split
                · next r hr =>
                  split at hr
                  · contradiction
                  · rw [← show na.toNat + na.toNat = 2 * na.toNat by lia]
                    exact nttInto_spec _ _ _ _ _ _ _ _ _ _ _ _ r hr h0' h0' (fun _ => ⟨rfl, rfl⟩)
                · exact toom4Into_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia) _
        · split
          · rw [← show na.toNat + na.toNat = 2 * na.toNat by lia]
            exact mulBaseInto_spec _ _ _ _ _ _ _ _ (by lia) _ _ (by lia)
          · next hs =>
            have := Nat.le_trans karatsubaThreshold_le (not_lt_toNat hs)
            split
            · exact karaInto_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia) (by lia)
            · split
              · exact toom3Into_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia)
                  (Nat.le_trans toom3Threshold_le (not_lt_toNat ‹¬na < toom3Threshold›))
              · split
                · next r hr =>
                  split at hr
                  · contradiction
                  · rw [← show na.toNat + na.toNat = 2 * na.toNat by lia]
                    exact nttInto_spec _ _ _ _ _ _ _ _ _ _ _ _ r hr h0' h0' (fun h => by simp at h)
                · exact toom4Into_spec _ (hrec _ (by lia)) _ _ _ _ _ (by lia) _ _ (by lia) _
      · next hn =>
        have hn' : nb.toNat < na.toNat := by
          have : na.toNat ≠ nb.toNat := fun e => hn (USize.toNat_inj.mp e)
          lia
        split
        · exact mulBaseInto_spec _ _ _ _ _ _ _ _ (by lia) _ _ (by lia)
        · split
          · next r hr =>
            split at hr
            · contradiction
            · exact nttInto_spec _ _ _ _ _ _ _ _ _ _ _ _ r hr (by lia) h0' (fun h => by simp at h)
          · exact unbalInto_spec _ (hrec _ (by lia)) _ _ _ _ _ _ _ _ _ ⟨h0', hn'⟩
  intro a ao na ha b bo nb hb c co hc hS
  by_cases hab : na < nb
  · unfold MulIntoSpec
    rw [mulInto]
    simp only [hab, dite_true]
    have := main b bo nb hb a ao na ha c co (by lia) (by lia)
      (fun h => absurd (USize.lt_iff_toNat_lt.mp h) (by have := USize.lt_iff_toNat_lt.mp hab; lia))
    unfold MulIntoSpec at this
    rw [Nat.add_comm na.toNat, Nat.mul_comm (a.valFrom _ _)]
    exact this
  · exact main a ao na ha b bo nb hb c co hc hS hab

public theorem mulInto_spec (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (c : BigNat) (co : USize)
    (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) :
    (mulInto a ao na ha b bo nb hb c co hc).1.valFrom co.toNat (na.toNat + nb.toNat) =
        a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c (mulInto a ao na ha b bo nb hb c co hc).1 co.toNat (na.toNat + nb.toNat) :=
  mulInto_spec_aux _ a ao na ha b bo nb hb c co hc rfl

public theorem mulSmallBase_spec (a b : BigNat) (hb h) :
    (mulSmallBase a b hb h).val = a.val * b.val ∧ (mulSmallBase a b hb h).IsNorm := by
  unfold mulSmallBase
  split
  · refine ⟨?_, isNorm_normalize _⟩
    have hs := (mulRows_spec a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
      (prodBuf a b h) 0 (by simp [usize_toNat]) 0 (by simp) (by
        simp only [prodBuf, BigNat.valFrom_zeros, USize.toNat_zero, BigNat.valFrom, Nat.mul_zero])).1
    simp only [USize.toNat_zero, usize_toNat] at hs
    exact val_normalize_prod _ a b (by rw [n_mulRows, n_prodBuf]) hs
  · refine ⟨?_, isNorm_normalize _⟩
    have hs := (mulBaseInto_spec a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
      (by rw [usize_toNat]; exact hb) (prodBuf a b h) 0 (by simp [usize_toNat])).1
    simp only [USize.toNat_zero, usize_toNat] at hs
    exact val_normalize_prod _ a b (by rw [n_mulBaseInto, n_prodBuf]) hs

public theorem mulSmall_spec (a b : BigNat) (hab h) :
    (mulSmall a b hab h).val = a.val * b.val ∧ (mulSmall a b hab h).IsNorm := by
  unfold mulSmall
  split
  · next hb0 =>
    have : b.n = 0 := by rw [← usize_toNat, hb0]; simp
    rw [BigNat.val_eq_zero_of_n b this, Nat.mul_zero]
    exact ⟨BigNat.val_empty, BigNat.isNorm_empty⟩
  · next hb0 =>
    have hb : 0 < b.n := by
      have : b.usize.toNat ≠ 0 := fun e => hb0 (USize.toNat_inj.mp (by simpa using e))
      rw [usize_toNat] at this; lia
    split
    · next ha1 =>
      have ha : a.n = 1 := by rw [← usize_toNat, ha1]; simp
      have hb1 : b.n = 1 := by lia
      obtain ⟨v, nm⟩ := val_ofWords2 (a.get 0 (by simp; lia) * b.get 0 (by simp; lia))
        ((a.get 0 (by simp; lia)).mulHi (b.get 0 (by simp; lia)))
      refine ⟨?_, nm⟩
      rw [v, Nat.add_comm, UInt64.toNat_mulHi_mul_add, BigNat.get_toNat, BigNat.get_toNat,
        BigNat.val_eq_valFrom a, BigNat.val_eq_valFrom b, ha, hb1]
      simp [BigNat.valFrom]
    · split
      · next hn =>
        have hn' : a.n = b.n := by rw [← usize_toNat, ← usize_toNat, hn]
        split
        · next hq =>
          simp only [Bool.and_eq_true] at hq
          have he := eqWin_spec a 0 b 0 a.usize _ _ a.usize _ hq.2
          refine ⟨?_, isNorm_normalize _⟩
          have hs := (sqrBaseInto_spec a 0 a.usize (by simp [usize_toNat]) (by rw [usize_toNat]; lia)
            (prodBuf a b h) 0 (by simp only [n_prodBuf, usize_toNat, USize.toNat_zero]; lia)).1
          simp only [USize.toNat_zero, usize_toNat] at hs he
          refine val_normalize_prod _ a b (by rw [n_sqrBaseInto, n_prodBuf]) ?_
          rw [← hn', ← he, show a.n + a.n = 2 * a.n by lia]
          exact hs
        · exact mulSmallBase_spec a b hb h
      · exact mulSmallBase_spec a b hb h

/-- Multiplication computes the product unless it runs out of memory. -/
public theorem mul_spec (a b : BigNat) (_ha : a.IsNorm) (_hb : b.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.val = a.val * b.val ∧ (mul a b).get.IsNorm := by
  unfold mul at hok ⊢
  split
  · next h =>
    have h' := (usize_add_le_maxDigits a b).mp h
    dsimp only
    split
    · split
      · next hab =>
        have := USize.le_iff_toNat_le.mp hab
        simp only [usize_toNat] at this
        exact mulSmall_spec a b this h'
      · next hab =>
        have := not_le_toNat hab
        simp only [usize_toNat] at this
        obtain ⟨v, n⟩ := mulSmall_spec b a (by lia) (by lia)
        exact ⟨v.trans (Nat.mul_comm _ _), n⟩
    · refine ⟨?_, isNorm_normalize _⟩
      have hs := (mulInto_spec a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
        (prodBuf a b h') 0 (by simp [usize_toNat])).1
      have hn := (mulInto a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
        (prodBuf a b h') 0 (by simp [usize_toNat])).2
      simp only [USize.toNat_zero, usize_toNat] at hs
      exact val_normalize_prod _ a b (by rw [hn, n_prodBuf]) hs
  · next h => simp only [h, dite_false] at hok; exact hok.elim

/-- Multiplication does not run out of memory if the product fits into `maxBytes`. -/
public theorem mul_ok (a b : BigNat) (_ha : a.IsNorm) (_hb : b.IsNorm)
    (h : (a.n + b.n + 1) * 8 ≤ maxBytes) : (mul a b).ok := by
  unfold mul
  rw [dite_eq_left ((usize_add_le_maxDigits a b).mpr (by lia))]
  split <;> (try split) <;> trivial

end Lean.Runtime.Big
