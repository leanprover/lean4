module

public import Verif.Init.Data.Nat.Big.Ntt.Fwd

/-! The inverse transform loops compute the levels `ilvlF`. -/

namespace Lean.Runtime.Big

open BigNat

/-- Two inverse levels on the quarter `x, x + h, x + 2h, x + 3h`: entry `s`. -/
@[expose] public def invQ {q : Nat} (z z0 z1 : Fin q) (g : Nat → Fin q) (h x s : Nat) : Fin q :=
  let b0 := g x + g (x + h)
  let b1 := (g x - g (x + h)) * z0
  let b2 := g (x + 2 * h) + g (x + 3 * h)
  let b3 := (g (x + 2 * h) - g (x + 3 * h)) * z1
  if s = 0 then b0 + b2 else if s = 1 then b1 + b3 else if s = 2 then (b0 - b2) * z
  else (b1 - b3) * z

/-- `g` with the quarter at `x` replaced by the two inverse levels. -/
@[expose] public def iquadF {q : Nat} (z z0 z1 : Fin q) (g : Nat → Fin q) (h x y : Nat) : Fin q :=
  if y = x then invQ z z0 z1 g h x 0 else if y = x + h then invQ z z0 z1 g h x 1
  else if y = x + 2 * h then invQ z z0 z1 g h x 2 else if y = x + 3 * h then invQ z z0 z1 g h x 3
  else g y

public theorem invQ_congr {q : Nat} (z z0 z1 : Fin q) (f g : Nat → Fin q) (h x s : Nat)
    (e0 : f x = g x) (e1 : f (x + h) = g (x + h)) (e2 : f (x + 2 * h) = g (x + 2 * h))
    (e3 : f (x + 3 * h) = g (x + 3 * h)) : invQ z z0 z1 f h x s = invQ z z0 z1 g h x s := by
  simp only [invQ, e0, e1, e2, e3]

public theorem ilvlF_lo {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) ≤ y) (h2 : y < j * (2 * m) + m) :
    ilvlF z (2 * m) f y = f y + f (y + m) := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y h1 (by lia)
  simp only [ilvlF, d2, show 2 * m / 2 = m by lia, show y - j * (2 * m) < m by lia, ite_true]

public theorem ilvlF_hi {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) + m ≤ y) (h2 : y < j * (2 * m) + 2 * m) :
    ilvlF z (2 * m) f y = (f (y - m) - f y) * z j := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y (by lia) (by lia)
  simp only [ilvlF, d1, d2, show 2 * m / 2 = m by lia, show ¬ y - j * (2 * m) < m by lia, ite_false]

/-- Two inverse levels on a quarter of the block `j` of length `4h`. -/
public theorem inv2_quarter {q : Nat} (z : Nat → Fin q) (f : Nat → Fin q) (h j x : Nat) (_hh : 0 < h)
    (h1 : j * (4 * h) ≤ x) (h2 : x < j * (4 * h) + h) (s : Nat) (hs : s < 4) :
    ilvlF z (2 * (2 * h)) (ilvlF z (2 * h) f) (x + s * h) = invQ (z j) (z (2 * j)) (z (2 * j + 1)) f h x s := by
  have e4 : j * (2 * (2 * h)) = j * (4 * h) := by rw [show 2 * (2 * h) = 4 * h by lia]
  have e2 : 2 * j * (2 * h) = j * (4 * h) := by grind
  have e2' : (2 * j + 1) * (2 * h) = j * (4 * h) + 2 * h := by rw [Nat.add_mul, e2, Nat.one_mul]
  generalize j * (4 * h) = base at e4 e2 e2' h1 h2
  simp only [invQ]
  rcases (by lia : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.zero_mul, Nat.add_zero, ilvlF_lo z (2 * h) j _ x (by lia) (by lia),
      ilvlF_lo z h (2 * j) f x (by lia) (by lia),
      ilvlF_lo z h (2 * j + 1) f (x + 2 * h) (by lia) (by lia)]
    simp only [ite_true]
    rw [show x + 2 * h + h = x + 3 * h by lia]
  · rw [Nat.one_mul, ilvlF_lo z (2 * h) j _ (x + h) (by lia) (by lia),
      ilvlF_hi z h (2 * j) f (x + h) (by lia) (by lia),
      ilvlF_hi z h (2 * j + 1) f (x + h + 2 * h) (by lia) (by lia)]
    simp only [show ¬ (1 = 0) by lia, ite_true, ite_false]
    rw [Nat.add_sub_cancel, show x + h + 2 * h - h = x + 2 * h by lia,
      show x + h + 2 * h = x + 3 * h by lia]
  · rw [ilvlF_hi z (2 * h) j _ (x + 2 * h) (by lia) (by lia), Nat.add_sub_cancel,
      ilvlF_lo z h (2 * j) f x (by lia) (by lia),
      ilvlF_lo z h (2 * j + 1) f (x + 2 * h) (by lia) (by lia)]
    simp only [show ¬ (2 = 0) by lia, show ¬ (2 = 1) by lia, ite_true, ite_false]
    rw [show x + 2 * h + h = x + 3 * h by lia]
  · rw [ilvlF_hi z (2 * h) j _ (x + 3 * h) (by lia) (by lia),
      show x + 3 * h - 2 * h = x + h by lia,
      ilvlF_hi z h (2 * j) f (x + h) (by lia) (by lia),
      ilvlF_hi z h (2 * j + 1) f (x + 3 * h) (by lia) (by lia)]
    simp only [show ¬ (3 = 0) by lia, show ¬ (3 = 1) by lia, show ¬ (3 = 2) by lia, ite_false]
    rw [Nat.add_sub_cancel, show x + 3 * h - h = x + 2 * h by lia]

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem invInner_sem (z : UInt64) (hz : z.toNat < p.toNat) (a : BigNat) (m hi : USize) (hm)
    (t : USize) : ∀ (f : Nat → Fin p.toNat) (_hS : Sem p.toNat (2 * p.toNat) a f)
    (_ht : t.toNat ≤ hi.toNat) (_hd : hi.toNat ≤ t.toNat + m.toNat),
    Sem p.toNat (2 * p.toNat) (invInner p pinv z a m hi hm t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then f y + f (y + m.toNat)
      else if t.toNat + m.toNat ≤ y ∧ y < hi.toNat + m.toNat then
        (f (y - m.toNat) - f y) * mv p pinv z.toNat
      else f y) := by
  fun_induction invInner p pinv z a m hi hm t with
  | case1 a hm t h ht' e p2 u v ih =>
    intro f hS ht hd
    have hsucc := toNat_succ_of_lt h
    have b1 := hP.ibLo (a.get t (by lia)) (a.get (t + m) (by lia)) (hS.digit_lt _ _) (hS.digit_lt _ _)
    have b2 := hP.ibHi (a.get t (by lia)) (a.get (t + m) (by lia)) z (hS.digit_lt _ _)
      (hS.digit_lt _ _) hz
    rw [hS.fp_get, hS.fp_get] at b1 b2
    have ef : f (t + m).toNat = f (t.toNat + m.toNat) := by rw [e]
    rw [ef] at b1 b2
    have hS2 := (hS.set t (by lia) _ _ b1.1 b1.2).set (t + m) (by simp only [n_set]; lia) _ _ b2.1 b2.2
    refine (ih _ hS2 (by lia) (by lia)).congr fun y hy => ?_
    simp only [upd, e, hsucc]
    by_cases h1 : y = t.toNat
    · subst h1; grind
    by_cases h2 : y = t.toNat + m.toNat
    · subst h2; grind
    grind
  | case2 a hm t h =>
    intro f hS ht hd
    have := not_lt_toNat h
    exact hS.congr fun y _ => by grind

public theorem invBlocks_sem (a tw : BigNat) (m : USize) (hm hmn) (base j : USize) (hb hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % (2 * m.toNat) = 0) (hn : a.n / (2 * m.toNat) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), base.toNat = j.toNat * (2 * m.toNat) →
    Sem p.toNat (2 * p.toNat) a (fun y => if y < base.toNat then ilvlF (zf) (2 * m.toNat) f y else f y) →
    Sem p.toNat (2 * p.toNat) (invBlocks p pinv a tw m hm hmn base j hb hj) (ilvlF (zf) (2 * m.toNat) f) := by
  fun_induction invBlocks p pinv a tw m hm hmn base j hb hj with
  | case1 a hmn base j hb hj h e e2 h1 h2 ih =>
    intro f hbase hS
    have hdiv' : (invInner p pinv (tw.get j h2) a m (base + m) (by lia) base).n % (2 * m.toNat) = 0 := by
      simp only [n_invInner]; exact hdiv
    have hn' : (invInner p pinv (tw.get j h2) a m (base + m) (by lia) base).n / (2 * m.toNat) ≤ tw.n := by
      simp only [n_invInner]; exact hn
    have hI := invInner_sem hP (tw.get j h2) (htw.get_lt _ _) a m (base + m) (by lia) base _ hS
      (by lia) (by lia)
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia)
    refine ih hdiv' hn' f (by rw [e2, hj1, hbase, Nat.add_mul]; lia) (hI.congr fun y hy => ?_)
    rw [e] at *
    have hz : mv p pinv (tw.get j h2).toNat = zf j.toNat := by rw [get_toNat]; exact hzt _ h2
    rw [hz]
    simp only [ilvlF, show 2 * m.toNat / 2 = m.toNat by lia]
    by_cases hy1 : y < base.toNat
    · simp only [hy1, ite_true]; grind
    by_cases hy2 : y < base.toNat + m.toNat + m.toNat
    · obtain ⟨d1, d2⟩ := blk_divmod j.toNat (2 * m.toNat) y (by lia) (by lia)
      simp only [d1, d2]
      grind
    · grind
  | case2 a hmn base j hb hj h =>
    intro f hbase hS
    have hbn : base.toNat = a.n := by
      refine Nat.le_antisymm hb (Nat.not_lt.mp fun hlt => h ?_)
      have hm2 : 0 < 2 * m.toNat := by lia
      obtain ⟨N, hN⟩ : ∃ N, a.n = N * (2 * m.toNat) := ⟨a.n / (2 * m.toNat), by
        have := Nat.div_add_mod a.n (2 * m.toNat); rw [hdiv] at this; lia⟩
      have hjN : j.toNat < N := by
        rw [hbase, hN] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
      have hNd : a.n / (2 * m.toNat) = N := by rw [hN, Nat.mul_div_cancel _ hm2]
      have hle : (j.toNat + 1) * (2 * m.toNat) ≤ N * (2 * m.toNat) := Nat.mul_le_mul_right _ hjN
      rw [Nat.add_mul] at hle
      have e : (base + m).toNat = base.toNat + m.toNat := a.toNat_add_le (by lia)
      have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
        rw [a.toNat_add_le (by rw [e]; lia), e]
      refine ⟨USize.le_iff_toNat_le.mpr (by rw [e2, usize_toNat]; lia),
        USize.lt_iff_toNat_lt.mpr (by rw [usize_toNat]; lia)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]

/-- One step of two inverse levels on four entries. -/
public theorem invQuad_sem (z z0 z1 : UInt64) (hz : z.toNat < p.toNat) (hz0 : z0.toNat < p.toNat)
    (hz1 : z1.toNat < p.toNat) (a : BigNat) (f : Nat → Fin p.toNat) (hS : Sem p.toNat (2 * p.toNat) a f)
    (i0 i1 i2 i3 : USize) (x h : Nat) (e0 : i0.toNat = x) (e1 : i1.toNat = x + h) (e2 : i2.toNat = x + 2 * h)
    (e3 : i3.toNat = x + 3 * h) (hh : 0 < h) (hn : x + 3 * h < a.n) :
    Sem p.toNat (2 * p.toNat)
      ((((a.set i0 (by lia) (red (p + p) (red (p + p) (a.get i0 (by lia) + a.get i1 (by lia)) +
          red (p + p) (a.get i2 (by lia) + a.get i3 (by lia))))).set i1 (by simp only [n_set]; lia)
        (red (p + p) (mont p pinv (a.get i0 (by lia) - a.get i1 (by lia) + (p + p)) z0 +
          mont p pinv (a.get i2 (by lia) - a.get i3 (by lia) + (p + p)) z1))).set i2 (by simp only [n_set]; lia)
        (mont p pinv (red (p + p) (a.get i0 (by lia) + a.get i1 (by lia)) -
          red (p + p) (a.get i2 (by lia) + a.get i3 (by lia)) + (p + p)) z)).set i3 (by simp only [n_set]; lia)
        (mont p pinv (mont p pinv (a.get i0 (by lia) - a.get i1 (by lia) + (p + p)) z0 -
          mont p pinv (a.get i2 (by lia) - a.get i3 (by lia) + (p + p)) z1 + (p + p)) z))
      (iquadF (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h x) := by
  have g0 := hS.digit_lt i0 (by lia); have g1 := hS.digit_lt i1 (by lia)
  have g2 := hS.digit_lt i2 (by lia); have g3 := hS.digit_lt i3 (by lia)
  have f0 := hS.fp_get' i0 (by lia) _ e0; have f1 := hS.fp_get' i1 (by lia) _ e1
  have f2 := hS.fp_get' i2 (by lia) _ e2; have f3 := hS.fp_get' i3 (by lia) _ e3
  have b0 := hP.ibLo _ _ g0 g1
  have b1 := hP.ibHi _ _ z0 g0 g1 hz0
  have b2 := hP.ibLo _ _ g2 g3
  have b3 := hP.ibHi _ _ z1 g2 g3 hz1
  have c0 := hP.ibLo _ _ b0.1 b2.1
  have c1 := hP.ibLo _ _ b1.1 b3.1
  have c2 := hP.ibHi _ _ z b0.1 b2.1 hz
  have c3 := hP.ibHi _ _ z b1.1 b3.1 hz
  have hS2 := (((hS.set i0 (by lia) _ _ c0.1 c0.2).set i1 (by simp only [n_set]; lia) _ _ c1.1 c1.2).set
    i2 (by simp only [n_set]; lia) _ _ c2.1 c2.2).set i3 (by simp only [n_set]; lia) _ _ c3.1 c3.2
  refine hS2.congr fun y _ => ?_
  simp only [upd, iquadF, invQ, e0, e1, e2, e3]
  rw [b0.2, b1.2, b2.2, b3.2, f0, f1, f2, f3]
  by_cases y0 : y = x
  · subst y0; grind
  by_cases y1 : y = x + h
  · subst y1; grind
  by_cases y2 : y = x + 2 * h
  · subst y2; grind
  by_cases y3 : y = x + 3 * h
  · subst y3; grind
  grind

public theorem inv4Inner_sem (z z0 z1 : UInt64) (hz : z.toNat < p.toNat) (hz0 : z0.toNat < p.toNat)
    (hz1 : z1.toNat < p.toNat) (a : BigNat) (h hi : USize) (hh) (t : USize) :
    ∀ (f : Nat → Fin p.toNat), Sem p.toNat (2 * p.toNat) a f → t.toNat ≤ hi.toNat →
    hi.toNat ≤ t.toNat + h.toNat →
    Sem p.toNat (2 * p.toNat) (inv4Inner p pinv z z0 z1 a h hi hh t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat y 0
      else if t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat then
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - h.toNat) 1
      else if t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat then
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - 2 * h.toNat) 2
      else if t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat then
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - 3 * h.toNat) 3
      else f y) := by
  fun_induction inv4Inner p pinv z z0 z1 a h hi hh t with
  | case1 a hh t ht ht' e1 e2 e3 p2 c0 c1 c2 c3 b0 b1 b2 b3 ih =>
    intro f hS hti hd
    have hsucc := toNat_succ_of_lt ht
    have hQ := invQuad_sem hP z z0 z1 hz hz0 hz1 a f hS t (t + h) (t + h + h) (t + h + h + h) t.toNat h.toNat
      rfl e1 (by rw [e2]; lia) (by rw [e3]; lia) (by lia) (by lia)
    refine (ih _ hQ (by lia) (by lia)).congr fun y hy => ?_
    have hQc : ∀ x' s, t.toNat + 1 ≤ x' → x' < hi.toNat →
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat)
          (iquadF (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat t.toNat) h.toNat x' s =
        invQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat x' s := by
      intro x' s h1 h2
      apply invQ_congr <;> simp only [iquadF] <;> grind
    rw [hsucc]
    by_cases r0 : t.toNat ≤ y ∧ y < hi.toNat
    · by_cases y0 : y = t.toNat
      · subst y0; simp only [iquadF]; grind
      · grind
    by_cases r1 : t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat
    · by_cases y0 : y = t.toNat + h.toNat
      · subst y0; simp only [iquadF]; grind
      · have := hQc (y - h.toNat) 1 (by lia) (by lia); grind
    by_cases r2 : t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat
    · by_cases y0 : y = t.toNat + 2 * h.toNat
      · subst y0; simp only [iquadF]; grind
      · have := hQc (y - 2 * h.toNat) 2 (by lia) (by lia); grind
    by_cases r3 : t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat
    · by_cases y0 : y = t.toNat + 3 * h.toNat
      · subst y0; simp only [iquadF]; grind
      · have := hQc (y - 3 * h.toNat) 3 (by lia) (by lia); grind
    simp only [iquadF]; grind
  | case2 a hh t ht =>
    intro f hS hti hd
    have := not_lt_toNat ht
    exact hS.congr fun y _ => by grind

public theorem inv4Blocks_sem (a tw : BigNat) (h : USize) (hh hhn) (base j : USize) (hb hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % (4 * h.toNat) = 0) (hn : 2 * (a.n / (4 * h.toNat)) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), base.toNat = j.toNat * (4 * h.toNat) →
    Sem p.toNat (2 * p.toNat) a (fun y => if y < base.toNat then
      ilvlF (zf) (2 * (2 * h.toNat)) (ilvlF (zf) (2 * h.toNat) f) y else f y) →
    Sem p.toNat (2 * p.toNat) (inv4Blocks p pinv a tw h hh hhn base j hb hj)
      (ilvlF (zf) (2 * (2 * h.toNat)) (ilvlF (zf) (2 * h.toNat) f)) := by
  fun_induction inv4Blocks p pinv a tw h hh hhn base j hb hj with
  | case1 a hhn base j hb hj hc e e2 e3 e4 h1 ej ej1 h2 ih =>
    intro f hbase hS
    have hdiv' : (inv4Inner p pinv (tw.get j (by lia)) (tw.get (j + j) (by lia))
        (tw.get (j + j + 1) (by lia)) a h (base + h) (by lia) base).n % (4 * h.toNat) = 0 := by
      simp only [n_inv4Inner]; exact hdiv
    have hn' : 2 * ((inv4Inner p pinv (tw.get j (by lia)) (tw.get (j + j) (by lia))
        (tw.get (j + j + 1) (by lia)) a h (base + h) (by lia) base).n / (4 * h.toNat)) ≤ tw.n := by
      simp only [n_inv4Inner]; exact hn
    have hI := inv4Inner_sem hP (tw.get j (by lia)) (tw.get (j + j) (by lia))
      (tw.get (j + j + 1) (by lia)) (htw.get_lt _ _) (htw.get_lt _ _) (htw.get_lt _ _) a h (base + h)
      (by lia) base _ hS (by lia) (by lia)
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia)
    refine ih hdiv' hn' f (by rw [e4, hj1, hbase, Nat.add_mul]; lia) (hI.congr fun y hy => ?_)
    rw [e] at *
    have hz : mv p pinv (tw.get j (by lia)).toNat = zf j.toNat := by rw [get_toNat]; exact hzt _ (by lia)
    have hz0 : mv p pinv (tw.get (j + j) (by lia)).toNat = zf (2 * j.toNat) := by
      rw [get_toNat, ej, show j.toNat + j.toNat = 2 * j.toNat by lia]; exact hzt _ (by lia)
    have hz1 : mv p pinv (tw.get (j + j + 1) (by lia)).toNat = zf (2 * j.toNat + 1) := by
      rw [get_toNat, ej1, show j.toNat + j.toNat = 2 * j.toNat by lia]; exact hzt _ (by lia)
    rw [hz, hz0, hz1]
    have hq : ∀ x s, base.toNat ≤ x → x < base.toNat + h.toNat → s < 4 →
        invQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < base.toNat then
            ilvlF (zf) (2 * (2 * h.toNat)) (ilvlF (zf) (2 * h.toNat) f) y else f y)
          h.toNat x s =
        ilvlF (zf) (2 * (2 * h.toNat)) (ilvlF (zf) (2 * h.toNat) f) (x + s * h.toNat) := by
      intro x s hx1 hx2 hs
      rw [inv2_quarter _ f h.toNat j.toNat x hh (by lia) (by lia) s hs]
      apply invQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> lia
    by_cases r0 : base.toNat ≤ y ∧ y < base.toNat + h.toNat
    · have := hq y 0 r0.1 r0.2 (by lia); simp only [Nat.zero_mul, Nat.add_zero] at this; grind
    by_cases r1 : base.toNat + h.toNat ≤ y ∧ y < base.toNat + h.toNat + h.toNat
    · have := hq (y - h.toNat) 1 (by lia) (by lia) (by lia)
      rw [show y - h.toNat + 1 * h.toNat = y by lia] at this; grind
    by_cases r2 : base.toNat + 2 * h.toNat ≤ y ∧ y < base.toNat + h.toNat + 2 * h.toNat
    · have := hq (y - 2 * h.toNat) 2 (by lia) (by lia) (by lia)
      rw [show y - 2 * h.toNat + 2 * h.toNat = y by lia] at this; grind
    by_cases r3 : base.toNat + 3 * h.toNat ≤ y ∧ y < base.toNat + h.toNat + 3 * h.toNat
    · have := hq (y - 3 * h.toNat) 3 (by lia) (by lia) (by lia)
      rw [show y - 3 * h.toNat + 3 * h.toNat = y by lia] at this; grind
    grind
  | case2 a hhn base j hb hj hc =>
    intro f hbase hS
    have hbn : base.toNat = a.n := by
      refine Nat.le_antisymm hb (Nat.not_lt.mp fun hlt => hc ?_)
      have hm2 : 0 < 4 * h.toNat := by lia
      obtain ⟨N, hN⟩ : ∃ N, a.n = N * (4 * h.toNat) := ⟨a.n / (4 * h.toNat), by
        have := Nat.div_add_mod a.n (4 * h.toNat); rw [hdiv] at this; lia⟩
      have hjN : j.toNat < N := by
        rw [hbase, hN] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
      have hNd : a.n / (4 * h.toNat) = N := by rw [hN, Nat.mul_div_cancel _ hm2]
      have hle : (j.toNat + 1) * (4 * h.toNat) ≤ N * (4 * h.toNat) := Nat.mul_le_mul_right _ hjN
      rw [Nat.add_mul] at hle
      have e : (base + h).toNat = base.toNat + h.toNat := a.toNat_add_le (by lia)
      have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
        rw [a.toNat_add_le (by rw [e]; lia), e]
      have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
        rw [a.toNat_add_le (by rw [e2]; lia), e2]
      have e4 : (base + h + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
        rw [a.toNat_add_le (by rw [e3]; lia), e3]
      have ej : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by lia)
      have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
        rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia), ej]
      refine ⟨USize.le_iff_toNat_le.mpr (by rw [e4, usize_toNat]; lia),
        USize.lt_iff_toNat_lt.mpr (by rw [usize_toNat, ej1]; lia)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]

public theorem inv4First_sem (a tw : BigNat) (t j : USize) (ht hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % 4 = 0) (hn : 2 * (a.n / 4) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), t.toNat = j.toNat * 4 →
    Sem p.toNat (2 * p.toNat) a (fun y => if y < t.toNat then
      ilvlF (zf) 4 (ilvlF (zf) 2 f) y else f y) →
    Sem p.toNat (2 * p.toNat) (inv4First p pinv a tw t j ht hj)
      (ilvlF (zf) 4 (ilvlF (zf) 2 f)) := by
  fun_induction inv4First p pinv a tw t j ht hj with
  | case1 a t j ht hj hc e4' ej' ej1' hb e1 e2 e3 e4 ej ej1 z z0 z1 p2 c0 c1 c2 c3 b0 b1 b2 b3 ih =>
    intro f hbase hS
    have hQ := invQuad_sem hP (tw.get j (by lia)) (tw.get (j + j) (by lia))
      (tw.get (j + j + 1) (by lia)) (htw.get_lt _ _) (htw.get_lt _ _) (htw.get_lt _ _) a _ hS
      t (t + 1) (t + 1 + 1) (t + 1 + 1 + 1) t.toNat 1 rfl e1 (by rw [e2]) (by rw [e3]) (by lia) (by lia)
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia)
    refine ih (by simp only [n_set]; exact hdiv) (by simp only [n_set]; exact hn) f
      (by rw [e4, hj1, hbase]; lia) (hQ.congr fun y hy => ?_)
    have hz : mv p pinv (tw.get j (by lia)).toNat = zf j.toNat := by rw [get_toNat]; exact hzt _ (by lia)
    have hz0 : mv p pinv (tw.get (j + j) (by lia)).toNat = zf (2 * j.toNat) := by
      rw [get_toNat, ej, show j.toNat + j.toNat = 2 * j.toNat by lia]; exact hzt _ (by lia)
    have hz1 : mv p pinv (tw.get (j + j + 1) (by lia)).toNat = zf (2 * j.toNat + 1) := by
      rw [get_toNat, ej1, show j.toNat + j.toNat = 2 * j.toNat by lia]; exact hzt _ (by lia)
    rw [hz, hz0, hz1]
    have hq : ∀ s, s < 4 →
        invQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < t.toNat then ilvlF (zf) 4 (ilvlF (zf) 2 f) y else f y)
          1 t.toNat s =
        ilvlF (zf) 4 (ilvlF (zf) 2 f) (t.toNat + s) := by
      intro s hs
      have := inv2_quarter (zf) f 1 j.toNat t.toNat (by lia) (by lia) (by lia) s hs
      simp only [Nat.mul_one] at this
      rw [this]
      apply invQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> lia
    simp only [iquadF]
    by_cases y0 : y = t.toNat
    · have := hq 0 (by lia); rw [Nat.add_zero] at this; grind
    by_cases y1 : y = t.toNat + 1
    · have := hq 1 (by lia); grind
    by_cases y2 : y = t.toNat + 2 * 1
    · have := hq 2 (by lia); grind
    by_cases y3 : y = t.toNat + 3 * 1
    · have := hq 3 (by lia); grind
    grind
  | case2 a t j ht hj hc =>
    intro f hbase hS
    have hbn : t.toNat = a.n := by
      refine Nat.le_antisymm ht (Nat.not_lt.mp fun hlt => hc ?_)
      obtain ⟨N, hN⟩ : ∃ N, a.n = N * 4 := ⟨a.n / 4, by lia⟩
      have hNd : a.n / 4 = N := by lia
      have e4' : (t + 4).toNat = t.toNat + 4 := by
        rw [a.toNat_add_le (by rw [usize_four_toNat]; lia), usize_four_toNat]
      have ej : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by lia)
      have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
        rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia), ej]
      refine ⟨USize.le_iff_toNat_le.mpr (by rw [e4', usize_toNat]; lia),
        USize.lt_iff_toNat_lt.mpr (by rw [usize_toNat, ej1]; lia)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]


public theorem invLevels_sem (tw : BigNat) (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (a : BigNat) (m : USize) (hm) :
    a.n / 2 ≤ tw.n → ∀ (e E : Nat) (g : Nat → Fin p.toNat), m.toNat = 2 ^ e → a.n = 2 ^ E → e ≤ E →
    Sem p.toNat (2 * p.toNat) a (invF (zf) e g) →
    Sem p.toNat (2 * p.toNat) (invLevels p pinv a tw m hm) (invF (zf) E g) := by
  fun_induction invLevels p pinv a tw m hm with
  | case1 a m hm h4 e2 e3 e4 ih =>
    intro htn e E g hme hE heE hS
    have hle : e + 2 ≤ E := by
      have : 2 ^ (e + 2) ≤ 2 ^ E := by rw [Nat.pow_succ, Nat.pow_succ, ← hE, ← hme]; lia
      exact (Nat.pow_le_pow_iff_right (by decide)).mp this
    have hdvd : a.n % (4 * m.toNat) = 0 := by
      rw [hE, hme, show 4 * 2 ^ e = 2 ^ (e + 2) by rw [Nat.pow_succ, Nat.pow_succ]; lia]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hle)
    have hstep : Sem p.toNat (2 * p.toNat) (if h : m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
        else inv4Blocks p pinv a tw m hm (by lia) 0 0 (by simp) (by simp)) (invF (zf) (e + 2) g) := by
      split
      · next h1 =>
        have h1' : m.toNat = 1 := by rw [h1]; simp
        have he : e = 0 := by
          rcases e with _ | e
          · rfl
          · rw [Nat.pow_succ] at hme; lia
        subst he
        have := inv4First_sem hP a tw 0 0 (by simp) (by simp) htw zf hzt (by rw [h1'] at hdvd; exact hdvd)
          (by lia) (invF (zf) 0 g) (by simp) (hS.congr fun y _ => by simp)
        simpa [invF] using this
      · have := inv4Blocks_sem hP a tw m hm (by lia) 0 0 (by simp) (by simp) htw zf hzt hdvd
          (by
            have : a.n / (4 * m.toNat) ≤ a.n / 4 := Nat.div_le_div_left (by lia) (by lia)
            lia) (invF (zf) e g) (by simp) (hS.congr fun y _ => by simp)
        have e5 : 2 * m.toNat = 2 ^ (e + 1) := by rw [hme, Nat.pow_succ]; lia
        have e6 : 2 * (2 * m.toNat) = 2 ^ (e + 2) := by rw [e5, Nat.pow_succ 2 (e + 1)]; lia
        rw [e6, e5] at this
        simpa [invF] using this
    have hn' : (if h : m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
        else inv4Blocks p pinv a tw m hm (by lia) 0 0 (by simp) (by simp)).n = a.n := by
      split <;> simp
    exact ih (by rw [hn']; exact htn) (e + 2) E g
      (by rw [e4, hme, Nat.pow_succ, Nat.pow_succ]; lia) (by rw [hn']; exact hE) hle hstep
  | case2 a m hm h4 h2 =>
    intro htn e E g hme hE heE hS
    have hE' : E = e + 1 := by
      have h1 : 2 ^ (e + 1) ≤ 2 ^ E := by rw [Nat.pow_succ, ← hE, ← hme]; lia
      have h2' : 2 ^ E < 2 ^ (e + 2) := by rw [Nat.pow_succ, Nat.pow_succ, ← hE, ← hme]; lia
      have := (Nat.pow_le_pow_iff_right (by decide)).mp h1
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2'
      lia
    subst hE'
    have := invBlocks_sem hP a tw m hm (by lia) 0 0 (by simp) (by simp) htw zf hzt
      (by rw [hE, hme, Nat.pow_succ, Nat.mul_comm]; simp) (by
        have : a.n / (2 * m.toNat) ≤ a.n / 2 := Nat.div_le_div_left (by lia) (by lia)
        lia) (invF (zf) e g) (by simp) (hS.congr fun y _ => by simp)
    have e5 : 2 * m.toNat = 2 ^ (e + 1) := by rw [hme, Nat.pow_succ]; lia
    rw [e5] at this
    simpa [invF] using this
  | case3 a m hm h4 h2 =>
    intro htn e E g hme hE heE hS
    have hE' : E = e := by
      have h2' : 2 ^ E < 2 ^ (e + 1) := by rw [Nat.pow_succ, ← hE, ← hme]; lia
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2'
      lia
    subst hE'; exact hS


public theorem invLevelsTo_sem (tw : BigNat) (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (a : BigNat) (top : Nat) (m : USize) (hm) :
    a.n / 2 ≤ tw.n → ∀ (e E : Nat) (g : Nat → Fin p.toNat), m.toNat = 2 ^ e → top = 2 ^ E →
    a.n % 2 ^ E = 0 → top ≤ a.n → e ≤ E →
    Sem p.toNat (2 * p.toNat) a (invF (zf) e g) →
    Sem p.toNat (2 * p.toNat) (invLevelsTo p pinv a tw top m hm) (invF (zf) E g) := by
  fun_induction invLevelsTo p pinv a tw top m hm with
  | case1 a m hm h4 e2 e3 e4 ih =>
    intro htn e E g hme hE hdE htop heE hS
    have hle : e + 2 ≤ E := by
      have : 2 ^ (e + 2) ≤ 2 ^ E := by rw [Nat.pow_succ, Nat.pow_succ, ← hE, ← hme]; lia
      exact (Nat.pow_le_pow_iff_right (by decide)).mp this
    have hdvd : a.n % (4 * m.toNat) = 0 := by
      rw [hme, show 4 * 2 ^ e = 2 ^ (e + 2) by rw [Nat.pow_succ, Nat.pow_succ]; lia]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) (Nat.dvd_of_mod_eq_zero hdE))
    have hstep : Sem p.toNat (2 * p.toNat) (if h : m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
        else inv4Blocks p pinv a tw m hm (by lia) 0 0 (by simp) (by simp)) (invF (zf) (e + 2) g) := by
      split
      · next h1 =>
        have h1' : m.toNat = 1 := by rw [h1]; simp
        have he : e = 0 := by
          rcases e with _ | e
          · rfl
          · rw [Nat.pow_succ] at hme; lia
        subst he
        have := inv4First_sem hP a tw 0 0 (by simp) (by simp) htw zf hzt (by rw [h1'] at hdvd; exact hdvd)
          (by lia) (invF (zf) 0 g) (by simp) (hS.congr fun y _ => by simp)
        simpa [invF] using this
      · have := inv4Blocks_sem hP a tw m hm (by lia) 0 0 (by simp) (by simp) htw zf hzt hdvd
          (by
            have : a.n / (4 * m.toNat) ≤ a.n / 4 := Nat.div_le_div_left (by lia) (by lia)
            lia) (invF (zf) e g) (by simp) (hS.congr fun y _ => by simp)
        have e5 : 2 * m.toNat = 2 ^ (e + 1) := by rw [hme, Nat.pow_succ]; lia
        have e6 : 2 * (2 * m.toNat) = 2 ^ (e + 2) := by rw [e5, Nat.pow_succ 2 (e + 1)]; lia
        rw [e6, e5] at this
        simpa [invF] using this
    have hn' : (if h : m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
        else inv4Blocks p pinv a tw m hm (by lia) 0 0 (by simp) (by simp)).n = a.n := by
      split <;> simp
    exact ih (by rw [hn']; exact htn) (e + 2) E g
      (by rw [e4, hme, Nat.pow_succ, Nat.pow_succ]; lia) hE (by rw [hn']; exact hdE)
      (by rw [hn']; exact htop) hle hstep
  | case2 a m hm h4 h2 =>
    intro htn e E g hme hE hdE htop heE hS
    have hE' : E = e + 1 := by
      have h1 : 2 ^ (e + 1) ≤ 2 ^ E := by rw [Nat.pow_succ, ← hE, ← hme]; lia
      have h2' : 2 ^ E < 2 ^ (e + 2) := by rw [Nat.pow_succ, Nat.pow_succ, ← hE, ← hme]; lia
      have := (Nat.pow_le_pow_iff_right (by decide)).mp h1
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2'
      lia
    subst hE'
    have := invBlocks_sem hP a tw m hm (by lia) 0 0 (by simp) (by simp) htw zf hzt
      (by
        rw [hme, show 2 * 2 ^ e = 2 ^ (e + 1) by rw [Nat.pow_succ]; lia]; exact hdE) (by
        have : a.n / (2 * m.toNat) ≤ a.n / 2 := Nat.div_le_div_left (by lia) (by lia)
        lia) (invF (zf) e g) (by simp) (hS.congr fun y _ => by simp)
    have e5 : 2 * m.toNat = 2 ^ (e + 1) := by rw [hme, Nat.pow_succ]; lia
    rw [e5] at this
    simpa [invF] using this
  | case3 a m hm h4 h2 =>
    intro htn e E g hme hE hdE htop heE hS
    have hE' : E = e := by
      have h2' : 2 ^ E < 2 ^ (e + 1) := by rw [Nat.pow_succ, ← hE, ← hme]; lia
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2'
      lia
    subst hE'; exact hS

end

end Lean.Runtime.Big
