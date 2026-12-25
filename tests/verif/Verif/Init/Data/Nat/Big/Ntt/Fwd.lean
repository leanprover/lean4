module

public import Verif.Init.Data.Nat.Big.Ntt.Word

/-! The forward transform loops compute the levels `lvlF`. -/

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwdInner_sem (z : UInt64) (hz : z.toNat < p.toNat) (a : BigNat) (m hi : USize) (hm)
    (t : USize) : ∀ (f : Nat → Fin p.toNat) (_hS : Sem p.toNat (4 * p.toNat) a f)
    (_ht : t.toNat ≤ hi.toNat) (_hd : hi.toNat ≤ t.toNat + m.toNat),
    Sem p.toNat (4 * p.toNat) (fwdInner p pinv z a m hi hm t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then f y + mv p pinv z.toNat * f (y + m.toNat)
      else if t.toNat + m.toNat ≤ y ∧ y < hi.toNat + m.toNat then
        f (y - m.toNat) - mv p pinv z.toNat * f y
      else f y) := by
  fun_induction fwdInner p pinv z a m hi hm t with
  | case1 a hm t h ht' e p2 u v ih =>
    intro f hS ht hd
    have hsucc := toNat_succ_of_lt h
    have b1 := hP.bfLo (a.get t (by lia)) (a.get (t + m) (by lia)) z (hS.digit_lt _ _)
      (hS.digit_lt _ _) hz
    have b2 := hP.bfHi (a.get t (by lia)) (a.get (t + m) (by lia)) z (hS.digit_lt _ _)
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

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem blk_divmod (j B y : Nat) (h1 : j * B ≤ y) (h2 : y < j * B + B) :
    y / B = j ∧ y % B = y - j * B := by
  have hB : 0 < B := by lia
  have e : y = (y - j * B) + B * j := by rw [Nat.mul_comm B j]; lia
  constructor
  · rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by lia), Nat.zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]; lia

/-- The twiddles `mv tw[j]`. -/
@[expose] public def twv (p pinv : UInt64) [NeZero p.toNat] (tw : BigNat) (j : Nat) : Fin p.toNat :=
  mv p pinv (tw.digit j)

/-- The twiddles are below `p`. -/
@[expose] public def TwB (p : UInt64) (tw : BigNat) : Prop := ∀ j, j < tw.n → tw.digit j < p.toNat

public theorem TwB.get_lt {p : UInt64} {tw : BigNat} (h : TwB p tw) (j : USize) (hj : j.toNat < tw.n) :
    (tw.get j hj).toNat < p.toNat := by
  rw [get_toNat]; exact h _ hj

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwdBlocks_sem (a tw : BigNat) (m : USize) (hm hmn) (base j : USize) (hb hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % (2 * m.toNat) = 0) (hn : a.n / (2 * m.toNat) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), base.toNat = j.toNat * (2 * m.toNat) →
    Sem p.toNat (4 * p.toNat) a (fun y => if y < base.toNat then lvlF (zf) (2 * m.toNat) f y else f y) →
    Sem p.toNat (4 * p.toNat) (fwdBlocks p pinv a tw m hm hmn base j hb hj) (lvlF (zf) (2 * m.toNat) f) := by
  fun_induction fwdBlocks p pinv a tw m hm hmn base j hb hj with
  | case1 a hmn base j hb hj h e e2 h1 h2 ih =>
    intro f hbase hS
    have hdiv' : (fwdInner p pinv (tw.get j h2) a m (base + m) (by lia) base).n % (2 * m.toNat) = 0 := by
      simp only [n_fwdInner]; exact hdiv
    have hn' : (fwdInner p pinv (tw.get j h2) a m (base + m) (by lia) base).n / (2 * m.toNat) ≤ tw.n := by
      simp only [n_fwdInner]; exact hn
    have hI := fwdInner_sem hP (tw.get j h2) (htw.get_lt _ _) a m (base + m) (by lia) base _ hS
      (by lia) (by lia)
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := tw.n_lt_size'; lia)
    refine ih hdiv' hn' f (by rw [e2, hj1, hbase, Nat.add_mul]; lia) (hI.congr fun y hy => ?_)
    rw [e] at *
    have hz : mv p pinv (tw.get j h2).toNat = zf j.toNat := by rw [get_toNat]; exact hzt _ h2
    rw [hz]
    simp only [lvlF, show 2 * m.toNat / 2 = m.toNat by lia]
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

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

/-- Two forward levels on the quarter `x, x + h, x + 2h, x + 3h`: entry `s`. -/
@[expose] public def fwdQ {q : Nat} (z z0 z1 : Fin q) (f : Nat → Fin q) (h x s : Nat) : Fin q :=
  let b0 := f x + z * f (x + 2 * h)
  let b2 := f x - z * f (x + 2 * h)
  let b1 := f (x + h) + z * f (x + 3 * h)
  let b3 := f (x + h) - z * f (x + 3 * h)
  if s = 0 then b0 + z0 * b1 else if s = 1 then b0 - z0 * b1 else if s = 2 then b2 + z1 * b3
  else b2 - z1 * b3

/-- `f` with the quarter at `x` replaced by the two levels. -/
@[expose] public def quadF {q : Nat} (z z0 z1 : Fin q) (f : Nat → Fin q) (h x y : Nat) : Fin q :=
  if y = x then fwdQ z z0 z1 f h x 0 else if y = x + h then fwdQ z z0 z1 f h x 1
  else if y = x + 2 * h then fwdQ z z0 z1 f h x 2 else if y = x + 3 * h then fwdQ z z0 z1 f h x 3
  else f y

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

/-- One step of two forward levels on four entries. -/
public theorem fwdQuad_sem (z z0 z1 : UInt64) (hz : z.toNat < p.toNat) (hz0 : z0.toNat < p.toNat)
    (hz1 : z1.toNat < p.toNat) (a : BigNat) (f : Nat → Fin p.toNat) (hS : Sem p.toNat (4 * p.toNat) a f)
    (i0 i1 i2 i3 : USize) (x h : Nat) (e0 : i0.toNat = x) (e1 : i1.toNat = x + h) (e2 : i2.toNat = x + 2 * h)
    (e3 : i3.toNat = x + 3 * h) (hh : 0 < h) (hn : x + 3 * h < a.n) :
    Sem p.toNat (4 * p.toNat)
      ((((a.set i0 (by lia) (red (p + p) (red (p + p) (a.get i0 (by lia)) + mont p pinv (a.get i2 (by lia)) z) +
          mont p pinv (red (p + p) (a.get i1 (by lia)) + mont p pinv (a.get i3 (by lia)) z) z0)).set i1 (by simp only [n_set]; lia)
        (red (p + p) (red (p + p) (a.get i0 (by lia)) + mont p pinv (a.get i2 (by lia)) z) -
          mont p pinv (red (p + p) (a.get i1 (by lia)) + mont p pinv (a.get i3 (by lia)) z) z0 + (p + p))).set i2 (by simp only [n_set]; lia)
        (red (p + p) (red (p + p) (a.get i0 (by lia)) - mont p pinv (a.get i2 (by lia)) z + (p + p)) +
          mont p pinv (red (p + p) (a.get i1 (by lia)) - mont p pinv (a.get i3 (by lia)) z + (p + p)) z1)).set i3 (by simp only [n_set]; lia)
        (red (p + p) (red (p + p) (a.get i0 (by lia)) - mont p pinv (a.get i2 (by lia)) z + (p + p)) -
          mont p pinv (red (p + p) (a.get i1 (by lia)) - mont p pinv (a.get i3 (by lia)) z + (p + p)) z1 + (p + p)))
      (quadF (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h x) := by
  have g0 := hS.digit_lt i0 (by lia); have g1 := hS.digit_lt i1 (by lia)
  have g2 := hS.digit_lt i2 (by lia); have g3 := hS.digit_lt i3 (by lia)
  have f0 := hS.fp_get' i0 (by lia) _ e0; have f1 := hS.fp_get' i1 (by lia) _ e1
  have f2 := hS.fp_get' i2 (by lia) _ e2; have f3 := hS.fp_get' i3 (by lia) _ e3
  have b0 := hP.bfLo _ _ z g0 g2 hz
  have b2 := hP.bfHi _ _ z g0 g2 hz
  have b1 := hP.bfLo _ _ z g1 g3 hz
  have b3 := hP.bfHi _ _ z g1 g3 hz
  have c0 := hP.bfLo _ _ z0 b0.1 b1.1 hz0
  have c1 := hP.bfHi _ _ z0 b0.1 b1.1 hz0
  have c2 := hP.bfLo _ _ z1 b2.1 b3.1 hz1
  have c3 := hP.bfHi _ _ z1 b2.1 b3.1 hz1
  have hS2 := (((hS.set i0 (by lia) _ _ c0.1 c0.2).set i1 (by simp only [n_set]; lia) _ _ c1.1 c1.2).set
    i2 (by simp only [n_set]; lia) _ _ c2.1 c2.2).set i3 (by simp only [n_set]; lia) _ _ c3.1 c3.2
  refine hS2.congr fun y _ => ?_
  simp only [upd, quadF, fwdQ, e0, e1, e2, e3]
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

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem fwdQ_congr {q : Nat} (z z0 z1 : Fin q) (f g : Nat → Fin q) (h x s : Nat)
    (e0 : f x = g x) (e1 : f (x + h) = g (x + h)) (e2 : f (x + 2 * h) = g (x + 2 * h))
    (e3 : f (x + 3 * h) = g (x + 3 * h)) : fwdQ z z0 z1 f h x s = fwdQ z z0 z1 g h x s := by
  simp only [fwdQ, e0, e1, e2, e3]

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwd4Inner_sem (z z0 z1 : UInt64) (hz : z.toNat < p.toNat) (hz0 : z0.toNat < p.toNat)
    (hz1 : z1.toNat < p.toNat) (a : BigNat) (h hi : USize) (hh) (t : USize) :
    ∀ (f : Nat → Fin p.toNat), Sem p.toNat (4 * p.toNat) a f → t.toNat ≤ hi.toNat →
    hi.toNat ≤ t.toNat + h.toNat →
    Sem p.toNat (4 * p.toNat) (fwd4Inner p pinv z z0 z1 a h hi hh t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat y 0
      else if t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat then
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - h.toNat) 1
      else if t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat then
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - 2 * h.toNat) 2
      else if t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat then
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat (y - 3 * h.toNat) 3
      else f y) := by
  fun_induction fwd4Inner p pinv z z0 z1 a h hi hh t with
  | case1 a hh t ht ht' e1 e2 e3 p2 a0 a1 a2 a3 u v b0 b2 u' v' b1 b3 x y x' y' ih =>
    intro f hS hti hd
    have hsucc := toNat_succ_of_lt ht
    have hQ := fwdQuad_sem hP z z0 z1 hz hz0 hz1 a f hS t (t + h) (t + h + h) (t + h + h + h) t.toNat h.toNat
      rfl e1 (by rw [e2]; lia) (by rw [e3]; lia) (by lia) (by lia)
    refine (ih _ hQ (by lia) (by lia)).congr fun y hy => ?_
    have hQc : ∀ x' s, t.toNat + 1 ≤ x' → x' < hi.toNat →
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat)
          (quadF (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat t.toNat) h.toNat x' s =
        fwdQ (mv p pinv z.toNat) (mv p pinv z0.toNat) (mv p pinv z1.toNat) f h.toNat x' s := by
      intro x' s h1 h2
      apply fwdQ_congr <;> simp only [quadF] <;> grind
    rw [hsucc]
    by_cases r0 : t.toNat ≤ y ∧ y < hi.toNat
    · by_cases y0 : y = t.toNat
      · subst y0; simp only [quadF]; grind
      · grind
    by_cases r1 : t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat
    · by_cases y0 : y = t.toNat + h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - h.toNat) 1 (by lia) (by lia); grind
    by_cases r2 : t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat
    · by_cases y0 : y = t.toNat + 2 * h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - 2 * h.toNat) 2 (by lia) (by lia); grind
    by_cases r3 : t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat
    · by_cases y0 : y = t.toNat + 3 * h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - 3 * h.toNat) 3 (by lia) (by lia); grind
    simp only [quadF]; grind
  | case2 a hh t ht =>
    intro f hS hti hd
    have := not_lt_toNat ht
    exact hS.congr fun y _ => by grind

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem lvlF_lo {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) ≤ y) (h2 : y < j * (2 * m) + m) :
    lvlF z (2 * m) f y = f y + z j * f (y + m) := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y h1 (by lia)
  simp only [lvlF, d1, d2, show 2 * m / 2 = m by lia, show y - j * (2 * m) < m by lia, ite_true]

public theorem lvlF_hi {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) + m ≤ y) (h2 : y < j * (2 * m) + 2 * m) :
    lvlF z (2 * m) f y = f (y - m) - z j * f y := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y (by lia) (by lia)
  simp only [lvlF, d1, d2, show 2 * m / 2 = m by lia, show ¬ y - j * (2 * m) < m by lia, ite_false]

/-- Two levels on a quarter of the block `j` of length `4h`. -/
public theorem lvl2_quarter {q : Nat} (z : Nat → Fin q) (f : Nat → Fin q) (h j x : Nat) (_hh : 0 < h)
    (h1 : j * (4 * h) ≤ x) (h2 : x < j * (4 * h) + h) (s : Nat) (hs : s < 4) :
    lvlF z (2 * h) (lvlF z (2 * (2 * h)) f) (x + s * h) = fwdQ (z j) (z (2 * j)) (z (2 * j + 1)) f h x s := by
  have e4 : j * (2 * (2 * h)) = j * (4 * h) := by rw [show 2 * (2 * h) = 4 * h by lia]
  have e2 : 2 * j * (2 * h) = j * (4 * h) := by grind
  have e2' : (2 * j + 1) * (2 * h) = j * (4 * h) + 2 * h := by rw [Nat.add_mul, e2, Nat.one_mul]
  generalize j * (4 * h) = base at e4 e2 e2' h1 h2
  simp only [fwdQ]
  rcases (by lia : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.zero_mul, Nat.add_zero, lvlF_lo z h (2 * j) _ x (by lia) (by lia),
      lvlF_lo z (2 * h) j f x (by lia) (by lia), lvlF_lo z (2 * h) j f (x + h) (by lia) (by lia)]
    simp only [ite_true]
    rw [show x + 2 * h = x + 2 * h by rfl, show x + h + 2 * h = x + 3 * h by lia]
  · rw [Nat.one_mul, lvlF_hi z h (2 * j) _ (x + h) (by lia) (by lia),
      Nat.add_sub_cancel, lvlF_lo z (2 * h) j f x (by lia) (by lia),
      lvlF_lo z (2 * h) j f (x + h) (by lia) (by lia)]
    simp only [show ¬ (1 = 0) by lia, ite_true, ite_false]
    rw [show x + h + 2 * h = x + 3 * h by lia]
  · rw [lvlF_lo z h (2 * j + 1) _ (x + 2 * h) (by lia) (by lia),
      lvlF_hi z (2 * h) j f (x + 2 * h) (by lia) (by lia),
      lvlF_hi z (2 * h) j f (x + 2 * h + h) (by lia) (by lia)]
    simp only [show ¬ (2 = 0) by lia, show ¬ (2 = 1) by lia, ite_true, ite_false]
    rw [show x + 2 * h - 2 * h = x by lia, show x + 2 * h + h - 2 * h = x + h by lia,
      show x + 2 * h + h = x + 3 * h by lia]
  · rw [lvlF_hi z h (2 * j + 1) _ (x + 3 * h) (by lia) (by lia),
      show x + 3 * h - h = x + 2 * h by lia,
      lvlF_hi z (2 * h) j f (x + 2 * h) (by lia) (by lia),
      lvlF_hi z (2 * h) j f (x + 3 * h) (by lia) (by lia)]
    simp only [show ¬ (3 = 0) by lia, show ¬ (3 = 1) by lia, show ¬ (3 = 2) by lia, ite_false]
    rw [show x + 2 * h - 2 * h = x by lia, show x + 3 * h - 2 * h = x + h by lia]

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwd4Blocks_sem (a tw : BigNat) (h : USize) (hh hhn) (base j : USize) (hb hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % (4 * h.toNat) = 0) (hn : 2 * (a.n / (4 * h.toNat)) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), base.toNat = j.toNat * (4 * h.toNat) →
    Sem p.toNat (4 * p.toNat) a (fun y => if y < base.toNat then
      lvlF (zf) (2 * h.toNat) (lvlF (zf) (2 * (2 * h.toNat)) f) y else f y) →
    Sem p.toNat (4 * p.toNat) (fwd4Blocks p pinv a tw h hh hhn base j hb hj)
      (lvlF (zf) (2 * h.toNat) (lvlF (zf) (2 * (2 * h.toNat)) f)) := by
  fun_induction fwd4Blocks p pinv a tw h hh hhn base j hb hj with
  | case1 a hhn base j hb hj hc e e2 e3 e4 h1 ej ej1 h2 ih =>
    intro f hbase hS
    have hdiv' : (fwd4Inner p pinv (tw.get j (by lia)) (tw.get (j + j) (by lia))
        (tw.get (j + j + 1) (by lia)) a h (base + h) (by lia) base).n % (4 * h.toNat) = 0 := by
      simp only [n_fwd4Inner]; exact hdiv
    have hn' : 2 * ((fwd4Inner p pinv (tw.get j (by lia)) (tw.get (j + j) (by lia))
        (tw.get (j + j + 1) (by lia)) a h (base + h) (by lia) base).n / (4 * h.toNat)) ≤ tw.n := by
      simp only [n_fwd4Inner]; exact hn
    have hI := fwd4Inner_sem hP (tw.get j (by lia)) (tw.get (j + j) (by lia))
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
        fwdQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < base.toNat then
            lvlF (zf) (2 * h.toNat) (lvlF (zf) (2 * (2 * h.toNat)) f) y else f y)
          h.toNat x s =
        lvlF (zf) (2 * h.toNat) (lvlF (zf) (2 * (2 * h.toNat)) f) (x + s * h.toNat) := by
      intro x s hx1 hx2 hs
      rw [lvl2_quarter _ f h.toNat j.toNat x hh (by lia) (by lia) s hs]
      apply fwdQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> lia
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

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwd4Last_sem (a tw : BigNat) (t j : USize) (ht hj)
    (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (hdiv : a.n % 4 = 0) (hn : 2 * (a.n / 4) ≤ tw.n) :
    ∀ (f : Nat → Fin p.toNat), t.toNat = j.toNat * 4 →
    Sem p.toNat (4 * p.toNat) a (fun y => if y < t.toNat then
      lvlF (zf) 2 (lvlF (zf) 4 f) y else f y) →
    Sem p.toNat (4 * p.toNat) (fwd4Last p pinv a tw t j ht hj)
      (lvlF (zf) 2 (lvlF (zf) 4 f)) := by
  fun_induction fwd4Last p pinv a tw t j ht hj with
  | case1 a t j ht hj hc e4' ej' ej1' hb e1 e2 e3 e4 ej ej1 z z0 z1 p2 a0 a1 a2 a3 u v b0 b2 u' v' b1 b3
      x y x' y' ih =>
    intro f hbase hS
    have hQ := fwdQuad_sem hP (tw.get j (by lia)) (tw.get (j + j) (by lia))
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
        fwdQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < t.toNat then lvlF (zf) 2 (lvlF (zf) 4 f) y else f y)
          1 t.toNat s =
        lvlF (zf) 2 (lvlF (zf) 4 f) (t.toNat + s) := by
      intro s hs
      have := lvl2_quarter (zf) f 1 j.toNat t.toNat (by lia) (by lia) (by lia) s hs
      simp only [Nat.mul_one] at this
      rw [this]
      apply fwdQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> lia
    simp only [quadF]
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

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem two_pow_half_eq (e : Nat) (k : Nat) (h : 2 ^ e / 2 = k) :
    (e = 0 ∧ k = 0) ∨ (0 < e ∧ 2 ^ e = 2 * k) := by
  cases e with
  | zero => left; simp at h; lia
  | succ e => right; rw [Nat.pow_succ] at h ⊢; lia

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem fwdLevels_sem (a tw : BigNat) (m : USize) (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (htn : a.n / 2 ≤ tw.n) :
    ∀ (e : Nat) (f : Nat → Fin p.toNat), m.toNat = 2 ^ e / 2 → a.n % 2 ^ e = 0 →
    Sem p.toNat (4 * p.toNat) a f →
    Sem p.toNat (4 * p.toNat) (fwdLevels p pinv a tw m) (fwdF (zf) e f) := by
  fun_induction fwdLevels p pinv a tw m with
  | case1 a hmn =>
    intro e f hm hdiv hS
    have h2' : (2 : USize).toNat = 2 := by simp
    rw [h2'] at hm
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨_, h⟩
    · lia
    have he : e = 2 := by
      rcases e with _ | _ | _ | e
      · simp at h
      · simp at h
      · rfl
      · rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at h; have := Nat.two_pow_pos e
        have : 2 ^ e * 2 * 2 * 2 ≥ 8 := by lia
        lia
    subst he
    have := fwd4Last_sem hP a tw 0 0 (by simp) (by simp) htw zf hzt (by simpa using hdiv) (by lia) f (by simp)
      (hS.congr fun y _ => by simp)
    simpa [fwdF] using this
  | case2 a hmn h2 =>
    intro e f hm hdiv hS
    have h1' : (1 : USize).toNat = 1 := by simp
    rw [h1'] at hm
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨he, h⟩
    · lia
    have he : e = 1 := by
      rcases e with _ | _ | e
      · simp at he
      · rfl
      · rw [Nat.pow_succ, Nat.pow_succ] at h; have := Nat.two_pow_pos e; lia
    subst he
    have := fwdBlocks_sem hP a tw 1 (by simp) hmn 0 0 (by simp) (by simp) htw zf hzt
      (by rw [h1']; simpa using hdiv) (by rw [h1']; lia) f (by simp) (hS.congr fun y _ => by simp)
    simp only [h1'] at this
    simpa [fwdF] using this
  | case3 a m hmn h2 h1 hm2 e1 e2 ih =>
    intro e f hm hdiv hS
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨he, h⟩
    · lia
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by
      rcases e with _ | _ | e
      · simp at he
      · simp at h; lia
      · lia⟩
    have hh : (m >>> 1).toNat = 2 ^ e' := by
      rw [e1]; rw [Nat.pow_succ, Nat.pow_succ] at h; lia
    have hB : 2 ^ (e' + 2) = 4 * (m >>> 1).toNat := by rw [hh, Nat.pow_succ, Nat.pow_succ]; lia
    have hb := fwd4Blocks_sem hP a tw (m >>> 1) (by lia) (by lia) 0 0 (by simp) (by simp) htw zf hzt
      (by rw [← hB]; exact hdiv) (by
        have : a.n / (4 * (m >>> 1).toNat) ≤ a.n / 4 := Nat.div_le_div_left (by lia) (by lia)
        lia) f (by simp) (hS.congr fun y _ => by simp)
    have := ih (by simp only [n_fwd4Blocks]; exact htn) e' _ (by
        rw [e2]; rw [Nat.pow_succ, Nat.pow_succ] at h; lia)
      (by
        simp only [n_fwd4Blocks]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by lia))
          (Nat.dvd_of_mod_eq_zero hdiv))) hb
    have e3 : 2 * (m >>> 1).toNat = 2 ^ (e' + 1) := by rw [hh, Nat.pow_succ]; lia
    have e4 : 2 * (2 * (m >>> 1).toNat) = 2 ^ (e' + 2) := by rw [hB]; lia
    rw [e4, e3] at this
    simpa [fwdF] using this
  | case4 a m hmn h2 h1 hm2 =>
    intro e f hm hdiv hS
    have h1' : m.toNat ≠ 1 := fun e => h1 (USize.toNat_inj.mp (by simpa using e))
    have h2' : m.toNat ≠ 2 := fun e => h2 (USize.toNat_inj.mp (by simpa using e))
    rcases two_pow_half_eq e _ hm.symm with ⟨rfl, _⟩ | ⟨_, h⟩
    · simpa [fwdF] using hS
    · grind
  | case5 a m hmn =>
    intro e f hm hdiv hS
    have hn0 : a.n = 0 := by
      rcases Nat.eq_zero_or_pos a.n with h | h
      · exact h
      · have := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero hdiv)
        have : 2 ^ e / 2 ≤ 2 ^ e := Nat.div_le_self _ _
        lia
    intro y hy; lia


public theorem fwdTop_sem (a tw : BigNat) (m : USize) (one : Bool) (htw : TwB p tw) (zf : Nat → Fin p.toNat) (hzt : ∀ j, j < tw.n → twv p pinv tw j = zf j) (htn : a.n / 2 ≤ tw.n) :
    ∀ (e : Nat) (f : Nat → Fin p.toNat), m.toNat = 2 ^ e / 2 → a.n % 2 ^ e = 0 →
    Sem p.toNat (4 * p.toNat) a f →
    Sem p.toNat (4 * p.toNat) (fwdTop p pinv a tw m one) (fwdF (zf) e f) := by
  intro e f hm hdiv hS
  unfold fwdTop
  split
  · next h =>
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h0⟩ | ⟨he, h2⟩
    · lia
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by lia⟩
    have hb := fwdBlocks_sem hP a tw m h.2.1 h.2.2 0 0 (by simp) (by simp) htw zf hzt
      (by rw [← h2]; exact hdiv) (by
        have : a.n / (2 * m.toNat) ≤ a.n / 2 := Nat.div_le_div_left (by lia) (by lia)
        lia) f (by simp) (hS.congr fun y _ => by simp)
    have hsh : (m >>> 1).toNat = m.toNat / 2 := usize_shr_toNat m 1 (by decide)
    have := fwdLevels_sem hP _ tw (m >>> 1) htw zf hzt (by simp only [n_fwdBlocks]; exact htn) e' _
      (by rw [hsh, hm, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)])
      (by
        simp only [n_fwdBlocks]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by lia))
          (Nat.dvd_of_mod_eq_zero hdiv))) hb
    rw [← h2] at this
    simpa [fwdF] using this
  · exact fwdLevels_sem hP a tw m htw zf hzt htn e f hm hdiv hS

end

end Lean.Runtime.Big
