module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Kernel.Window
public import Verif.Init.Data.Nat.Big.Mul.Basecase

/-! Correctness of the schoolbook squaring into a window. -/

namespace Lean.Runtime.Big

open BigNat

/-- The products of distinct digits in rows `j < i`: row `j` is `a[q + j] * a[q + j + 1, q + n)`
at digit `2 j + 1`. -/
@[expose] public def sqrBase_off (a : BigNat) (q n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sqrBase_off a q n i +
      a.digit (q + i) * a.valFrom (q + i + 1) (n - i - 1) * 2 ^ (64 * (2 * i + 1))

/-- The squares of the digits `a[q, q + m)`, the one of `a[q + j]` at digit `2 j`. -/
@[expose] public def sqrBase_diag (a : BigNat) : Nat → Nat → Nat
  | _, 0 => 0
  | q, m + 1 => a.digit q * a.digit q + 2 ^ 128 * sqrBase_diag a (q + 1) m

theorem sqrBase_square_aux (a : BigNat) (q n i : Nat) (hi : i ≤ n) :
    a.valFrom q n * a.valFrom q n + 2 ^ (64 * (2 * i)) * sqrBase_diag a (q + i) (n - i) =
      2 * sqrBase_off a q n i + sqrBase_diag a q n +
        2 ^ (64 * (2 * i)) * (a.valFrom (q + i) (n - i) * a.valFrom (q + i) (n - i)) := by
  induction i with
  | zero => simp [sqrBase_off]; lia
  | succ i ih =>
    have ih := ih (by lia)
    obtain ⟨r, hr⟩ : ∃ r, n - i = r + 1 := ⟨n - i - 1, by lia⟩
    rw [hr, BigNat.valFrom_succ', sqrBase_diag] at ih
    rw [show n - (i + 1) = r by lia, show q + (i + 1) = q + i + 1 by lia, sqrBase_off,
      show n - i - 1 = r by lia]
    rw [show 64 * (2 * (i + 1)) = 64 * (2 * i) + 128 by lia, Nat.pow_add]
    rw [show 64 * (2 * i + 1) = 64 * (2 * i) + 64 by lia, Nat.pow_add]
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add]]
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add]] at ih
    generalize 2 ^ (64 * (2 * i)) = P at *
    generalize (2 : Nat) ^ 64 = B at *
    grind

theorem sqrBase_square (a : BigNat) (q n : Nat) :
    a.valFrom q n * a.valFrom q n = 2 * sqrBase_off a q n n + sqrBase_diag a q n := by
  have := sqrBase_square_aux a q n n (Nat.le_refl _)
  simp only [Nat.sub_self, sqrBase_diag, BigNat.valFrom] at this
  lia

theorem sqrBase_off_last (a : BigNat) (q n : Nat) (hn : 0 < n) :
    sqrBase_off a q n n = sqrBase_off a q n (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  simp [sqrBase_off, BigNat.valFrom]

theorem sqrBase_shl (c t : UInt64) (ht : t.toNat ≤ 1) :
    ((c <<< 1) ||| t).toNat = 2 * c.toNat % 2 ^ 64 + t.toNat := by
  have h1 : (c <<< 1).toNat = c.toNat % 2 ^ 63 * 2 ^ 1 := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [show (1 : UInt64).toNat % 64 = 1 from rfl]
    lia
  rw [UInt64.toNat_or, h1, ByteArray.or_shift_eq_add _ _ _ (by lia)]
  lia

theorem sqrBase_shr (c : UInt64) : (c >>> 63).toNat = c.toNat / 2 ^ 63 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem sqrBase_dbl (c0 c1 t : UInt64) (ht : t.toNat ≤ 1) :
    ((c0 <<< 1) ||| t).toNat + 2 ^ 64 * ((c1 <<< 1) ||| (c0 >>> 63)).toNat +
        2 ^ 128 * (c1 >>> 63).toNat = 2 * (c0.toNat + 2 ^ 64 * c1.toNat) + t.toNat := by
  rw [sqrBase_shl _ _ ht, sqrBase_shl _ _ (by rw [sqrBase_shr]; have := c0.toNat_lt; lia),
    sqrBase_shr, sqrBase_shr]
  have := c0.toNat_lt; have := c1.toNat_lt
  lia

theorem sqrBase_mod (L Y B2 M : Nat) (hL : L < B2) :
    (L + B2 * Y) % (B2 * M) = L + B2 * (Y % M) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hY := Nat.mod_add_div Y M
  have : L + B2 * Y = (L + B2 * (Y % M)) + (B2 * M) * (Y / M) := by
    calc L + B2 * Y = L + B2 * (Y % M + M * (Y / M)) := by rw [hY]
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc]; lia
  rw [this, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 : B2 * (Y % M + 1) ≤ B2 * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM)
  rw [Nat.mul_add, Nat.mul_one] at h1
  lia

/-- Rows `i` and `i + 1` of `sqrRows`, in one pass. -/
theorem sqrBase_rows_step (a : BigNat) (ao n : USize) (c : BigNat) (co : USize) (i : USize)
    (h' : i.toNat + 2 < n.toNat)
    (e1 : (ao + i).toNat = ao.toNat + i.toNat) (e2 : (ao + i + 1).toNat = ao.toNat + i.toNat + 1)
    (e3 : (ao + i + 2).toNat = ao.toNat + i.toNat + 2)
    (e4 : (n - i - 2).toNat = n.toNat - i.toNat - 2)
    (e5 : (co + i + i + 1).toNat = co.toNat + 2 * i.toNat + 1)
    (e6 : (co + i + i + 2).toNat = co.toNat + 2 * i.toNat + 2) (h1 h2 h3 h4 h5 h6 h7)
    (hinv : c.valFrom co.toNat (n.toNat + i.toNat) = sqrBase_off a ao.toNat n.toNat i.toNat) :
    (addmul2Loop a (ao + i + 2) (n - i - 2) h1 (a.get (ao + i) h2) (a.get (ao + i + 1) h3)
        (c.set (co + i + i + 1) h4 (mulAdd (a.get (ao + i) h2) (a.get (ao + i + 1) h3)
          (c.get (co + i + i + 1) h5) 0).1)
        (co + i + i + 2) h6 0 h7
        (mulAdd (a.get (ao + i) h2) (a.get (ao + i + 1) h3) (c.get (co + i + i + 1) h5) 0).2 0).valFrom
        co.toNat (n.toNat + (i.toNat + 2)) = sqrBase_off a ao.toNat n.toNat (i.toNat + 2) ∧
    Frame c (addmul2Loop a (ao + i + 2) (n - i - 2) h1 (a.get (ao + i) h2) (a.get (ao + i + 1) h3)
        (c.set (co + i + i + 1) h4 (mulAdd (a.get (ao + i) h2) (a.get (ao + i + 1) h3)
          (c.get (co + i + i + 1) h5) 0).1)
        (co + i + i + 2) h6 0 h7
        (mulAdd (a.get (ao + i) h2) (a.get (ao + i + 1) h3) (c.get (co + i + i + 1) h5) 0).2 0)
      co.toNat (2 * n.toNat - 1) := by
  have hx : (a.get (ao + i) h2).toNat = a.digit (ao.toNat + i.toNat) := by
    rw [BigNat.get_toNat]; exact congrArg a.digit e1
  have hy : (a.get (ao + i + 1) h3).toNat = a.digit (ao.toNat + i.toNat + 1) := by
    rw [BigNat.get_toNat]; exact congrArg a.digit e2
  have hz : (c.get (co + i + i + 1) h5).toNat = c.digit (co.toNat + 2 * i.toNat + 1) := by
    rw [BigNat.get_toNat]; exact congrArg c.digit e5
  have hp := toNat_mulAdd (a.get (ao + i) h2) (a.get (ao + i + 1) h3) (c.get (co + i + i + 1) h5) 0
  rw [hz, UInt64.toNat_zero, Nat.add_zero] at hp
  generalize a.get (ao + i) h2 = x at *
  generalize a.get (ao + i + 1) h3 = y at *
  generalize mulAdd x y (c.get (co + i + i + 1) h5) 0 = p at *
  obtain ⟨s1, s2⟩ := addmul2Loop_spec a (ao + i + 2) (n - i - 2) h1 x y
    (c.set (co + i + i + 1) h4 p.1) (co + i + i + 2) h6 0 h7 p.2 0
  simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.pow_zero,
    Nat.one_mul, e3, e4, e6, UInt64.toNat_zero] at s1 s2
  -- the digits of `c1`
  have t1 : (c.set (co + i + i + 1) h4 p.1).valFrom co.toNat (2 * i.toNat + 1 + 1) =
      c.valFrom co.toNat (2 * i.toNat + 1) + p.1.toNat * 2 ^ (64 * (2 * i.toNat + 1)) :=
    BigNat.valFrom_set_top _ _ _ _ _ _ (by rw [e5]; lia)
  have t2 : (c.set (co + i + i + 1) h4 p.1).valFrom (co.toNat + 2 * i.toNat + 2)
      (n.toNat - i.toNat - 2) = c.valFrom (co.toNat + 2 * i.toNat + 2) (n.toNat - i.toNat - 2) :=
    BigNat.valFrom_set_out _ _ _ _ _ _ (by rw [e5]; lia)
  have f1 := Frame.set c (co + i + i + 1) h4 p.1 co.toNat (2 * n.toNat - 1) (by rw [e5]; lia)
  generalize c.set (co + i + i + 1) h4 p.1 = c1 at *
  generalize addmul2Loop a (ao + i + 2) (n - i - 2) h1 x y c1 (co + i + i + 2) h6 0 h7 p.2 0 = c2
    at *
  -- the digits of `c2`
  have A1 := c2.valFrom_add co.toNat (2 * i.toNat + 2) (n.toNat - i.toNat - 2 + 2)
  rw [show 2 * i.toNat + 2 + (n.toNat - i.toNat - 2 + 2) = n.toNat + (i.toNat + 2) by lia,
    show co.toNat + (2 * i.toNat + 2) = co.toNat + 2 * i.toNat + 2 by lia, s1, t2,
    s2.valFrom co.toNat (2 * i.toNat + 2) (Or.inl (by lia)),
    show 2 * i.toNat + 2 = 2 * i.toNat + 1 + 1 by lia, t1] at A1
  have A2 := c.valFrom_add co.toNat (2 * i.toNat + 1) (n.toNat - i.toNat - 1)
  rw [show 2 * i.toNat + 1 + (n.toNat - i.toNat - 1) = n.toNat + i.toNat by lia,
    show co.toNat + (2 * i.toNat + 1) = co.toNat + 2 * i.toNat + 1 by lia, hinv,
    show n.toNat - i.toNat - 1 = (n.toNat - i.toNat - 2) + 1 by lia,
    BigNat.valFrom_succ' c (co.toNat + 2 * i.toNat + 1) (n.toNat - i.toNat - 2),
    show co.toNat + 2 * i.toNat + 1 + 1 = co.toNat + 2 * i.toNat + 2 by lia] at A2
  -- the rows `i` and `i + 1` of `a`
  have R : sqrBase_off a ao.toNat n.toNat (i.toNat + 2) =
      sqrBase_off a ao.toNat n.toNat i.toNat +
        a.digit (ao.toNat + i.toNat) * (a.digit (ao.toNat + i.toNat + 1) + 2 ^ 64 *
          a.valFrom (ao.toNat + i.toNat + 2) (n.toNat - i.toNat - 2)) * 2 ^ (64 * (2 * i.toNat + 1)) +
        a.digit (ao.toNat + i.toNat + 1) *
          a.valFrom (ao.toNat + i.toNat + 2) (n.toNat - i.toNat - 2) *
            2 ^ (64 * (2 * (i.toNat + 1) + 1)) := by
    rw [sqrBase_off, sqrBase_off, show n.toNat - i.toNat - 1 = (n.toNat - i.toNat - 2) + 1 by lia,
      BigNat.valFrom_succ', show ao.toNat + (i.toNat + 1) = ao.toNat + i.toNat + 1 by lia,
      show n.toNat - (i.toNat + 1) - 1 = n.toNat - i.toNat - 2 by lia,
      show ao.toNat + i.toNat + 1 + 1 = ao.toNat + i.toNat + 2 by lia]
  refine ⟨?_, Frame.trans f1 (s2.mono (o' := co.toNat) (l' := 2 * n.toNat - 1) (by lia)) (by lia)⟩
  rw [A1, R, ← hx, ← hy]
  rw [show 64 * (2 * (i.toNat + 1) + 1) = 64 * (2 * i.toNat + 1) + 64 + 64 by lia,
    show 64 * (2 * i.toNat + 1 + 1) = 64 * (2 * i.toNat + 1) + 64 by lia]
  simp only [Nat.pow_add]
  have hd := Nat.div_add_mod (x.toNat * y.toNat + c.digit (co.toNat + 2 * i.toNat + 1)) (2 ^ 64)
  rw [← hp.1, ← hp.2] at hd
  generalize 2 ^ (64 * (2 * i.toNat + 1)) = P at *
  generalize (2 : Nat) ^ 64 = B at *
  clear A1 R s1 s2 t1 t2
  grind

theorem sqrBase_rows (a : BigNat) (ao n : USize) (ha) (c : BigNat) (co : USize) (hc) (i : USize) (hi) :
    i.toNat < n.toNat →
    c.valFrom co.toNat (n.toNat + i.toNat) = sqrBase_off a ao.toNat n.toNat i.toNat →
    (sqrRows a ao n ha c co hc i hi).valFrom co.toNat (2 * n.toNat - 1) =
        sqrBase_off a ao.toNat n.toNat (n.toNat - 1) ∧
      Frame c (sqrRows a ao n ha c co hc i hi) co.toNat (2 * n.toNat - 1) := by
  fun_induction sqrRows a ao n ha c co hc i hi with
  | case1 c hc i hi hi1 hi2 h h' e1 e2 e3 e4 e5a e5b e5 e6 ih =>
    intro hin hinv
    rw [hi2] at ih
    obtain ⟨s1, s2⟩ := sqrBase_rows_step a ao n c co i (by lia) e1 e2 e3 e4 e5 e6
      _ _ _ _ _ _ _ hinv
    obtain ⟨ih1, ih2⟩ := ih (by lia) s1
    exact ⟨ih1, Frame.trans s2 ih2 (by lia)⟩
  | case2 c hc i hi hi1 hi2 h h2 h' e1 e2 e3 e4a e4b e4 =>
    intro hin hinv
    have hv : (a.get (ao + i) (by lia)).toNat = a.digit (ao.toNat + i.toNat) := by
      rw [BigNat.get_toNat, e2]
    obtain ⟨s1, s2⟩ := addmul1Loop_spec a (ao + i + 1) (n - i - 1) (by lia)
      (a.get (ao + i) (by lia)) c (co + i + i + 1) (by lia) 0 (by simp) 0
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul, e1, e3, e4, hv] at s1 s2
    have hi' : i.toNat + 2 = n.toNat := by have := not_lt_toNat h; rw [hi2] at this; lia
    have A1 := (addmul1Loop a (ao + i + 1) (n - i - 1) (by lia)
      (a.get (ao + i) (by lia)) c (co + i + i + 1) (by lia) 0 (by simp) 0).valFrom_add co.toNat (2 * i.toNat + 1) (n.toNat - i.toNat)
    have A2 := c.valFrom_add co.toNat (2 * i.toNat + 1) (n.toNat - i.toNat - 1)
    have F := s2.valFrom co.toNat (2 * i.toNat + 1) (Or.inl (by lia))
    rw [show 2 * i.toNat + 1 + (n.toNat - i.toNat) = 2 * n.toNat - 1 by lia,
      show co.toNat + (2 * i.toNat + 1) = co.toNat + 2 * i.toNat + 1 by lia, F] at A1
    rw [show 2 * i.toNat + 1 + (n.toNat - i.toNat - 1) = n.toNat + i.toNat by lia,
      show co.toNat + (2 * i.toNat + 1) = co.toNat + 2 * i.toNat + 1 by lia, hinv] at A2
    rw [show n.toNat - i.toNat - 1 + 1 = n.toNat - i.toNat by lia] at s1
    refine ⟨?_, s2.mono (by lia)⟩
    rw [A1, s1, show n.toNat - 1 = i.toNat + 1 by lia, sqrBase_off, A2,
      show ao.toNat + i.toNat + 1 = ao.toNat + i.toNat + 1 by lia]
    grind
  | case3 c hc i hi hi1 hi2 h h2 =>
    intro hin hinv
    have := not_lt_toNat h2
    rw [hi1] at this
    rw [show 2 * n.toNat - 1 = n.toNat + i.toNat by lia, hinv,
      show n.toNat - 1 = i.toNat by lia]
    exact ⟨rfl, Frame.refl _ _ _⟩

theorem sqrBase_diagLoop (a : BigNat) (ao n : USize) (ha) (c : BigNat) (co : USize) (hc) (i : USize)
    (hi) (top k : UInt64) : top.toNat ≤ 1 →
    (sqrDiag a ao n ha c co hc i hi top k).valFrom co.toNat (2 * n.toNat) =
        c.valFrom co.toNat (2 * i.toNat) + 2 ^ (64 * (2 * i.toNat)) *
          ((2 * c.valFrom (co.toNat + 2 * i.toNat) (2 * (n.toNat - i.toNat)) + top.toNat +
            sqrBase_diag a (ao.toNat + i.toNat) (n.toNat - i.toNat) + k.toNat) %
              2 ^ (64 * (2 * (n.toNat - i.toNat)))) ∧
      Frame c (sqrDiag a ao n ha c co hc i hi top k) (co.toNat + 2 * i.toNat)
        (2 * (n.toNat - i.toNat)) := by
  fun_induction sqrDiag a ao n ha c co hc i hi top k with
  | case1 c hc i hi top k h h' e1 e2 e3 x c0 c1 p q ih =>
    intro htop
    have hs := toNat_succ_of_lt h
    rw [hs] at ih
    obtain ⟨ih1, ih2⟩ := ih (by rw [sqrBase_shr]; have := c1.toNat_lt; lia)
    -- the two written digits
    have hx : x.toNat = a.digit (ao.toNat + i.toNat) := by simp only [x]; rw [BigNat.get_toNat, e1]
    have hc0 : c0.toNat = c.digit (co.toNat + 2 * i.toNat) := by
      simp only [c0]; rw [BigNat.get_toNat, e2]
    have hc1 : c1.toNat = c.digit (co.toNat + 2 * i.toNat + 1) := by
      simp only [c1]; rw [BigNat.get_toNat, e3]
    have hp1 := toNat_addc_fst ((c0 <<< 1) ||| top) (x * x) k
    have hp2 := toNat_addc_snd ((c0 <<< 1) ||| top) (x * x) k
    have hq1 := toNat_addc_fst ((c1 <<< 1) ||| (c0 >>> 63)) (x.mulHi x) p.2
    have hq2 := toNat_addc_snd ((c1 <<< 1) ||| (c0 >>> 63)) (x.mulHi x) p.2
    have hP : p.1.toNat + 2 ^ 64 * p.2.toNat = ((c0 <<< 1) ||| top).toNat + (x * x).toNat + k.toNat := by
      simp only [p]; rw [hp1, hp2]; lia
    have hQ : q.1.toNat + 2 ^ 64 * q.2.toNat =
        ((c1 <<< 1) ||| (c0 >>> 63)).toNat + (x.mulHi x).toNat + p.2.toNat := by
      simp only [q]; rw [hq1, hq2]; lia
    have hX := UInt64.toNat_mulHi_mul_add x x
    have hD := sqrBase_dbl c0 c1 top htop
    have hpl := p.1.toNat_lt
    have hql := q.1.toNat_lt
    -- the window values before and after
    have W1 := (c.set (co + i + i) (by lia) p.1).valFrom_set_top (co + i + i + 1) (by
      rw [n_set]; lia) q.1 co.toNat (2 * i.toNat + 1) (by rw [e3]; lia)
    have W0 := c.valFrom_set_top (co + i + i) (by lia) p.1 co.toNat (2 * i.toNat) (by rw [e2])
    have U1 : ((c.set (co + i + i) (by lia) p.1).set (co + i + i + 1) (by rw [n_set]; lia) q.1).valFrom
        (co.toNat + 2 * (i.toNat + 1)) (2 * (n.toNat - (i.toNat + 1))) =
        c.valFrom (co.toNat + 2 * (i.toNat + 1)) (2 * (n.toNat - (i.toNat + 1))) := by
      rw [BigNat.valFrom_set_out _ _ _ _ _ _ (by lia), BigNat.valFrom_set_out _ _ _ _ _ _ (by lia)]
    have U0 := c.valFrom_succ' (co.toNat + 2 * i.toNat) (2 * (n.toNat - (i.toNat + 1)) + 1)
    have U0b := c.valFrom_succ' (co.toNat + 2 * i.toNat + 1) (2 * (n.toNat - (i.toNat + 1)))
    rw [show 2 * (n.toNat - (i.toNat + 1)) + 1 + 1 = 2 * (n.toNat - i.toNat) by lia] at U0
    rw [show co.toNat + 2 * i.toNat + 1 + 1 = co.toNat + 2 * (i.toNat + 1) by lia] at U0b
    have D0 : sqrBase_diag a (ao.toNat + i.toNat) (n.toNat - i.toNat) =
        a.digit (ao.toNat + i.toNat) * a.digit (ao.toNat + i.toNat) +
          2 ^ 128 * sqrBase_diag a (ao.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) := by
      rw [show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by lia, sqrBase_diag,
        show ao.toNat + i.toNat + 1 = ao.toNat + (i.toNat + 1) by lia]
    rw [show 2 * (i.toNat + 1) = 2 * i.toNat + 1 + 1 by lia, W1, W0] at ih1
    rw [show 2 * i.toNat + 1 + 1 = 2 * (i.toNat + 1) by lia, U1] at ih1
    have M2 : (2 : Nat) ^ (64 * (2 * (n.toNat - i.toNat))) =
        2 ^ 128 * 2 ^ (64 * (2 * (n.toNat - (i.toNat + 1)))) := by
      rw [show 64 * (2 * (n.toNat - i.toNat)) = 128 + 64 * (2 * (n.toNat - (i.toNat + 1))) by lia,
        Nat.pow_add]
    have P2 : (2 : Nat) ^ (64 * (2 * (i.toNat + 1))) = 2 ^ (64 * (2 * i.toNat)) * 2 ^ 128 := by
      rw [show 64 * (2 * (i.toNat + 1)) = 64 * (2 * i.toNat) + 128 by lia, Nat.pow_add]
    have P1 : (2 : Nat) ^ (64 * (2 * i.toNat + 1)) = 2 ^ (64 * (2 * i.toNat)) * 2 ^ 64 := by
      rw [show 64 * (2 * i.toNat + 1) = 64 * (2 * i.toNat) + 64 by lia, Nat.pow_add]
    have F1 : Frame c ((c.set (co + i + i) (by lia) p.1).set (co + i + i + 1) (by rw [n_set]; lia) q.1)
        (co.toNat + 2 * i.toNat) (2 * (n.toNat - i.toNat)) :=
      Frame.trans (Frame.set c (co + i + i) _ p.1 _ _ (by rw [e2]; lia))
        (Frame.set _ (co + i + i + 1) _ q.1 (co.toNat + 2 * i.toNat) (2 * (n.toNat - i.toNat))
          (by rw [e3]; lia)) (by lia)
    refine ⟨?_, Frame.trans F1 ih2 (by lia)⟩
    rw [ih1]
    generalize c.valFrom (co.toNat + 2 * (i.toNat + 1)) (2 * (n.toNat - (i.toNat + 1))) = U' at *
    generalize sqrBase_diag a (ao.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = D' at *
    have key : 2 * c.valFrom (co.toNat + 2 * i.toNat) (2 * (n.toNat - i.toNat)) + top.toNat +
        sqrBase_diag a (ao.toNat + i.toNat) (n.toNat - i.toNat) + k.toNat =
        (p.1.toNat + 2 ^ 64 * q.1.toNat) + 2 ^ 128 * (2 * U' + (c1 >>> 63).toNat + D' + q.2.toNat) := by
      rw [U0, U0b, D0, ← hx, ← hc0, ← hc1]
      rw [← hX] at *
      generalize (x * x).toNat = lo at *
      generalize (x.mulHi x).toNat = hi at *
      lia
    have hL : p.1.toNat + 2 ^ 64 * q.1.toNat < 2 ^ 128 := by
      have : 2 ^ 64 * q.1.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by lia)
      have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [show 128 = 64 + 64 by rfl, Nat.pow_add]
      rw [this]; lia
    rw [key, M2, sqrBase_mod _ _ _ _ hL, P2, P1]
    generalize (2 : Nat) ^ (64 * (2 * i.toNat)) = P
    generalize (2 * U' + (c1 >>> 63).toNat + D' + q.2.toNat) % 2 ^ (64 * (2 * (n.toNat - (i.toNat + 1)))) = Z
    have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [show 128 = 64 + 64 by rfl, Nat.pow_add]
    rw [this]
    generalize (2 : Nat) ^ 64 = B
    grind
  | case2 c hc i hi top k h =>
    intro _
    have := not_lt_toNat h
    rw [show n.toNat - i.toNat = 0 by lia, show i.toNat = n.toNat by lia]
    simp [Frame.refl, Nat.mod_one]

theorem sqrBase_final (a : BigNat) (ao n : USize) (ha) (c c2 : BigNat) (co : USize) (hc2)
    (h2 : c2.valFrom co.toNat (2 * n.toNat) = sqrBase_off a ao.toNat n.toNat (n.toNat - 1))
    (f2 : Frame c c2 co.toNat (2 * n.toNat)) (hn : 0 < n.toNat) (hi) :
    (sqrDiag a ao n ha c2 co hc2 0 hi 0 0).valFrom co.toNat (2 * n.toNat) =
        a.valFrom ao.toNat n.toNat * a.valFrom ao.toNat n.toNat ∧
      Frame c (sqrDiag a ao n ha c2 co hc2 0 hi 0 0) co.toNat (2 * n.toNat) := by
  obtain ⟨d1, d2⟩ := sqrBase_diagLoop a ao n ha c2 co hc2 0 hi 0 0 (by simp)
  simp only [USize.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.pow_zero,
    Nat.one_mul, BigNat.valFrom, UInt64.toNat_zero, Nat.zero_add] at d1 d2
  refine ⟨?_, Frame.trans f2 d2 (by lia)⟩
  rw [d1, h2, ← sqrBase_off_last _ _ _ hn, ← sqrBase_square]
  apply Nat.mod_eq_of_lt
  have := a.valFrom_lt ao.toNat n.toNat
  rw [show 64 * (2 * n.toNat) = 64 * n.toNat + 64 * n.toNat by lia, Nat.pow_add]
  exact Nat.mul_lt_mul'' this this

@[simp] theorem sqrBase_vf0 (a : BigNat) (q : Nat) : a.valFrom q 0 = 0 := rfl

theorem sqrBase_idx {a c : BigNat} {ao n co : USize} (ha : ao.toNat + n.toNat ≤ a.n)
    (hc : co.toNat + 2 * n.toNat ≤ c.n) (h1 : 1 < n) :
    1 < n.toNat ∧ (ao + 1).toNat = ao.toNat + 1 ∧ (n - 1).toNat = n.toNat - 1 ∧
      (co + 1).toNat = co.toNat + 1 := by
  have h1' : 1 < n.toNat := by have := USize.lt_iff_toNat_lt.mp h1; simpa using this
  exact ⟨h1', toNat_succ_of_lt_size (by have := a.n_small; lia), toNat_pred (by lia),
    toNat_succ_of_lt_size (by have := c.n_small; lia)⟩

theorem sqrBase_c2 (a : BigNat) (ao n : USize) (ha) (hn : 0 < n.toNat) (c c1 : BigNat) (co : USize)
    (hc1 : co.toNat + 2 * n.toNat ≤ c1.n) (z0 : c1.digit co.toNat = 0)
    (z1 : c1.digit (co.toNat + 2 * n.toNat - 1) = 0) (f1 : Frame c c1 co.toNat (2 * n.toNat)) :
    (if h1 : 1 < n then
        sqrRows a ao n ha
          (mul1Loop a (ao + 1) (n - 1) (by have := sqrBase_idx ha hc1 h1; lia)
            (a.get ao (by lia)) c1 (co + 1) (by have := sqrBase_idx ha hc1 h1; lia) 0
            (by simp) 0)
          co (by rw [n_mul1Loop]; lia) 1 (by have := sqrBase_idx ha hc1 h1; simp; lia)
      else c1).valFrom co.toNat (2 * n.toNat) = sqrBase_off a ao.toNat n.toNat (n.toNat - 1) ∧
    Frame c (if h1 : 1 < n then
        sqrRows a ao n ha
          (mul1Loop a (ao + 1) (n - 1) (by have := sqrBase_idx ha hc1 h1; lia)
            (a.get ao (by lia)) c1 (co + 1) (by have := sqrBase_idx ha hc1 h1; lia) 0
            (by simp) 0)
          co (by rw [n_mul1Loop]; lia) 1 (by have := sqrBase_idx ha hc1 h1; simp; lia)
      else c1) co.toNat (2 * n.toNat) := by
  split
  · next h1 =>
    obtain ⟨h1', e1, e2, e3⟩ := sqrBase_idx ha hc1 h1
    obtain ⟨m1, m2⟩ := mul1Loop_spec a (ao + 1) (n - 1) (by lia) (a.get ao (by lia)) c1 (co + 1)
      (by lia) 0 (by simp) 0
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul, e1, e2, e3, sqrBase_vf0, Nat.zero_add, BigNat.get_toNat] at m1 m2
    rw [show n.toNat - 1 + 1 = n.toNat by lia] at m1 m2
    have hm0 := m2 co.toNat (Or.inl (by lia))
    have hinv := BigNat.valFrom_succ' (mul1Loop a (ao + 1) (n - 1) (by lia) (a.get ao (by lia)) c1
      (co + 1) (by lia) 0 (by simp) 0) co.toNat n.toNat
    rw [hm0, z0, m1] at hinv
    obtain ⟨r1, r2⟩ := sqrBase_rows a ao n ha (mul1Loop a (ao + 1) (n - 1) (by lia)
      (a.get ao (by lia)) c1 (co + 1) (by lia) 0 (by simp) 0) co (by rw [n_mul1Loop]; lia) 1
      (by simp; lia)
      (by simp; lia) (by
        simp only [USize.toNat_one]
        rw [hinv]
        simp only [sqrBase_off, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
        grind)
    refine ⟨?_, Frame.trans (Frame.trans f1 (Frame.mono (o' := co.toNat) (l' := 2 * n.toNat) m2
      (by lia)) (by lia)) (Frame.mono (o' := co.toNat) (l' := 2 * n.toNat) r2 (by lia))
      (by lia)⟩
    have hv : ∀ x : BigNat, x.valFrom co.toNat (2 * n.toNat) = x.valFrom co.toNat (2 * n.toNat - 1) +
        x.digit (co.toNat + (2 * n.toNat - 1)) * 2 ^ (64 * (2 * n.toNat - 1)) := fun x => by
      rw [show 2 * n.toNat = (2 * n.toNat - 1) + 1 by lia]; rfl
    rw [hv, r1,
      r2 _ (Or.inr (by lia)), show co.toNat + (2 * n.toNat - 1) = co.toNat + 2 * n.toNat - 1 by lia,
      m2 _ (Or.inr (by lia)), z1]
    simp
  · next h1 =>
    have : n.toNat = 1 := by
      have := not_lt_toNat h1; simp at this; lia
    refine ⟨?_, f1⟩
    rw [this, show 1 - 1 = 0 by rfl, sqrBase_off]
    rw [this] at z1
    rw [show 2 * 1 = 0 + 1 + 1 by rfl, BigNat.valFrom, BigNat.valFrom, BigNat.valFrom]
    simp only [Nat.add_zero, z0, show co.toNat + (0 + 1) = co.toNat + 2 * 1 - 1 by lia, z1]

theorem sqrBase_c1 (c : BigNat) (co n : USize) (hn : 0 < n.toNat)
    (p : USize) (hp : p.toNat = co.toNat + 2 * n.toNat - 1) (h0 h1) :
    ((c.set co h0 0).set p h1 0).digit co.toNat = 0 ∧
      ((c.set co h0 0).set p h1 0).digit (co.toNat + 2 * n.toNat - 1) = 0 ∧
      Frame c ((c.set co h0 0).set p h1 0) co.toNat (2 * n.toNat) := by
  refine ⟨?_, ?_, Frame.trans (Frame.set c co h0 0 co.toNat (2 * n.toNat) (by lia))
    (Frame.set _ p h1 0 co.toNat (2 * n.toNat) (by lia)) (by lia)⟩
  · rw [BigNat.digit_set, BigNat.digit_set]; split <;> simp
  · rw [BigNat.digit_set, hp]; simp

public theorem sqrBaseInto_spec (a : BigNat) (ao n : USize) (ha) (hn) (c : BigNat) (co : USize) (hc) :
    (sqrBaseInto a ao n ha hn c co hc).valFrom co.toNat (2 * n.toNat) =
        a.valFrom ao.toNat n.toNat * a.valFrom ao.toNat n.toNat ∧
      Frame c (sqrBaseInto a ao n ha hn c co hc) co.toNat (2 * n.toNat) := by
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by lia)).trans (by lia)
  have en1 : (n + n - 1).toNat = 2 * n.toNat - 1 := by rw [toNat_pred (by lia), en]
  have e0 : (co + (n + n - 1)).toNat = co.toNat + 2 * n.toNat - 1 := by
    rw [c.add_toNat (by rw [en1]; lia), en1]; lia
  have hc1 : co.toNat + 2 * n.toNat ≤ ((c.set co (by lia) 0).set (co + (n + n - 1))
      (by rw [n_set]; lia) 0).n := by simp only [n_set]; lia
  obtain ⟨z0, z1, f1⟩ := sqrBase_c1 c co n hn _ e0 (by lia) (by rw [n_set]; lia)
  obtain ⟨d1, d2⟩ := sqrBase_c2 a ao n ha hn c _ co hc1 z0 z1 f1
  exact sqrBase_final a ao n ha c _ co _ d1 d2 hn _

end Lean.Runtime.Big
