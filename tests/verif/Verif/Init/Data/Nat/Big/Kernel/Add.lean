module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Kernel.Window

/-! Correctness of the window additions, subtractions and comparisons. -/

namespace Lean.Runtime.Big

open BigNat

private theorem mulAdd_set (c : BigNat) (p : USize) (h) (v : UInt64) (co i len : Nat)
    (hp : p.toNat = co + i) (hi : i < len) :
    (c.set p h v).valFrom co len + c.digit (co + i) * 2 ^ (64 * i) =
      c.valFrom co len + v.toNat * 2 ^ (64 * i) := by
  have := c.valFrom_set_in p h v co len (by lia)
  rw [hp, show co + i - co = i by lia] at this; exact this

private theorem mulAdd_pow_succ (i : Nat) : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
  rw [Nat.mul_succ, Nat.pow_add]

private theorem mulAdd_mod_of_eq {a b M q : Nat} (h : a = b + M * q) (hb : b < M) : a % M = b := by
  subst h; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem mulAdd_mod_cancel {R t c' M : Nat} (h : (R + t) % M = c') :
    ∃ q, R + t = c' + M * q := ⟨(R + t) / M, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩

private theorem mulAdd_valFrom_step (s : BigNat) (so i n : Nat) (h : i < n) :
    s.valFrom (so + i) (n - i) = s.digit (so + i) + 2 ^ 64 * s.valFrom (so + (i + 1)) (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by lia, BigNat.valFrom_succ', show so + i + 1 = so + (i + 1) by lia]

private theorem mulAdd_valFrom_pred (a : BigNat) (q i : Nat) (h : 0 < i) :
    a.valFrom q i = a.valFrom q (i - 1) + a.digit (q + (i - 1)) * 2 ^ (64 * (i - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  simp [BigNat.valFrom]

private theorem mulAdd_lex {A A' u v X : Nat} (hA : A < X) (hA' : A' < X) (huv : u ≠ v) :
    A + u * X < A' + v * X ↔ u < v := by
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · have : (u + 1) * X ≤ v * X := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    exact ⟨fun _ => h, fun _ => by lia⟩
  · have : (v + 1) * X ≤ u * X := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    exact ⟨fun _ => by lia, fun h' => absurd h' (by lia)⟩

private theorem mulAdd_sub_of_mod {R S T M : Nat} (h : (R + S) % M = T) (hR : R < M) (hST : S ≤ T) :
    R = T - S := by
  obtain ⟨q, hq⟩ := mulAdd_mod_cancel h
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; lia
  · have := Nat.le_mul_of_pos_right M h0; lia

private theorem mulAdd_le_one (k : UInt64) (hk : k.toNat ≤ 1) (hk0 : ¬ k = 0) : k.toNat = 1 := by
  have : k.toNat ≠ 0 := fun e => hk0 (UInt64.toNat_inj.mp (by simpa using e))
  lia

public theorem incrLoop_spec (c : BigNat) (co len : USize) (hc) (i : USize) (hi) (k : UInt64)
    (hk : k.toNat ≤ 1) :
    (incrLoop c co len hc i hi k).valFrom co.toNat len.toNat =
        (c.valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) * k.toNat) % 2 ^ (64 * len.toNat) ∧
      Frame c (incrLoop c co len hc i hi k) co.toNat len.toNat := by
  fun_induction incrLoop c co len hc i hi k with
  | case1 c hc i hi =>
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨(Nat.mod_eq_of_lt (c.valFrom_lt _ _)).symm, Frame.refl _ _ _⟩
  | case2 c hc i hi k hk0 h hi' e x ih =>
    have hk1 := mulAdd_le_one k hk hk0
    simp only [dite_eq_ite] at ih
    have hx : x.toNat = (c.digit (co.toNat + i.toNat) + k.toNat) % 2 ^ 64 := by
      simp only [x, UInt64.toNat_add, BigNat.get_toNat, e]
    have hd := c.digit_lt (co.toNat + i.toNat)
    have hkx : x.toNat + 2 ^ 64 * (if x = 0 then (1 : UInt64) else 0).toNat =
        c.digit (co.toNat + i.toNat) + k.toNat := by
      by_cases hx0 : x = 0
      · rw [ite_eq_left hx0]
        have : x.toNat = 0 := by rw [hx0]; rfl
        simp only [UInt64.toNat_one]; lia
      · rw [ite_eq_right hx0]
        have : x.toNat ≠ 0 := fun e' => hx0 (UInt64.toNat_inj.mp (by simpa using e'))
        simp only [UInt64.toNat_zero]; lia
    have hs := mulAdd_set c (co + i) (by lia) x co.toNat i.toNat len.toNat e hi'
    obtain ⟨ih1, ih2⟩ := ih (by split <;> simp)
    refine ⟨?_, Frame.trans (Frame.set c (co + i) _ x _ _ (by lia)) ih2 (by lia)⟩
    rw [ih1, toNat_succ_of_lt h, mulAdd_pow_succ]
    have key : (c.set (co + i) (by lia) x).valFrom co.toNat len.toNat +
        2 ^ (64 * i.toNat) * 2 ^ 64 * (if x = 0 then (1 : UInt64) else 0).toNat =
        c.valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) * k.toNat := by
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize (if x = 0 then (1 : UInt64) else 0).toNat = k' at *
      generalize (2 : Nat) ^ 64 = B at *
      have : X * (x.toNat + B * k') = X * (c.digit (co.toNat + i.toNat) + k.toNat) := by rw [hkx]
      grind
    rw [key]

  | case3 c hc i hi k hk0 h =>
    have := not_lt_toNat h
    rw [show i.toNat = len.toNat by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (c.valFrom_lt _ _)]
    exact ⟨rfl, Frame.refl _ _ _⟩

public theorem decrLoop_spec (c : BigNat) (co len : USize) (hc) (i : USize) (hi) (k : UInt64)
    (hk : k.toNat ≤ 1) :
    ((decrLoop c co len hc i hi k).valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) * k.toNat) %
        2 ^ (64 * len.toNat) = c.valFrom co.toNat len.toNat ∧
      Frame c (decrLoop c co len hc i hi k) co.toNat len.toNat := by
  fun_induction decrLoop c co len hc i hi k with
  | case1 c hc i hi =>
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨Nat.mod_eq_of_lt (c.valFrom_lt _ _), Frame.refl _ _ _⟩
  | case2 c hc i hi k hk0 h hi' e x ih =>
    have hk1 := mulAdd_le_one k hk hk0
    simp only [dite_eq_ite] at ih
    have hx : x.toNat = c.digit (co.toNat + i.toNat) := by simp only [x, BigNat.get_toNat, e]
    have hd := c.digit_lt (co.toNat + i.toNat)
    have hkx : (x - k).toNat + k.toNat = x.toNat + 2 ^ 64 * (if x = 0 then (1 : UInt64) else 0).toNat := by
      have hsub := UInt64.toNat_sub x k
      by_cases hx0 : x = 0
      · rw [ite_eq_left hx0]
        have : x.toNat = 0 := by rw [hx0]; rfl
        simp only [UInt64.toNat_one]; lia
      · rw [ite_eq_right hx0]
        have : x.toNat ≠ 0 := fun e' => hx0 (UInt64.toNat_inj.mp (by simpa using e'))
        simp only [UInt64.toNat_zero]; lia
    have hs := mulAdd_set c (co + i) (by lia) (x - k) co.toNat i.toNat len.toNat e hi'
    obtain ⟨ih1, ih2⟩ := ih (by split <;> simp)
    refine ⟨?_, Frame.trans (Frame.set c (co + i) _ _ _ _ (by lia)) ih2 (by lia)⟩
    rw [toNat_succ_of_lt h, mulAdd_pow_succ] at ih1
    have hq := Nat.mod_add_div ((decrLoop (c.set (co + i) (by lia) (x - k)) co len (by simp; lia) (i + 1)
      (by rw [toNat_succ_of_lt h]; lia) (if x = 0 then 1 else 0)).valFrom co.toNat len.toNat +
        2 ^ (64 * i.toNat) * 2 ^ 64 * (if x = 0 then (1 : UInt64) else 0).toNat) (2 ^ (64 * len.toNat))
    rw [ih1] at hq
    apply mulAdd_mod_of_eq (q := ((decrLoop (c.set (co + i) (by lia) (x - k)) co len (by simp; lia) (i + 1)
      (by rw [toNat_succ_of_lt h]; lia) (if x = 0 then 1 else 0)).valFrom co.toNat len.toNat +
        2 ^ (64 * i.toNat) * 2 ^ 64 * (if x = 0 then (1 : UInt64) else 0).toNat) / 2 ^ (64 * len.toNat))
      _ (c.valFrom_lt _ _)
    generalize ((decrLoop (c.set (co + i) (by lia) (x - k)) co len (by simp; lia) (i + 1)
      (by rw [toNat_succ_of_lt h]; lia) (if x = 0 then 1 else 0)).valFrom co.toNat len.toNat) = R at *
    rw [hx] at hkx
    generalize (2 : Nat) ^ (64 * i.toNat) = X at *
    generalize (if x = 0 then (1 : UInt64) else 0).toNat = k' at *
    generalize (2 : Nat) ^ 64 = B at *
    generalize (2 : Nat) ^ (64 * len.toNat) = M at *
    have : X * ((x - k).toNat + k.toNat) = X * (c.digit (co.toNat + i.toNat) + B * k') := by rw [hkx]
    grind
  | case3 c hc i hi k hk0 h =>
    have := not_lt_toNat h
    rw [show i.toNat = len.toNat by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (c.valFrom_lt _ _)]
    exact ⟨rfl, Frame.refl _ _ _⟩

public theorem addWin_spec (c : BigNat) (co len : USize) (hc) (s : BigNat) (so n : USize) (hs hn)
    (i : USize) (hi) (k : UInt64) (hk : k.toNat ≤ 1) :
    (addWin c co len hc s so n hs hn i hi k).valFrom co.toNat len.toNat =
        (c.valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) *
          (s.valFrom (so.toNat + i.toNat) (n.toNat - i.toNat) + k.toNat)) % 2 ^ (64 * len.toNat) ∧
      Frame c (addWin c co len hc s so n hs hn i hi k) co.toNat len.toNat := by
  fun_induction addWin c co len hc s so n hs hn i hi k with
  | case1 c hc i hi k h hi' e1 e2 p ih =>
    have hd := c.digit_lt (co.toNat + i.toNat)
    have he := s.digit_lt (so.toNat + i.toNat)
    have hp1 : p.1.toNat = (c.digit (co.toNat + i.toNat) + s.digit (so.toNat + i.toNat) + k.toNat) % 2 ^ 64 := by
      simp only [p, toNat_addc_fst, BigNat.get_toNat, e1, e2]
    have hp2 : p.2.toNat = (c.digit (co.toNat + i.toNat) + s.digit (so.toNat + i.toNat) + k.toNat) / 2 ^ 64 := by
      simp only [p, toNat_addc_snd, BigNat.get_toNat, e1, e2]
    have hp := Nat.mod_add_div (c.digit (co.toNat + i.toNat) + s.digit (so.toNat + i.toNat) + k.toNat) (2 ^ 64)
    rw [← hp1, ← hp2] at hp
    have hk2 : p.2.toNat ≤ 1 := by rw [hp2]; rw [two_pow_64] at *; lia
    have hs' := mulAdd_set c (co + i) (by lia) p.1 co.toNat i.toNat len.toNat e2 (by lia)
    have hS := mulAdd_valFrom_step s so.toNat i.toNat n.toNat hi'
    obtain ⟨ih1, ih2⟩ := ih hk2
    refine ⟨?_, Frame.trans (Frame.set c (co + i) _ _ _ _ (by lia)) ih2 (by lia)⟩
    rw [ih1, toNat_succ_of_lt h, mulAdd_pow_succ]
    have key : (c.set (co + i) (by lia) p.1).valFrom co.toNat len.toNat +
        2 ^ (64 * i.toNat) * 2 ^ 64 *
          (s.valFrom (so.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) + p.2.toNat) =
        c.valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) *
          (s.valFrom (so.toNat + i.toNat) (n.toNat - i.toNat) + k.toNat) := by
      rw [hS]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize (2 : Nat) ^ 64 = B at *
      generalize s.valFrom (so.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = S' at *
      have : X * (p.1.toNat + B * p.2.toNat) =
        X * (c.digit (co.toNat + i.toNat) + s.digit (so.toNat + i.toNat) + k.toNat) := by rw [hp]
      grind
    rw [key]
  | case2 c hc i hi k h =>
    have := not_lt_toNat h
    obtain ⟨h1, h2⟩ := incrLoop_spec c co len hc i (by lia) k hk
    rw [show n.toNat - i.toNat = 0 by lia]
    simp only [BigNat.valFrom, Nat.zero_add]
    exact ⟨h1, h2⟩

public theorem subWin_spec (c : BigNat) (co len : USize) (hc) (s : BigNat) (so n : USize) (hs hn)
    (i : USize) (hi) (k : UInt64) (hk : k.toNat ≤ 1) :
    ((subWin c co len hc s so n hs hn i hi k).valFrom co.toNat len.toNat + 2 ^ (64 * i.toNat) *
          (s.valFrom (so.toNat + i.toNat) (n.toNat - i.toNat) + k.toNat)) % 2 ^ (64 * len.toNat) =
        c.valFrom co.toNat len.toNat ∧
      Frame c (subWin c co len hc s so n hs hn i hi k) co.toNat len.toNat := by
  fun_induction subWin c co len hc s so n hs hn i hi k with
  | case1 c hc i hi k h hi' e1 e2 p ih =>
    obtain ⟨hp, hk2⟩ := subb_spec (c.get (co + i) (by lia)) (s.get (so + i) (by lia)) k (by lia)
    simp only [BigNat.get_toNat, e1, e2] at hp
    have hp' : c.digit (co.toNat + i.toNat) + p.2.toNat * 2 ^ 64 =
        s.digit (so.toNat + i.toNat) + k.toNat + p.1.toNat := hp
    have hk2' : p.2.toNat ≤ 1 := Nat.le_of_lt_succ hk2
    clear hp hk2
    have hs' := mulAdd_set c (co + i) (by lia) p.1 co.toNat i.toNat len.toNat e2 (by lia)
    have hS := mulAdd_valFrom_step s so.toNat i.toNat n.toNat hi'
    obtain ⟨ih1, ih2⟩ := ih hk2'
    refine ⟨?_, Frame.trans (Frame.set c (co + i) _ _ _ _ (by lia)) ih2 (by lia)⟩
    rw [toNat_succ_of_lt h, mulAdd_pow_succ] at ih1
    obtain ⟨q, hq⟩ := mulAdd_mod_cancel ih1
    apply mulAdd_mod_of_eq (q := q) _ (c.valFrom_lt _ _)
    rw [hS]
    generalize (subWin (c.set (co + i) _ p.1) co len _ s so n hs hn (i + 1) _ p.2).valFrom co.toNat len.toNat = R at *
    generalize (2 : Nat) ^ (64 * i.toNat) = X at *
    generalize (2 : Nat) ^ 64 = B at *
    generalize (2 : Nat) ^ (64 * len.toNat) = M at *
    generalize s.valFrom (so.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = S' at *
    have : X * (c.digit (co.toNat + i.toNat) + p.2.toNat * B) =
      X * (s.digit (so.toNat + i.toNat) + k.toNat + p.1.toNat) := by rw [hp']
    grind
  | case2 c hc i hi k h =>
    have := not_lt_toNat h
    obtain ⟨h1, h2⟩ := decrLoop_spec c co len hc i (by lia) k hk
    rw [show n.toNat - i.toNat = 0 by lia]
    simp only [BigNat.valFrom, Nat.zero_add]
    exact ⟨h1, h2⟩

public theorem ltWin_spec (x : BigNat) (xo : USize) (y : BigNat) (yo i : USize) (hx hy) :
    ltWin x xo y yo i hx hy = decide (x.valFrom xo.toNat i.toNat < y.valFrom yo.toNat i.toNat) := by
  fun_induction ltWin x xo y yo i hx hy with
  | case1 i hx hy h hp e1 e2 u v huv ih =>
    rw [hp] at ih
    rw [ih, mulAdd_valFrom_pred x _ _ h, mulAdd_valFrom_pred y _ _ h]
    have hu : u.toNat = x.digit (xo.toNat + (i.toNat - 1)) := by simp only [u, BigNat.get_toNat, e1]
    have hv : v.toNat = y.digit (yo.toNat + (i.toNat - 1)) := by simp only [v, BigNat.get_toNat, e2]
    have : x.digit (xo.toNat + (i.toNat - 1)) = y.digit (yo.toNat + (i.toNat - 1)) := by
      rw [← hu, ← hv, huv]
    rw [this]
    simp only [decide_eq_decide]; lia
  | case2 i hx hy h hp e1 e2 u v huv =>
    rw [mulAdd_valFrom_pred x _ _ h, mulAdd_valFrom_pred y _ _ h]
    have hu : u.toNat = x.digit (xo.toNat + (i.toNat - 1)) := by simp only [u, BigNat.get_toNat, e1]
    have hv : v.toNat = y.digit (yo.toNat + (i.toNat - 1)) := by simp only [v, BigNat.get_toNat, e2]
    have hne : u.toNat ≠ v.toNat := fun e => huv (UInt64.toNat_inj.mp e)
    rw [hu, hv] at hne
    simp only [decide_eq_decide, UInt64.lt_iff_toNat_lt]
    rw [mulAdd_lex (x.valFrom_lt _ _) (y.valFrom_lt _ _) hne, hu, hv]
  | case3 i hx hy h =>
    rw [show i.toNat = 0 by lia]
    simp [BigNat.valFrom]

public theorem ltHalves_spec (a : BigNat) (ao m h : USize) (ha hm) :
    ltHalves a ao m h ha hm =
      decide (a.valFrom ao.toNat m.toNat < a.valFrom (ao.toNat + m.toNat) h.toNat) := by
  have e1 : (ao + m).toNat = ao.toNat + m.toNat := a.add_toNat (by lia)
  unfold ltHalves
  split
  · next hmh =>
    subst hmh
    rw [ltWin_spec, e1]
  · next hmh =>
    have hmh' : m.toNat = h.toNat + 1 := by
      have : m.toNat ≠ h.toNat := fun e => hmh (USize.toNat_inj.mp e)
      lia
    have e2 : (ao + h).toNat = ao.toNat + h.toNat := a.add_toNat (by lia)
    dsimp only
    rw [ltWin_spec, e1, hmh', BigNat.valFrom]
    have hd : (a.get (ao + h) (by lia)).toNat = a.digit (ao.toNat + h.toNat) := by
      rw [BigNat.get_toNat, e2]
    have hl1 := a.valFrom_lt ao.toNat h.toNat
    have hl2 := a.valFrom_lt (ao.toNat + (h.toNat + 1)) h.toNat
    by_cases h0 : a.get (ao + h) (by lia) = 0
    · have : a.digit (ao.toNat + h.toNat) = 0 := by rw [← hd, h0]; rfl
      simp only [h0, decide_true, Bool.true_and, this, Nat.zero_mul, Nat.add_zero]
    · have : a.digit (ao.toNat + h.toNat) ≠ 0 := by
        rw [← hd]; exact fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
      have : 2 ^ (64 * h.toNat) ≤ a.digit (ao.toNat + h.toNat) * 2 ^ (64 * h.toNat) :=
        Nat.le_mul_of_pos_left _ (by lia)
      simp only [h0, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; lia

public theorem absDiffHalves_spec (a : BigNat) (ao m h : USize) (ha hm) (lt : Bool)
    (hlt : lt = decide (a.valFrom ao.toNat m.toNat < a.valFrom (ao.toNat + m.toNat) h.toNat)) :
    (absDiffHalves a ao m h ha hm lt).valFrom 0 m.toNat =
      if lt then a.valFrom (ao.toNat + m.toNat) h.toNat - a.valFrom ao.toNat m.toNat
      else a.valFrom ao.toNat m.toNat - a.valFrom (ao.toNat + m.toNat) h.toNat := by
  have e1 : (ao + m).toNat = ao.toNat + m.toNat := a.add_toNat (by lia)
  have hz : m.toNat * 8 ≤ maxBytes := by have := a.n_le; lia
  have hl := a.valFrom_lt ao.toNat m.toNat
  have hl2 := a.valFrom_lt (ao.toNat + m.toNat) h.toNat
  have hhm : 2 ^ (64 * h.toNat) ≤ 2 ^ (64 * m.toNat) := Nat.pow_le_pow_right (by lia) (by lia)
  unfold absDiffHalves
  dsimp only
  cases lt
  · have hge : a.valFrom (ao.toNat + m.toNat) h.toNat ≤ a.valFrom ao.toNat m.toNat := by
      have := hlt.symm; simp only [decide_eq_false_iff_not] at this; lia
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hc1, _⟩ := copyWin_spec (zeros m hz) 0 a ao m (by lia) (by simp)
    obtain ⟨hs, _⟩ := subWin_spec (copyWin (zeros m hz) 0 a ao m (by lia) (by simp)) 0 m (by simp)
      a (ao + m) h (by lia) hm 0 (by simp) 0 (by simp)
    simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.sub_zero,
      e1] at hs hc1
    rw [hc1] at hs
    exact mulAdd_sub_of_mod hs (BigNat.valFrom_lt _ _ _) hge
  · have hlt' : a.valFrom ao.toNat m.toNat < a.valFrom (ao.toNat + m.toNat) h.toNat := by
      have := hlt.symm; simpa using this
    simp only [↓reduceIte]
    obtain ⟨hc1, hf⟩ := copyWin_spec (zeros m hz) 0 a (ao + m) h (by lia) (by simp; lia)
    obtain ⟨hs, _⟩ := subWin_spec (copyWin (zeros m hz) 0 a (ao + m) h (by lia) (by simp; lia)) 0 m
      (by simp) a ao m (by lia) (by lia) 0 (by simp) 0 (by simp)
    have hzv : (copyWin (zeros m hz) 0 a (ao + m) h (by lia) (by simp; lia)).valFrom 0 m.toNat =
        a.valFrom (ao.toNat + m.toNat) h.toNat := by
      have hsplit := (copyWin (zeros m hz) 0 a (ao + m) h (by lia) (by simp; lia)).valFrom_add 0
        h.toNat (m.toNat - h.toNat)
      rw [show h.toNat + (m.toNat - h.toNat) = m.toNat by lia] at hsplit
      rw [hsplit, hf.valFrom (0 + h.toNat) (m.toNat - h.toNat) (Or.inr (by simp)), BigNat.valFrom_zeros]
      simp only [USize.toNat_zero, e1] at hc1
      rw [hc1]; simp
    simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.sub_zero] at hs
    rw [hzv] at hs
    exact mulAdd_sub_of_mod hs (BigNat.valFrom_lt _ _ _) (by lia)

public theorem eqWin_spec (a : BigNat) (ao : USize) (b : BigNat) (bo n : USize) (ha hb) (i : USize)
    (hi) (h : eqWin a ao b bo n ha hb i hi = true) :
    a.valFrom ao.toNat i.toNat = b.valFrom bo.toNat i.toNat := by
  fun_induction eqWin a ao b bo n ha hb i hi with
  | case1 => simp at h
  | case2 i hi hlt h' e hne ih =>
    rw [e] at ih
    rw [mulAdd_valFrom_pred a _ _ h', mulAdd_valFrom_pred b _ _ h', ih h]
    have hd := congrArg UInt64.toNat (Classical.not_not.mp (by simpa using hne) :
      a.get (ao + (i - 1)) (by rw [a.add_toNat (by lia), e]; lia) =
        b.get (bo + (i - 1)) (by rw [b.add_toNat (by lia), e]; lia))
    rw [BigNat.get_toNat, BigNat.get_toNat, a.add_toNat (by lia), b.add_toNat (by lia), e] at hd
    rw [hd]
  | case3 i hi hlt =>
    have : i.toNat = 0 := by
      have : ¬ 0 < i.toNat := fun h' => hlt (USize.lt_iff_toNat_lt.mpr h')
      lia
    rw [this]; rfl

end Lean.Runtime.Big
