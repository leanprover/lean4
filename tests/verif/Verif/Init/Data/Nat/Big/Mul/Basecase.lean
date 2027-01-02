module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Kernel.Window

/-! Correctness of the schoolbook multiplication into a window. -/

namespace Lean.Runtime.Big

open BigNat

/-! The digit arithmetic of `addmul2Loop` follows `addmul2_digit` of the division branch
(`fast-nat-div-dc`, commit 30063f334b). -/

private theorem mulBase_carry_l (a b : UInt64) :
    (a + b).toNat + (if a + b < a then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  split <;> lia

private theorem mulBase_carry_r (a b : UInt64) :
    (a + b).toNat + (if a + b < b then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  split <;> lia

private theorem mulBase_ite01 (c : Prop) [Decidable c] : (if c then (1 : UInt64) else 0).toNat < 2 := by
  split <;> decide

/-- One digit of `addmul2Loop`: `x * V + C + z = d2 + (k + c') * 2^64` for the stored digit `d2` and
the new two-digit carry `k + c' * 2^64`. -/
private theorem mulBase_addmul2_digit (x z v0 v1 c0 c1 lo0 lo1 d e f d2 b g k : UInt64)
    (h1 : lo0 = x * v0)
    (h2 : lo1 = x * v1) (h3 : d = z + lo0) (h4 : e = x.mulHi v0 + (if d < lo0 then 1 else 0))
    (h5 : f = e + lo1) (h6 : d2 = d + c0) (h7 : b = if d2 < d then 1 else 0) (h8 : g = f + c1)
    (h9 : k = g + b) :
    x.toNat * (v0.toNat + 2 ^ 64 * v1.toNat) + c0.toNat + 2 ^ 64 * c1.toNat + z.toNat =
      d2.toNat + 2 ^ 64 * (k.toNat + 2 ^ 64 * (x.mulHi v1 + (if f < lo1 then 1 else 0) +
        (if g < c1 then 1 else 0) + (if k < b then 1 else 0)).toNat) := by
  have hm0 := UInt64.toNat_mulHi_mul_add x v0
  have hm1 := UInt64.toNat_mulHi_mul_add x v1
  have hp0 : x.toNat * v0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := x.toNat_lt; lia) (by have := v0.toNat_lt; lia)
  have hp1 : x.toNat * v1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := x.toNat_lt; lia) (by have := v1.toNat_lt; lia)
  subst h1 h2 h3 h5 h6 h7 h8 h9
  have hd := mulBase_carry_r z (x * v0)
  have hf := mulBase_carry_r e (x * v1)
  have hd2 := mulBase_carry_l (z + x * v0) c0
  have hg := mulBase_carry_r (e + x * v1) c1
  have hk := mulBase_carry_r (e + x * v1 + c1) (if z + x * v0 + c0 < z + x * v0 then 1 else 0)
  have he : e.toNat = (x.mulHi v0).toNat + (if z + x * v0 < x * v0 then (1 : UInt64) else 0).toNat := by
    subst h4; have := mulBase_ite01 (z + x * v0 < x * v0)
    rw [UInt64.toNat_add]; rw [two_pow_64] at hm0 hp0; apply Nat.mod_eq_of_lt; lia
  rw [Nat.mul_add, Nat.mul_left_comm]
  generalize x.toNat * v0.toNat = P0 at *
  generalize x.toNat * v1.toNat = P1 at *
  generalize hb : (if z + x * v0 + c0 < z + x * v0 then (1 : UInt64) else 0) = b at *
  have hb2 : b.toNat < 2 := hb ▸ mulBase_ite01 _
  generalize hcd : (if z + x * v0 < x * v0 then (1 : UInt64) else 0) = cd at *
  have hcd2 : cd.toNat < 2 := hcd ▸ mulBase_ite01 _
  generalize hcf : (if e + x * v1 < x * v1 then (1 : UInt64) else 0) = cf at *
  generalize hcg : (if e + x * v1 + c1 < c1 then (1 : UInt64) else 0) = cg at *
  generalize hck : (if e + x * v1 + c1 + b < b then (1 : UInt64) else 0) = ck at *
  have h1 := hcf ▸ mulBase_ite01 (e + x * v1 < x * v1)
  have h2 := hcg ▸ mulBase_ite01 (e + x * v1 + c1 < c1)
  have h3 := hck ▸ mulBase_ite01 (e + x * v1 + c1 + b < b)
  have := z.toNat_lt; have := c0.toNat_lt; have := c1.toNat_lt; have := (e + x * v1 + c1 + b).toNat_lt
  have := (z + x * v0 + c0).toNat_lt; have := (x.mulHi v1).toNat_lt
  simp only [UInt64.toNat_add]
  rw [two_pow_64] at *
  lia

public theorem mul1Loop_spec (a : BigNat) (ao n : USize) (ha) (v : UInt64) (c : BigNat) (co : USize)
    (hc) (i : USize) (hi) (k : UInt64) :
    (mul1Loop a ao n ha v c co hc i hi k).valFrom co.toNat (n.toNat + 1) =
        c.valFrom co.toNat i.toNat + 2 ^ (64 * i.toNat) *
          (a.valFrom (ao.toNat + i.toNat) (n.toNat - i.toNat) * v.toNat + k.toNat) ∧
      Frame c (mul1Loop a ao n ha v c co hc i hi k) (co.toNat + i.toNat) (n.toNat - i.toNat + 1) := by
  fun_induction mul1Loop a ao n ha v c co hc i hi k with
  | case1 c hc i hi k h hi' e1 e2 p ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := toNat_succ_of_lt h
    rw [hs] at ih1 ih2
    have hx : (a.get (ao + i) (by lia)).toNat = a.digit (ao.toNat + i.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e1)
    have hp := toNat_mulAdd (a.get (ao + i) (by lia)) v 0 k
    rw [hx] at hp
    have hd := Nat.div_add_mod (a.digit (ao.toNat + i.toNat) * v.toNat + (0 : UInt64).toNat + k.toNat) (2 ^ 64)
    have htop := c.valFrom_set_top (co + i) (by lia) p.1 co.toNat i.toNat (by lia)
    have hsplit := a.valFrom_succ' (ao.toNat + i.toNat) (n.toNat - (i.toNat + 1))
    rw [show n.toNat - (i.toNat + 1) + 1 = n.toNat - i.toNat by lia,
      show ao.toNat + i.toNat + 1 = ao.toNat + (i.toNat + 1) by lia] at hsplit
    refine ⟨?_, ?_⟩
    · rw [ih1, htop, hsplit, show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      simp only [UInt64.toNat_zero, Nat.add_zero] at hp hd
      rw [hp.1, hp.2]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize a.valFrom (ao.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = A at *
      grind
    · exact (Frame.set c (co + i) _ p.1 _ _ (by lia)).trans ih2 (by lia)
  | case2 c hc i hi k h e =>
    have hle := not_lt_toNat h
    have hin : i.toNat = n.toNat := by lia
    refine ⟨?_, Frame.set c _ _ k _ _ (by lia)⟩
    rw [c.valFrom_set_top (co + n) _ k co.toNat n.toNat (by lia), hin, Nat.sub_self]
    simp [BigNat.valFrom]; grind

public theorem addmul1Loop_spec (a : BigNat) (ao n : USize) (ha) (v : UInt64) (c : BigNat)
    (co : USize) (hc) (i : USize) (hi) (k : UInt64) :
    (addmul1Loop a ao n ha v c co hc i hi k).valFrom co.toNat (n.toNat + 1) =
        c.valFrom co.toNat n.toNat + 2 ^ (64 * i.toNat) *
          (a.valFrom (ao.toNat + i.toNat) (n.toNat - i.toNat) * v.toNat + k.toNat) ∧
      Frame c (addmul1Loop a ao n ha v c co hc i hi k) (co.toNat + i.toNat) (n.toNat - i.toNat + 1) := by
  fun_induction addmul1Loop a ao n ha v c co hc i hi k with
  | case1 c hc i hi k h hi' e1 e2 p ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := toNat_succ_of_lt h
    rw [hs] at ih1 ih2
    have hx : (a.get (ao + i) (by lia)).toNat = a.digit (ao.toNat + i.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e1)
    have hz : (c.get (co + i) (by lia)).toNat = c.digit (co.toNat + i.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e2)
    have hp := toNat_mulAdd (a.get (ao + i) (by lia)) v (c.get (co + i) (by lia)) k
    rw [hx, hz] at hp
    have hd := Nat.div_add_mod
      (a.digit (ao.toNat + i.toNat) * v.toNat + c.digit (co.toNat + i.toNat) + k.toNat) (2 ^ 64)
    have hin := c.valFrom_set_in (co + i) (by lia) p.1 co.toNat n.toNat (by lia)
    simp only [e2, Nat.add_sub_cancel_left] at hin
    have hsplit := a.valFrom_succ' (ao.toNat + i.toNat) (n.toNat - (i.toNat + 1))
    rw [show n.toNat - (i.toNat + 1) + 1 = n.toNat - i.toNat by lia,
      show ao.toNat + i.toNat + 1 = ao.toNat + (i.toNat + 1) by lia] at hsplit
    refine ⟨?_, ?_⟩
    · rw [ih1, hsplit, show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      have hp1 : p.1.toNat = _ := hp.1
      have hp2 : p.2.toNat = _ := hp.2
      rw [hp2]
      rw [hp1] at hin
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize a.valFrom (ao.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = A at *
      generalize (a.digit (ao.toNat + i.toNat) * v.toNat + c.digit (co.toNat + i.toNat) + k.toNat) / 2 ^ 64 = Q at *
      generalize (a.digit (ao.toNat + i.toNat) * v.toNat + c.digit (co.toNat + i.toNat) + k.toNat) % 2 ^ 64 = R at *
      generalize (c.set (co + i) _ p.1).valFrom co.toNat n.toNat = C' at *
      grind
    · exact (Frame.set c (co + i) _ p.1 _ _ (by lia)).trans ih2 (by lia)
  | case2 c hc i hi k h e =>
    have hle := not_lt_toNat h
    have hin : i.toNat = n.toNat := by lia
    refine ⟨?_, Frame.set c _ _ k _ _ (by lia)⟩
    rw [c.valFrom_set_top (co + n) _ k co.toNat n.toNat (by lia), hin, Nat.sub_self]
    simp [BigNat.valFrom]; grind

public theorem addmul2Loop_spec (a : BigNat) (ao n : USize) (ha) (v0 v1 : UInt64) (c : BigNat)
    (co : USize) (hc) (i : USize) (hi) (c0 c1 : UInt64) :
    (addmul2Loop a ao n ha v0 v1 c co hc i hi c0 c1).valFrom co.toNat (n.toNat + 2) =
        c.valFrom co.toNat n.toNat + 2 ^ (64 * i.toNat) *
          (a.valFrom (ao.toNat + i.toNat) (n.toNat - i.toNat) * (v0.toNat + 2 ^ 64 * v1.toNat) +
            c0.toNat + 2 ^ 64 * c1.toNat) ∧
      Frame c (addmul2Loop a ao n ha v0 v1 c co hc i hi c0 c1) (co.toNat + i.toNat)
        (n.toNat - i.toNat + 2) := by
  fun_induction addmul2Loop a ao n ha v0 v1 c co hc i hi c0 c1 with
  | case1 c hc i hi c0 c1 h hi' e1 e2 x z lo0 lo1 d e f d2 b g k ih =>
    simp only [dite_eq_ite] at ih
    obtain ⟨ih1, ih2⟩ := ih
    have hs := toNat_succ_of_lt h
    rw [hs] at ih1 ih2
    have hx : x.toNat = a.digit (ao.toNat + i.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e1)
    have hz : z.toNat = c.digit (co.toNat + i.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e2)
    have hdig := mulBase_addmul2_digit x z v0 v1 c0 c1 lo0 lo1 d e f d2 b g k rfl rfl rfl rfl rfl
      rfl rfl rfl rfl
    rw [hx, hz] at hdig
    have hin := c.valFrom_set_in (co + i) (by lia) d2 co.toNat n.toNat (by lia)
    simp only [e2, Nat.add_sub_cancel_left] at hin
    have hsplit := a.valFrom_succ' (ao.toNat + i.toNat) (n.toNat - (i.toNat + 1))
    rw [show n.toNat - (i.toNat + 1) + 1 = n.toNat - i.toNat by lia,
      show ao.toNat + i.toNat + 1 = ao.toNat + (i.toNat + 1) by lia] at hsplit
    refine ⟨?_, ?_⟩
    · rw [ih1, hsplit, show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize a.valFrom (ao.toNat + (i.toNat + 1)) (n.toNat - (i.toNat + 1)) = A at *
      generalize (x.mulHi v1 + (if f < lo1 then 1 else 0) + (if g < c1 then 1 else 0) +
        (if k < b then 1 else 0)).toNat = C at *
      grind
    · exact (Frame.set c (co + i) _ d2 _ _ (by lia)).trans ih2 (by lia)
  | case2 c hc i hi c0 c1 h e e' =>
    have hle := not_lt_toNat h
    have hin : i.toNat = n.toNat := by lia
    refine ⟨?_, ((Frame.set c (co + n) _ c0 (co.toNat + i.toNat) (n.toNat - i.toNat + 2)
      (by lia)).trans (Frame.set (c.set (co + n) (by lia) c0) (co + n + 1) (by rw [n_set]; lia) c1
        (co.toNat + i.toNat) (n.toNat - i.toNat + 2) (by lia)) (by lia))⟩
    rw [BigNat.valFrom_set_top _ (co + n + 1) _ c1 co.toNat (n.toNat + 1) (by lia),
      c.valFrom_set_top (co + n) _ c0 co.toNat n.toNat (by lia), hin, Nat.sub_self,
      show 64 * (n.toNat + 1) = 64 * n.toNat + 64 by lia, Nat.pow_add]
    simp [BigNat.valFrom]; grind

public theorem mulRows_spec (a : BigNat) (ao na : USize) (ha) (b : BigNat) (bo nb : USize) (hb)
    (c : BigNat) (co : USize) (hc) (j : USize) (hj)
    (hinv : c.valFrom co.toNat (na.toNat + j.toNat) = a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat j.toNat) :
    (mulRows a ao na ha b bo nb hb c co hc j hj).valFrom co.toNat (na.toNat + nb.toNat) =
        a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c (mulRows a ao na ha b bo nb hb c co hc j hj) co.toNat (na.toNat + nb.toNat) := by
  fun_induction mulRows a ao na ha b bo nb hb c co hc j hj with
  | case1 c hc j hj hj1 h h' e1 e2 e3 hj2 ih =>
    have sp := addmul2Loop_spec a ao na ha (b.get (bo + j) (by lia)) (b.get (bo + j + 1) (by lia))
      c (co + j) (by lia) 0 (by simp) 0 0
    have hv0 : (b.get (bo + j) (by lia)).toNat = b.digit (bo.toNat + j.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e1)
    have hv1 : (b.get (bo + j + 1) (by lia)).toNat = b.digit (bo.toNat + j.toNat + 1) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e2)
    simp only [hv0, hv1, e3, USize.toNat_zero, Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul] at sp
    obtain ⟨sp1, sp2⟩ := sp
    have fr := sp2.mono (o' := co.toNat) (l' := na.toNat + nb.toNat) (by lia)
    obtain ⟨ih1, ih2⟩ := ih (by
      rw [hj2, show na.toNat + (j.toNat + 2) = j.toNat + (na.toNat + 2) by lia, BigNat.valFrom_add,
        sp2.valFrom co.toNat j.toNat (by lia), sp1,
        show j.toNat + 2 = j.toNat + 1 + 1 by lia, BigNat.valFrom, BigNat.valFrom,
        show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by lia, Nat.pow_add]
      have h2 := c.valFrom_add co.toNat j.toNat na.toNat
      rw [Nat.add_comm na.toNat j.toNat] at hinv
      rw [show bo.toNat + (j.toNat + 1) = bo.toNat + j.toNat + 1 by lia]
      generalize (2 : Nat) ^ (64 * j.toNat) = X at *
      grind)
    exact ⟨ih1, fr.trans ih2 (by lia)⟩
  | case2 c hc j hj hj1 h h2 h' e1 e3 =>
    have sp := addmul1Loop_spec a ao na ha (b.get (bo + j) (by lia)) c (co + j) (by lia) 0
      (by simp) 0
    have hv0 : (b.get (bo + j) (by lia)).toNat = b.digit (bo.toNat + j.toNat) :=
      (BigNat.get_toNat _ _ _).trans (congrArg _ e1)
    simp only [hv0, e3, USize.toNat_zero, Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul] at sp
    obtain ⟨sp1, sp2⟩ := sp
    have hnb : nb.toNat = j.toNat + 1 := by
      have := not_lt_toNat h; rw [hj1] at this; lia
    refine ⟨?_, sp2.mono (by lia)⟩
    rw [hnb, show na.toNat + (j.toNat + 1) = j.toNat + (na.toNat + 1) by lia, BigNat.valFrom_add,
      sp2.valFrom co.toNat j.toNat (by lia), sp1, BigNat.valFrom]
    have h2 := c.valFrom_add co.toNat j.toNat na.toNat
    rw [Nat.add_comm na.toNat j.toNat] at hinv
    generalize (2 : Nat) ^ (64 * j.toNat) = X at *
    grind
  | case3 c hc j hj hj1 h h2 =>
    have : j.toNat = nb.toNat := by have := not_lt_toNat h2; lia
    rw [this] at hinv
    exact ⟨hinv, Frame.refl _ _ _⟩

public theorem mulBaseInto_spec (a : BigNat) (ao na : USize) (ha) (b : BigNat) (bo nb : USize) (hb)
    (hnb) (c : BigNat) (co : USize) (hc) :
    (mulBaseInto a ao na ha b bo nb hb hnb c co hc).valFrom co.toNat (na.toNat + nb.toNat) =
        a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c (mulBaseInto a ao na ha b bo nb hb hnb c co hc) co.toNat (na.toNat + nb.toNat) := by
  have sp := mul1Loop_spec a ao na ha (b.get bo (by lia)) c co (by lia) 0 (by simp) 0
  simp only [mulBaseInto]
  have hv : (b.get bo (by lia)).toNat = b.digit bo.toNat := BigNat.get_toNat _ _ _
  simp only [hv, USize.toNat_zero, Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.pow_zero,
    Nat.one_mul] at sp
  obtain ⟨sp1, sp2⟩ := sp
  have h1 : (1 : USize).toNat = 1 := by simp
  obtain ⟨r1, r2⟩ := mulRows_spec a ao na ha b bo nb hb
    (mul1Loop a ao na ha (b.get bo (by lia)) c co (by lia) 0 (by simp) 0) co
    (by simp only [n_mul1Loop]; lia) 1
    (by rw [h1]; lia) (by rw [h1, sp1]; simp [BigNat.valFrom])
  exact ⟨r1, (sp2.mono (by lia)).trans r2 (by lia)⟩

end Lean.Runtime.Big
