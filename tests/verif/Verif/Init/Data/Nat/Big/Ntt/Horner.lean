module

public import Verif.Init.Data.Nat.Big.Ntt.Crt
public import Verif.Init.Data.Nat.Big.Kernel.Window

/-! Horner's rule over the primes: the product from the Garner digits. -/

namespace Lean.Runtime.Big

open BigNat

public theorem mod_add_pow (V c o n : Nat) (hV : V < 2 ^ (64 * n)) (ho : n ≤ o) :
    (V + c * 2 ^ (64 * o)) % 2 ^ (64 * n) = V := by
  rw [show 64 * o = 64 * n + 64 * (o - n) by lia, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm _ (2 ^ (64 * n)), Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hV]

public theorem BigNat.val_set (c : BigNat) (p : USize) (h) (v : UInt64) :
    (c.set p h v).val + c.digit p.toNat * 2 ^ (64 * p.toNat) = c.val + v.toNat * 2 ^ (64 * p.toNat) := by
  have := c.valUpTo_set p h v c.n h
  simp only [BigNat.val, n_set]; exact this

public theorem carry_toNat (a c : UInt64) :
    (if a + c < c then (1 : UInt64) else 0).toNat = (a.toNat + c.toNat) / 2 ^ 64 := by
  have := a.toNat_lt; have := c.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  split <;> lia

public theorem carryLoop_spec (out : BigNat) (o : USize) (carry : UInt64) :
    (carryLoop out o carry).val = (out.val + carry.toNat * 2 ^ (64 * o.toNat)) % 2 ^ (64 * out.n) := by
  fun_induction carryLoop out o carry with
  | case1 out o =>
    simp [Nat.mod_eq_of_lt out.val_lt]
  | case2 out o carry h0 h ho s ih =>
    have hsz := out.n_lt_size'
    simp only [dite_eq_ite] at ih
    rw [ih, n_set, toNat_succ_of_lt_size (by lia)]
    have e1 := out.val_set o ho s
    have e2 : s.toNat = (out.digit o.toNat + carry.toNat) % 2 ^ 64 := by
      simp only [s, UInt64.toNat_add, get_toNat]
    have e3 := carry_toNat (out.get o ho) carry
    rw [get_toNat] at e3
    rw [e3]
    have key : (out.set o ho s).val + (out.digit o.toNat + carry.toNat) / 2 ^ 64 * 2 ^ (64 * (o.toNat + 1)) =
        out.val + carry.toNat * 2 ^ (64 * o.toNat) := by
      have hd := Nat.div_add_mod (out.digit o.toNat + carry.toNat) (2 ^ 64)
      rw [show 64 * (o.toNat + 1) = 64 * o.toNat + 64 by lia, Nat.pow_add]
      rw [← e2] at hd
      generalize (2 : Nat) ^ (64 * o.toNat) = B at *
      generalize (out.digit o.toNat + carry.toNat) / 2 ^ 64 = q at *
      generalize s.toNat = S at *
      generalize (out.set o ho s).val = V' at *
      have h2 : (out.digit o.toNat + carry.toNat) * B = (2 ^ 64 * q + S) * B := by rw [hd]
      grind
    rw [key]
  | case3 out o carry h0 h =>
    have : out.n ≤ o.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr h; rw [usize_toNat] at this; lia
    rw [mod_add_pow _ _ _ _ out.val_lt this]

public theorem arith2 {V2 V1 V0 d d1 lo hi s1 s2 c1 c2 B : Nat}
    (v2 : V2 + d1 * (B * 2 ^ 64) = V1 + s2 * (B * 2 ^ 64)) (v1 : V1 + d * B = V0 + s1 * B)
    (hd1 : 2 ^ 64 * c1 + s1 = d + lo) (hd2 : 2 ^ 64 * c2 + s2 = d1 + hi + c1) :
    V2 + c2 * (B * 2 ^ 64 * 2 ^ 64) = V0 + (lo + 2 ^ 64 * hi) * B := by
  have k1 : (2 ^ 64 * c1 + s1) * B = (d + lo) * B := by rw [hd1]
  have k2 : (2 ^ 64 * c2 + s2) * (B * 2 ^ 64) = (d1 + hi + c1) * (B * 2 ^ 64) := by rw [hd2]
  grind

public theorem addTwo_spec (out : BigNat) (w : USize) (lo hi : UInt64) :
    (addTwo out w lo hi).val =
      (out.val + (lo.toNat + 2 ^ 64 * hi.toNat) * 2 ^ (64 * w.toNat)) % 2 ^ (64 * out.n) := by
  have hsz := out.n_lt_size'
  have pw : (2 : Nat) ^ (64 * (w.toNat + 1)) = 2 ^ (64 * w.toNat) * 2 ^ 64 := by
    rw [show 64 * (w.toNat + 1) = 64 * w.toNat + 64 by lia, Nat.pow_add]
  unfold addTwo
  split
  · rename_i h
    have hw := out.toNat_of_lt_usize h
    have e1 := toNat_succ_of_lt_size (x := w) (by lia)
    have q1 := toNat_addc_fst (out.get w hw) lo 0
    have q2 := toNat_addc_snd (out.get w hw) lo 0
    rw [get_toNat] at q1 q2
    simp only [UInt64.toNat_zero, Nat.add_zero] at q1 q2
    have v1 := out.val_set w hw (addc (out.get w hw) lo 0).1
    have hd1 := Nat.div_add_mod (out.digit w.toNat + lo.toNat) (2 ^ 64)
    dsimp only
    split
    · rename_i h1
      have hw1 := (out.set w hw (addc (out.get w hw) lo 0).1).toNat_of_lt_usize h1
      simp only [n_set] at hw1
      rw [e1] at hw1
      have e2 := toNat_succ_of_lt_size (x := w + 1) (by lia)
      rw [carryLoop_spec, n_set, n_set, e2, e1]
      have hw1' : (w + 1).toNat < (out.set w hw (addc (out.get w hw) lo 0).1).n := by
        rw [n_set, e1]; exact hw1
      have r1 := toNat_addc_fst ((out.set w hw (addc (out.get w hw) lo 0).1).get (w + 1) hw1') hi
        (addc (out.get w hw) lo 0).2
      have r2 := toNat_addc_snd ((out.set w hw (addc (out.get w hw) lo 0).1).get (w + 1) hw1') hi
        (addc (out.get w hw) lo 0).2
      rw [get_toNat, e1, digit_set, ite_eq_right (by lia)] at r1 r2
      have v2 := (out.set w hw (addc (out.get w hw) lo 0).1).val_set (w + 1) hw1'
        (addc ((out.set w hw (addc (out.get w hw) lo 0).1).get (w + 1) hw1') hi (addc (out.get w hw) lo 0).2).1
      rw [e1, digit_set, ite_eq_right (by lia), pw] at v2
      have pw2 : (2 : Nat) ^ (64 * (w.toNat + 1 + 1)) = 2 ^ (64 * w.toNat) * 2 ^ 64 * 2 ^ 64 := by
        rw [show 64 * (w.toNat + 1 + 1) = 64 * w.toNat + 64 + 64 by lia, Nat.pow_add, Nat.pow_add]
      have hd1' := Nat.div_add_mod (out.digit w.toNat + lo.toNat) (2 ^ 64)
      rw [← q1, ← q2] at hd1'
      have hd2' := Nat.div_add_mod
        (out.digit (w.toNat + 1) + hi.toNat + (addc (out.get w hw) lo 0).2.toNat) (2 ^ 64)
      rw [← r1, ← r2] at hd2'
      rw [pw2, arith2 v2 v1 hd1' hd2']
    · rename_i h1
      have hn : out.n = w.toNat + 1 := by
        have := mt (USize.lt_iff_toNat_lt.mpr) h1
        rw [usize_toNat, n_set, e1] at this; lia
      rw [hn]
      rw [show (2 : Nat) ^ 64 * hi.toNat = hi.toNat * 2 ^ 64 by grind]
      have k1 : (out.digit w.toNat + lo.toNat) * 2 ^ (64 * w.toNat) =
        (2 ^ 64 * ((out.digit w.toNat + lo.toNat) / 2 ^ 64) + (addc (out.get w hw) lo 0).1.toNat) *
          2 ^ (64 * w.toNat) := by rw [q1, hd1]
      have key : out.val + (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ (64 * w.toNat) =
          (out.set w hw (addc (out.get w hw) lo 0).1).val +
            (hi.toNat + (out.digit w.toNat + lo.toNat) / 2 ^ 64) * 2 ^ (64 * (w.toNat + 1)) := by
        rw [pw]
        generalize (2 : Nat) ^ (64 * w.toNat) = B at *
        grind
      rw [key, mod_add_pow _ _ _ _ (by rw [← hn, ← n_set out w hw]; exact BigNat.val_lt _) (Nat.le_refl _)]
  · rename_i h
    have : out.n ≤ w.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr h; rw [usize_toNat] at this; lia
    rw [mod_add_pow _ _ _ _ out.val_lt this]

public theorem split_shift (d sh : UInt64) (hs : sh.toNat < 64) :
    (d <<< sh).toNat + 2 ^ 64 * ((d >>> 1) >>> (63 - sh)).toNat = d.toNat * 2 ^ sh.toNat := by
  have h63 : (63 - sh).toNat = 63 - sh.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, h63, Nat.mod_eq_of_lt hs, show (1 : UInt64).toNat % 64 = 1 from rfl,
    Nat.mod_eq_of_lt (show 63 - sh.toNat < 64 by lia), Nat.div_div_eq_div_mul]
  have hd := d.toNat_lt
  generalize sh.toNat = s at *
  generalize d.toNat = D at *
  rw [show 2 ^ 1 * 2 ^ (63 - s) = 2 ^ (64 - s) by rw [← Nat.pow_add]; congr 1; lia]
  have e64 : (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; lia
  have hm := Nat.div_add_mod D (2 ^ (64 - s))
  have hr := Nat.mod_lt D (Nat.two_pow_pos (64 - s))
  generalize D / 2 ^ (64 - s) = q at *
  generalize D % 2 ^ (64 - s) = r at *
  subst hm
  have hrs : r * 2 ^ s < 2 ^ 64 := by
    rw [e64]; exact Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos s)
  rw [show (2 ^ (64 - s) * q + r) * 2 ^ s = r * 2 ^ s + 2 ^ 64 * q by rw [e64]; grind,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrs]

/-- `Σ_{c ≤ u < n} F u x^u`. -/
@[expose] public def tsum (F : Nat → Nat) (x c n : Nat) : Nat := x ^ c * pev (fun u => F (c + u)) x (n - c)

public theorem pev_succ_low (f : Nat → Nat) (x : Nat) (m : Nat) :
    pev f x (m + 1) = f 0 + x * pev (fun u => f (u + 1)) x m := by
  induction m with
  | zero => simp [pev]
  | succ m ih =>
    rw [pev, ih, pev, Nat.pow_succ]
    grind

public theorem tsum_step (F : Nat → Nat) (x c n : Nat) (h : c < n) :
    tsum F x c n = F c * x ^ c + tsum F x (c + 1) n := by
  unfold tsum
  rw [show n - c = (n - (c + 1)) + 1 by lia, pev_succ_low, Nat.pow_succ]
  simp only [Nat.add_zero]
  rw [pev_congr x (n - (c + 1)) (g := fun u => F (c + 1 + u)) (fun t _ => by
    show F (c + (t + 1)) = F (c + 1 + t); congr 1; lia)]
  grind

public theorem tsum_zero (F : Nat → Nat) (x n : Nat) : tsum F x 0 n = pev F x n := by
  simp [tsum]

public theorem tsum_end (F : Nat → Nat) (x c n : Nat) (h : n ≤ c) : tsum F x c n = 0 := by
  simp [tsum, show n - c = 0 by lia, pev]

public theorem packAdd_spec (out a : BigNat) (o cnt bw : USize) (h) (c pos : USize)
    (hs : bw.toNat * cnt.toNat < USize.size) :
    c.toNat ≤ cnt.toNat → pos.toNat = bw.toNat * c.toNat →
      (packAdd out a o cnt bw h c pos).val =
        (out.val + tsum (fun u => a.digit (o.toNat + u)) (2 ^ bw.toNat) c.toNat cnt.toNat) %
          2 ^ (64 * out.n) := by
  fun_induction packAdd out a o cnt bw h c pos with
  | case1 out c pos hc hc' e d sh ih =>
    intro _ hpos
    have hc1 : bw.toNat * (c.toNat + 1) < USize.size := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (by lia)) hs
    have ec : (c + 1).toNat = c.toNat + 1 := toNat_succ_of_lt hc
    have ep : (pos + bw).toNat = bw.toNat * (c.toNat + 1) := by
      rw [toNat_add_of_lt_size (by rw [hpos]; rw [Nat.mul_succ] at hc1; lia), hpos, Nat.mul_succ]
    rw [ih (by lia) (by rw [ec, ep]), n_addTwo, addTwo_spec, ec, Nat.mod_add_mod,
      tsum_step _ _ _ _ hc', Nat.add_assoc]
    congr 2
    have hsh : sh.toNat = pos.toNat % 64 := and31_toNat pos
    rw [split_shift d sh (by rw [hsh]; lia), shiftRight5_toNat, hsh, ← Nat.pow_mul,
      Nat.mul_assoc, ← Nat.pow_add, show pos.toNat % 64 + 64 * (pos.toNat / 64) = pos.toNat by lia,
      hpos, Nat.pow_mul]
    simp only [d, get_toNat, e]
  | case2 out c pos hc =>
    intro hc' _
    rw [tsum_end _ _ _ _ (by have := mt USize.lt_iff_toNat_lt.mpr hc; lia), Nat.add_zero,
      Nat.mod_eq_of_lt out.val_lt]

public theorem mulAddW_spec (p : UInt64) (xw : BigNat) (j : USize) (carry : UInt64) :
    j.toNat ≤ xw.n →
      (mulAddW p xw j carry).val =
        (xw.valUpTo j.toNat + 2 ^ (64 * j.toNat) *
          (xw.valFrom j.toNat (xw.n - j.toNat) * p.toNat + carry.toNat)) % 2 ^ (64 * xw.n) := by
  fun_induction mulAddW p xw j carry with
  | case1 xw j carry h hj m ih =>
    intro _
    have hsz := xw.n_lt_size'
    have ej : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by lia)
    rw [ih (by rw [n_set, ej]; lia), n_set, ej, valUpTo_set_succ,
      xw.valFrom_set_out j hj m.1 _ _ (Or.inl (by lia))]
    have hf : xw.valFrom j.toNat (xw.n - j.toNat) =
        xw.digit j.toNat + 2 ^ 64 * xw.valFrom (j.toNat + 1) (xw.n - (j.toNat + 1)) := by
      rw [show xw.n - j.toNat = (xw.n - (j.toNat + 1)) + 1 by lia, BigNat.valFrom_succ']
    rw [hf]
    obtain ⟨m1, m2⟩ := toNat_mulAdd (xw.get j hj) p carry 0
    rw [get_toNat] at m1 m2
    simp only [UInt64.toNat_zero, Nat.add_zero] at m1 m2
    have hm := Nat.div_add_mod (xw.digit j.toNat * p.toNat + carry.toNat) (2 ^ 64)
    rw [← m1, ← m2] at hm
    have pw : (2 : Nat) ^ (64 * (j.toNat + 1)) = 2 ^ (64 * j.toNat) * 2 ^ 64 := by
      rw [show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by lia, Nat.pow_add]
    rw [pw]
    apply congrArg (· % 2 ^ (64 * xw.n))
    generalize (2 : Nat) ^ (64 * j.toNat) = B at *
    generalize (mulAdd (xw.get j hj) p carry 0).1.toNat = s at *
    generalize (mulAdd (xw.get j hj) p carry 0).2.toNat = c at *
    have k : (2 ^ 64 * c + s) * B = (xw.digit j.toNat * p.toNat + carry.toNat) * B := by rw [hm]
    grind
  | case2 xw j carry h =>
    intro hj
    have : j.toNat = xw.n := by
      have := mt USize.lt_iff_toNat_lt.mpr h; rw [usize_toNat] at this; lia
    rw [this, Nat.sub_self, BigNat.valFrom, Nat.zero_mul, Nat.zero_add, Nat.mul_comm,
      mod_add_pow _ _ _ _ (by rw [valUpTo_of_n_le _ _ (Nat.le_refl _)]; exact xw.val_lt) (Nat.le_refl _),
      valUpTo_of_n_le _ _ (Nat.le_refl _)]

public theorem mulAddW_zero (p : UInt64) (xw : BigNat) :
    (mulAddW p xw 0 0).val = xw.val * p.toNat % 2 ^ (64 * xw.n) := by
  rw [mulAddW_spec p xw 0 0 (by simp)]
  simp [BigNat.valUpTo, ← BigNat.val_eq_valFrom]

/-- `Σ_{l < i} P_l V_l`. -/
@[expose] public def hsum (V : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hsum V i + nttPP i * V i

public theorem hornerAll_spec (a : BigNat) (L cnt bw : USize) (r : Nat) (hn : r * L.toNat ≤ a.n)
    (hc : cnt.toNat ≤ L.toNat) (hs : bw.toNat * cnt.toNat < USize.size) (i : Nat) :
    ∀ out, i ≤ r → (hornerAll a L cnt bw out i).val =
      (out.val * nttPP i + hsum (fun l => pev (fun u => a.digit (l * L.toNat + u)) (2 ^ bw.toNat)
        cnt.toNat) i) % 2 ^ (64 * out.n) := by
  induction i with
  | zero =>
    intro out _
    simp [hornerAll, nttPP, hsum, Nat.mod_eq_of_lt out.val_lt]
  | succ i ih =>
    intro out hi
    have hsz := a.n_lt_size'
    have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
    have hir : (i + 1) * L.toNat ≤ r * L.toNat := Nat.mul_le_mul_right _ hi
    have hd : (USize.ofNat i * L).toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
    have hh : (USize.ofNat i * L).toNat + cnt.toNat ≤ a.n := by lia
    simp only [hornerAll, dite_eq_left hh]
    rw [ih _ (by lia), n_packAdd, n_mulAddW,
      packAdd_spec _ _ _ _ _ _ _ _ hs (by simp) (by simp), n_mulAddW, mulAddW_zero, USize.toNat_zero,
      tsum_zero, hd,
      Nat.mod_add_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, hsum, nttPP]
    apply congrArg (· % 2 ^ (64 * out.n))
    grind

end Lean.Runtime.Big
