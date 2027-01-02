module

public import Verif.Init.Data.Nat.Big.Ntt.Trunc

/-! The product by the transforms. -/

namespace Lean.Runtime.Big

open BigNat

public theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := by
  unfold clog2
  split
  · simp; lia
  · have := Nat.lt_log2_self (n := n - 1); lia

public theorem nttFits_spec {na nb r k b : Nat} (h : nttFits na nb r k b = true) :
    3 ≤ r ∧ r ≤ 4 ∧ 2 ≤ k ∧ k ≤ 32 ∧ 0 < b ∧ b ≤ 124 ∧
      nttCount na b + nttCount nb b ≤ 2 ^ k + 1 ∧ 2 * b + clog2 (nttCount nb b) + 1 ≤ 62 * r := by
  simp only [nttFits, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  have : nttPrimes = 4 := rfl
  lia

public theorem nttCount_spec (n b : Nat) (hb : 0 < b) :
    64 * n ≤ nttCount n b * b ∧ nttCount n b * b ≤ 64 * n + b - 1 ∧ (0 < n → 0 < nttCount n b) := by
  unfold nttCount
  have h1 := Nat.div_add_mod (64 * n + b - 1) b
  have h2 := Nat.mod_lt (64 * n + b - 1) hb
  rw [Nat.mul_comm] at h1
  refine ⟨by lia, by lia, fun hn => Nat.div_pos (by lia) hb⟩

public theorem coefN_le (X b c u : Nat) : coefN X b c u ≤ 2 ^ b - 1 := by
  unfold coefN; split
  · have := Nat.mod_lt (X / 2 ^ (b * u)) (Nat.two_pow_pos b); lia
  · lia

public theorem pconv_lt_PP (X Y b cx cy r : Nat) (hr : 3 ≤ r) (hr4 : r ≤ 4)
    (hb : 2 * b + clog2 cy + 1 ≤ 62 * r) (t : Nat) :
    pconv (coefN X b cx) (coefN Y b cy) cy t < nttPP r := by
  have h1 := pconv_le (coefN X b cx) (coefN Y b cy) (2 ^ b - 1) (coefN_le X b cx) (coefN_le Y b cy) cy t
  have h2 : cy * ((2 ^ b - 1) * (2 ^ b - 1)) ≤ 2 ^ clog2 cy * (2 ^ b * 2 ^ b) :=
    Nat.mul_le_mul (le_two_pow_clog2 cy) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have h3 : 2 ^ clog2 cy * (2 ^ b * 2 ^ b) ≤ 2 ^ (62 * r - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)
  have := nttPP_bound r hr hr4
  lia

public theorem pev_mul_left (f : Nat → Nat) (c x n : Nat) :
    pev (fun u => c * f u) x n = c * pev f x n := by
  induction n with
  | zero => simp [pev]
  | succ n ih => simp only [pev, ih]; grind

public theorem pev_zero_fun (x n : Nat) : pev (fun _ => 0) x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pev, ih]

public theorem hsum_gv (C : Nat → Nat) (x cnt r : Nat) :
    hsum (fun l => pev (fun u => gv (C u) l) x cnt) r = pev (fun u => gS (C u) r) x cnt := by
  induction r with
  | zero => simp [hsum, gS, pev_zero_fun]
  | succ r ih =>
    rw [hsum, ih, ← pev_mul_left, ← pev_add]
    rfl

public theorem hsum_congr {V V' : Nat → Nat} (r : Nat) (h : ∀ l < r, V l = V' l) :
    hsum V r = hsum V' r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [hsum, hsum, ih (fun l hl => h l (by lia)), h r (by lia)]

public theorem coefN_pev (X b c : Nat) (hX : X < 2 ^ (b * c)) : pev (coefN X b c) (2 ^ b) c = X := by
  rw [pev_congr (2 ^ b) c (g := fun i => X / 2 ^ (b * i) % 2 ^ b) (fun t ht => by
    simp only [coefN, ite_eq_left ht]), ← pev_coeffs, Nat.mod_eq_of_lt hX]

public theorem prod_pev (X Y b cx cy : Nat) (hX : X < 2 ^ (b * cx)) (hY : Y < 2 ^ (b * cy)) (hcy : 0 < cy) :
    X * Y = pev (pconv (coefN X b cx) (coefN Y b cy) cy) (2 ^ b) (cx + cy - 1) := by
  rw [← pev_pconv _ _ _ cx _ (fun t ht => by simp only [coefN]; rw [ite_eq_right (by lia)]) cy
    (by lia), coefN_pev X b cx hX, coefN_pev Y b cy hY]

public theorem val_lt_of_count (x : BigNat) (xo nx b : Nat) (hb : 0 < b) :
    x.valFrom xo nx < 2 ^ (b * nttCount nx b) := by
  have h1 := x.valFrom_lt xo nx
  have := (nttCount_spec nx b hb).1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm b]; lia))

public theorem n_convAll (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (bits : UInt64) (bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (res : BigNat) (m : Nat) :
    (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r res m).n = res.n := by
  induction m generalizing res with
  | zero => rfl
  | succ m ih => simp only [convAll, ih, n_copyInto]

public theorem nttMul_core (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (bits : UInt64) (bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (z0 : BigNat) (cnt : USize) (out : BigNat)
    (hk2 : 2 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcxy : cx.toNat + cy.toNat ≤ 2 * half.toNat + 1) (hcx : cx.toNat ≤ 2 * half.toNat)
    (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy)
    (hr3 : 3 ≤ r) (hr4 : r ≤ 4) (hz0 : r * (2 * half.toNat) ≤ z0.n)
    (hbits : 2 * bits.toNat + clog2 cy.toNat + 1 ≤ 62 * r)
    (hcnt : cnt.toNat = cx.toNat + cy.toNat - 1) (hcy0 : 0 < cy.toNat)
    (hX : x.valFrom xo.toNat nx.toNat < 2 ^ (bits.toNat * cx.toNat))
    (hY : y.valFrom yo.toNat ny.toNat < 2 ^ (bits.toNat * cy.toNat))
    (hs : bw.toNat * cnt.toNat < USize.size) (hout : out.val = 0)
    (hW : x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat < 2 ^ (64 * out.n)) :
    (hornerAll (garnerAll (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r)
      (half + half) r 0) (half + half) cnt bw out r).val =
        x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat := by
  have hsz := z0.n_lt_size'
  have eL : (half + half).toNat = 2 * half.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; lia)]; lia
  have hL0 : 0 < 2 * half.toNat := by lia
  have hcs := fun i (hi : i < r) => convPrime_spec i (by lia) x xo nx hx y yo ny hy sq bits bw cx cy
    k half hL h1 hk2 hk hhalf hb0 hb hbw hcxy hcx hcy hsx hsy hsq
  have hcd := convAll_digit x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r
    (fun i hi => (hcs i hi).1) r z0 (Nat.le_refl _) hz0
  generalize hC : (fun t => pconv (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
    (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t) = C
  have hblk : ∀ l < r, ∀ t < 2 * half.toNat,
      (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r).digit
        (l * (2 * half.toNat) + t) =
      (convPrime l x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit t := by
    intro l hl t ht
    have hlr : (l + 1) * (2 * half.toNat) ≤ r * (2 * half.toNat) := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at hlr
    rw [hcd, Nat.sub_self, Nat.zero_mul, ite_eq_left (by lia),
      Nat.mul_comm l, Nat.mul_add_div hL0, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  have hG : GarnerInv C (2 * half.toNat) r
      (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r) 0 := by
    refine ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun l _ hl t ht => ?_⟩
    rw [hblk l hl t ht, ← hC]
    exact (hcs l hl).2 t ht
  have hAn : (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r).n = z0.n :=
    n_convAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  generalize convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r = A at hG hAn ⊢
  have hga := garnerAll_spec C (half + half) r hr4 A 0 (by rw [eL, hAn]; exact hz0) (by rw [eL]; exact hG)
  rw [eL] at hga
  rw [hornerAll_spec _ _ _ _ r (by rw [n_garnerAll, eL, hAn]; exact hz0) (by rw [hcnt, eL]; lia) hs r out
    (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add, eL]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv (C u) l) (2 ^ bw.toNat) cnt.toNat) (fun l hl =>
    pev_congr _ _ (fun u hu => hga l hl u (by rw [hcnt] at hu; lia))), hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact pconv_lt_PP _ _ _ _ _ r hr3 hr4 hbits u)]),
    hcnt, hbw, ← hC, ← prod_pev _ _ _ _ _ hX hY hcy0, Nat.mod_eq_of_lt hW]

public theorem ntt3Fits_spec {na nb r k b : Nat} (h : ntt3Fits na nb r k b = true) :
    3 ≤ r ∧ r ≤ 4 ∧ 4 ≤ k ∧ k ≤ 32 ∧ 0 < b ∧ b ≤ 124 ∧
      nttCount na b + nttCount nb b ≤ 3 * 2 ^ (k - 2) + 1 ∧ 2 * b + clog2 (nttCount nb b) + 1 ≤ 62 * r := by
  simp only [ntt3Fits, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  have : nttPrimes = 4 := rfl
  lia

public theorem nttMul3_core (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (bits : UInt64) (bw : USize) (k : Nat) (half : USize) (hL h1) (r : Nat) (L3 : USize)
    (z0 : BigNat) (cnt : USize) (out : BigNat) (cx cy : Nat)
    (hk4 : 4 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1)) (hL3 : L3.toNat = 3 * 2 ^ (k - 2))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcxy : cx + cy ≤ 3 * 2 ^ (k - 2) + 1) (hcx : cx ≤ 3 * 2 ^ (k - 2)) (hcy : cy ≤ 3 * 2 ^ (k - 2))
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy)
    (hr3 : 3 ≤ r) (hr4 : r ≤ 4) (hz0 : r * L3.toNat ≤ z0.n)
    (hbits : 2 * bits.toNat + clog2 cy + 1 ≤ 62 * r)
    (hcnt : cnt.toNat = cx + cy - 1) (hcy0 : 0 < cy)
    (hX : x.valFrom xo.toNat nx.toNat < 2 ^ (bits.toNat * cx))
    (hY : y.valFrom yo.toNat ny.toNat < 2 ^ (bits.toNat * cy))
    (hs : bw.toNat * cnt.toNat < USize.size) (hout : out.val = 0)
    (hW : x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat < 2 ^ (64 * out.n)) :
    (hornerAll (garnerAll (convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 z0 r)
      L3 r 0) L3 cnt bw out r).val =
        x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat := by
  have hL0 : 0 < L3.toNat := by rw [hL3]; have := Nat.two_pow_pos (k - 2); lia
  have hcs := fun i (hi : i < r) => convPrime3_spec i (by lia) x xo nx hx y yo ny hy sq bits bw
    k half hL h1 cx cy hk4 hk hhalf hb0 hb hbw hcxy hcx hcy hX hY hsq
  have hcd := convAll3_digit x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 hL0
    (fun i hi => by rw [hL3]; exact (hcs i hi).1) r z0 (Nat.le_refl _) hz0
  generalize hC : (fun t => pconv (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx)
    (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy) cy t) = C
  have hblk : ∀ l < r, ∀ t < L3.toNat,
      (convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 z0 r).digit (l * L3.toNat + t) =
      (convPrime3 l x xo nx hx y yo ny hy sq bits bw k half hL h1).digit t := by
    intro l hl t ht
    have hlr : (l + 1) * L3.toNat ≤ r * L3.toNat := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at hlr
    rw [hcd, Nat.sub_self, Nat.zero_mul, ite_eq_left (by lia),
      Nat.mul_comm l, Nat.mul_add_div hL0, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  have hG : GarnerInv C L3.toNat r (convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 z0 r) 0 := by
    refine ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun l _ hl t ht => ?_⟩
    rw [hblk l hl t ht, ← hC]
    exact (hcs l hl).2 t (by rw [← hL3]; exact ht)
  have hAn : (convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 z0 r).n = z0.n :=
    n_convAll3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  generalize convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3 z0 r = A at hG hAn ⊢
  have hga := garnerAll_spec C L3 r hr4 A 0 (by rw [hAn]; exact hz0) hG
  rw [hornerAll_spec _ _ _ _ r (by rw [n_garnerAll, hAn]; exact hz0) (by rw [hcnt, hL3]; lia) hs r out
    (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv (C u) l) (2 ^ bw.toNat) cnt.toNat) (fun l hl =>
    pev_congr _ _ (fun u hu => hga l hl u (by rw [hcnt] at hu; rw [hL3]; lia))), hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact pconv_lt_PP _ _ _ _ _ r hr3 hr4 hbits u)]),
    hcnt, hbw, ← hC, ← prod_pev _ _ _ _ _ hX hY hcy0, Nat.mod_eq_of_lt hW]

public theorem nttMul3_spec (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (r k b : Nat) (res : BigNat) (hnx : 0 < nx.toNat) (hny : 0 < ny.toNat)
    (hsq : sq = true → nx = ny ∧ x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat)
    (h : nttMul3 x xo nx hx y yo ny hy sq r k b = some res) :
    res.n = nx.toNat + ny.toNat ∧
      res.val = x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat := by
  unfold nttMul3 at h
  split at h
  · rename_i hf
    injection h with h
    subst h
    obtain ⟨hr3, hr4, hk4, hk32, hb0, hb124, hcnt, hbits⟩ := ntt3Fits_spec hf.1
    have hm16 := maxBytes_mul16
    have hxy8 := hf.2.2
    obtain ⟨cx1, cx2, cx3⟩ := nttCount_spec nx.toNat b hb0
    obtain ⟨cy1, cy2, cy3⟩ := nttCount_spec ny.toNat b hb0
    have cx0 := cx3 hnx
    have cy0 := cy3 hny
    generalize hcx : nttCount nx.toNat b = cx at *
    generalize hcy : nttCount ny.toNat b = cy at *
    have hcxs : cx < USize.size := by
      have : cx ≤ cx * b := Nat.le_mul_of_pos_right _ hb0
      lia
    have hcys : cy < USize.size := by
      have : cy ≤ cy * b := Nat.le_mul_of_pos_right _ hb0
      lia
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have hk2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : 2 ^ k = 2 ^ (k - 2) * 2 * 2 := by rw [← Nat.pow_succ, ← Nat.pow_succ]; congr 1; lia
      lia
    have hkr : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ (by lia)
    have hkm := (nttBufFits_iff k r hk32 hr4).mp hf.2.1
    have hks : 2 ^ k < USize.size := by lia
    have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) := pow2USize_toNat _ (by lia) (by lia)
    have eL3 : (3 * pow2USize (k - 2)).toNat = 3 * 2 ^ (k - 2) := by
      rw [USize.toNat_mul, pow2USize_toNat _ (by lia) (by lia),
        show (3 : USize).toNat = 3 from usize_lit_toNat 3 (by decide)]
      exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; lia)
    have ebits : b.toUInt64.toNat = b := by
      show (UInt64.ofNat b).toNat = b
      exact UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 18446744073709551616 := rfl; lia)
    have ebw : (USize.ofNat b).toNat = b := USize.toNat_ofNat_of_lt' (by lia)
    have hX := val_lt_of_count x xo.toNat nx.toNat b hb0
    have hY := val_lt_of_count y yo.toNat ny.toNat b hb0
    rw [hcx] at hX; rw [hcy] at hY
    have hnn : (nx + ny).toNat = nx.toNat + ny.toNat := toNat_add_of_lt_size (by lia)
    refine ⟨by rw [n_hornerAll, n_zeros, hnn], ?_⟩
    apply nttMul3_core (cx := cx) (cy := cy)
    · lia
    · lia
    · exact ehalf
    · exact eL3
    · rw [ebits]; exact hb0
    · rw [ebits]; exact hb124
    · rw [ebw, ebits]
    · lia
    · lia
    · lia
    · intro hs
      obtain ⟨e1, e2⟩ := hsq hs
      subst e1
      exact ⟨e2, by rw [← hcx, ← hcy]⟩
    · exact hr3
    · exact hr4
    · rw [n_zeros, eL3, pow2MulUSize_toNat k r hk32 hr4 (by lia), hk2,
        Nat.mul_comm (4 * 2 ^ (k - 2)) r]
      exact Nat.mul_le_mul_left r (by lia)
    · rw [ebits]; exact hbits
    · exact USize.toNat_ofNat_of_lt' (by lia)
    · exact cy0
    · rw [ebits]; exact hX
    · rw [ebits]; exact hY
    · rw [ebw, USize.toNat_ofNat_of_lt' (by lia)]
      have : b * (cx + cy - 1) ≤ cx * b + cy * b := by
        rw [Nat.mul_sub, Nat.mul_add]; rw [Nat.mul_comm b cx, Nat.mul_comm b cy]; lia
      lia
    · simp [BigNat.val, BigNat.valUpTo_zeros]
    · rw [n_zeros, hnn, Nat.mul_add, Nat.pow_add]
      exact Nat.mul_lt_mul'' (x.valFrom_lt _ _) (y.valFrom_lt _ _)
  · contradiction

public theorem nttMul_spec (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (res : BigNat) (hnx : 0 < nx.toNat) (hny : 0 < ny.toNat)
    (hsq : sq = true → nx = ny ∧ x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat)
    (h : nttMul x xo nx hx y yo ny hy sq = some res) :
    res.n = nx.toNat + ny.toNat ∧
      res.val = x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat := by
  unfold nttMul at h
  generalize hP : nttParams nx.toNat ny.toNat = P at h
  obtain ⟨r, k, b, tr⟩ := P
  dsimp only at h
  cases tr with
  | true => exact nttMul3_spec x xo nx hx y yo ny hy sq r k b res hnx hny hsq h
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i hf
    injection h with h
    subst h
    obtain ⟨hr3, hr4, hk2, hk32, hb0, hb124, hcnt, hbits⟩ := nttFits_spec hf.1
    have hm16 := maxBytes_mul16
    have hxy8 := hf.2.2
    obtain ⟨cx1, cx2, cx3⟩ := nttCount_spec nx.toNat b hb0
    obtain ⟨cy1, cy2, cy3⟩ := nttCount_spec ny.toNat b hb0
    have cx0 := cx3 hnx
    have cy0 := cy3 hny
    generalize hcx : nttCount nx.toNat b = cx at *
    generalize hcy : nttCount ny.toNat b = cy at *
    have hcxs : cx < USize.size := by
      have : cx ≤ cx * b := Nat.le_mul_of_pos_right _ hb0
      lia
    have hcys : cy < USize.size := by
      have : cy ≤ cy * b := Nat.le_mul_of_pos_right _ hb0
      lia
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have hkr : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ (by lia)
    have hkm := (nttBufFits_iff k r hk32 hr4).mp hf.2.1
    have hks : 2 ^ k < USize.size := by lia
    have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) := pow2USize_toNat _ (by lia) (by lia)
    have eL : (pow2USize (k - 1) + pow2USize (k - 1)).toNat = 2 ^ k := by
      rw [toNat_add_of_lt_size (by lia), ehalf]; lia
    have ebits : b.toUInt64.toNat = b := by
      show (UInt64.ofNat b).toNat = b
      exact UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 18446744073709551616 := rfl; lia)
    have ebw : (USize.ofNat b).toNat = b := USize.toNat_ofNat_of_lt' (by lia)
    have ecx : (USize.ofNat cx).toNat = cx := USize.toNat_ofNat_of_lt' hcxs
    have ecy : (USize.ofNat cy).toNat = cy := USize.toNat_ofNat_of_lt' hcys
    have hX := val_lt_of_count x xo.toNat nx.toNat b hb0
    have hY := val_lt_of_count y yo.toNat ny.toNat b hb0
    rw [hcx] at hX; rw [hcy] at hY
    have hnn : (nx + ny).toNat = nx.toNat + ny.toNat := toNat_add_of_lt_size (by lia)
    refine ⟨by rw [n_hornerAll, n_zeros, hnn], ?_⟩
    apply nttMul_core
    · lia
    · lia
    · exact ehalf
    · rw [ebits]; exact hb0
    · rw [ebits]; exact hb124
    · rw [ebw, ebits]
    · rw [ecx, ecy, ehalf]; lia
    · rw [ecx, ehalf]; lia
    · rw [ecy, ehalf]; lia
    · rw [ecx, ebw]; lia
    · rw [ecy, ebw]; lia
    · intro hs
      obtain ⟨e1, e2⟩ := hsq hs
      refine ⟨e2, ?_⟩
      subst e1
      rw [← hcx, ← hcy]
    · exact hr3
    · exact hr4
    · rw [n_zeros, ehalf, ← hk1, Nat.mul_comm, pow2MulUSize_toNat k r hk32 hr4 (by lia)]
      exact Nat.le_refl _
    · rw [ebits, ecy]; exact hbits
    · rw [ecx, ecy]; exact USize.toNat_ofNat_of_lt' (by lia)
    · rw [ecy]; exact cy0
    · rw [ebits, ecx]; exact hX
    · rw [ebits, ecy]; exact hY
    · rw [ebw, USize.toNat_ofNat_of_lt' (by lia)]
      have : b * (cx + cy - 1) ≤ cx * b + cy * b := by
        rw [Nat.mul_sub, Nat.mul_add]; rw [Nat.mul_comm b cx, Nat.mul_comm b cy]; lia
      lia
    · simp [BigNat.val, BigNat.valUpTo_zeros]
    · rw [n_zeros, hnn, Nat.mul_add, Nat.pow_add]
      exact Nat.mul_lt_mul'' (x.valFrom_lt _ _) (y.valFrom_lt _ _)
  · contradiction

public theorem nttInto_spec (a : BigNat) (ao na : USize) (ha) (b : BigNat) (bo nb : USize) (hb)
    (sq : Bool) (c : BigNat) (co : USize) (hc) (r : {c' : BigNat // c'.n = c.n})
    (h : nttInto a ao na ha b bo nb hb sq c co hc = some r) (hna : 0 < na.toNat) (hnb : 0 < nb.toNat)
    (hsq : sq = true → na = nb ∧ a.valFrom ao.toNat na.toNat = b.valFrom bo.toNat nb.toNat) :
    r.1.valFrom co.toNat (na.toNat + nb.toNat) = a.valFrom ao.toNat na.toNat * b.valFrom bo.toNat nb.toNat ∧
      Frame c r.1 co.toNat (na.toNat + nb.toNat) := by
  unfold nttInto at h
  generalize hm : nttMul a ao na ha b bo nb hb sq = o at h
  rcases o with _ | s
  · simp at h
  · have hs := hm
    dsimp only at h
    split at h
    · rename_i hr
      injection h with h
      subst h
      obtain ⟨hn, hv⟩ := nttMul_spec a ao na ha b bo nb hb sq s hna hnb hsq hs
      have e : (na + nb).toNat = na.toNat + nb.toNat :=
        toNat_add_of_lt_size (by have := c.n_lt_size'; lia)
      have hcw := copyWin_spec c co s 0 (na + nb) (by rw [e]; simpa using hr) (by rw [e]; lia)
      dsimp only
      generalize copyWin c co s 0 (na + nb) _ _ = w at hcw ⊢
      rw [e] at hcw
      refine ⟨?_, hcw.2⟩
      rw [hcw.1, USize.toNat_zero, ← hn, ← BigNat.val_eq_valFrom, hv]
    · contradiction

end Lean.Runtime.Big
