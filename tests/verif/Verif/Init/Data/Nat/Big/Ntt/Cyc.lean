module

public import Verif.Init.Data.Nat.Big.Ntt.Mul
import all Init.Data.Nat.Big.Ntt

/-! Products modulo `2^(bits L) - 1` by the cyclic transforms (`nttMulCyc`). -/

namespace Lean.Runtime.Big

open BigNat

section
variable {α : Type} [Lean.Grind.CommSemiring α]

/-- Coefficient `t < L` of the product modulo `x^L - 1`: the linear coefficients `t` and `t + L`. -/
@[expose] public def cycC (A B : Nat → α) (m L t : Nat) : α := pconv A B m t + pconv A B m (t + L)

public theorem pev_split (f : Nat → α) (x : α) (L K : Nat) :
    pev f x (L + K) = pev f x L + x ^ L * pev (fun t => f (L + t)) x K := by
  induction K with
  | zero => simp only [Nat.add_zero, pev]; grind
  | succ K ih =>
    rw [← Nat.add_assoc, pev, ih, pev, Lean.Grind.Semiring.pow_add]
    grind

public theorem pev_cycC (A B : Nat → α) (m L : Nat) (x : α) (hx : x ^ L = 1) :
    pev (cycC A B m L) x L = pev (pconv A B m) x (L + L) := by
  rw [pev_split, hx, show cycC A B m L = fun t => pconv A B m t + pconv A B m (t + L) from rfl,
    pev_add, pev_congr x L (f := fun t => pconv A B m (t + L)) (g := fun t => pconv A B m (L + t))
      (fun t _ => by rw [Nat.add_comm])]
  grind

end

section
variable {q : Nat} [NeZero q]

public theorem cycC_scale (A B : Nat → Fin q) (c : Fin q) (m L t : Nat) :
    cycC (fun u => A u * c) (fun u => B u * c) m L t = cycC A B m L t * (c * c) := by
  simp only [cycC, pconv_scale]; grind

public theorem fp_cycC (A B : Nat → Nat) (m L t : Nat) :
    fp q (cycC A B m L t) = cycC (fun u => fp q (A u)) (fun u => fp q (B u)) m L t := by
  simp only [cycC, fp_add, fp_pconv]

end

public theorem cycC_cfv {p pinv : UInt64} [NeZero p.toNat] (X Y b cx cy m L t : Nat) :
    cycC (cfv p pinv X b cx) (cfv p pinv Y b cy) m L t =
      fp p.toNat (cycC (coefN X b cx) (coefN Y b cy) m L t) * (rinv p pinv * rinv p pinv) := by
  rw [show cfv p pinv X b cx = fun u => fp p.toNat (coefN X b cx u) * rinv p pinv from
      funext fun u => cfv_eq _ _ _ u,
    show cfv p pinv Y b cy = fun u => fp p.toNat (coefN Y b cy u) * rinv p pinv from
      funext fun u => cfv_eq _ _ _ u, cycC_scale, ← fp_cycC]

/-- The inverse transform of the products of the evaluations is the scaled cyclic convolution. -/
public theorem invF_cycC {q : Nat} [NeZero q] (z zi : Nat → Fin q) (hzi : ∀ j, z j * zi j = 1)
    (k : Nat) (hk : 1 ≤ k) (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy L : Nat)
    (hL : L = 2 ^ k) (hA : ∀ u, cx ≤ u → A u = 0) (hcx : cx ≤ L) (hcy : cy ≤ L) (c d : Fin q)
    (t : Nat) (ht : t < L) :
    invF zi k (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d) t =
      2 ^ k * (cycC A B cy L t * (c * d)) := by
  subst hL
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  have hfwd : ∀ l, l < 2 ^ k → pev A (kap z l) cx * pev B (kap z l) cy * c * d =
      fwdF z k (fun t => cycC A B cy (2 ^ k) t * (c * d)) l := by
    intro l hl
    have hroot : kap z l ^ (2 ^ k) = 1 := by
      rw [kap_pow z _ hz k l (by lia), Nat.div_eq_of_lt hl]; simp [kap, hz.1]
    have hT := evInv_top z (2 * 2 ^ (k - 1)) (fun t => cycC A B cy (2 ^ k) t * (c * d))
    rw [← hk2] at hT
    rw [fwdF_ev z (2 ^ (k - 1)) hz _ k _ (by rw [← hk2]; exact hT) l (by lia), ev_eq_pev, pev_smul,
      ← hk2, pev_cycC _ _ _ _ _ hroot, ← pev_pconv _ _ _ cx _ hA cy (by lia)]
    grind
  rw [invF_congr_lt zi (2 ^ k) k (by simp) _ _ hfwd t ht, invF_fwdF z zi hzi k _ t]

public theorem convPrimeCyc_spec (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat]
    (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy) (sq : Bool) (bits : UInt64)
    (bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat)
    (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy) :
    (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).n = 2 * half.toNat ∧
    ∀ t, t < 2 * half.toNat →
      (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit t < 2 * (nttP i).toNat ∧
      fp (nttP i).toNat ((convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit t) =
        fp (nttP i).toNat (cycC (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
          (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t) := by
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  obtain ⟨hn, hS⟩ := convPrime_sem i hi x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 hk2 hk hhalf
    hb0 hb hbw hcx hcy hsx hsy hsq
  obtain ⟨hTw, hzi⟩ := convTw_spec i hi k hk2 hk
  refine ⟨hn, fun t ht => ⟨(hS t (by lia)).1, ?_⟩⟩
  rw [(hS t (by lia)).2]
  generalize Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l))) = zT at hTw hzi ⊢
  generalize Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l))) = zTi at hzi ⊢
  rw [invF_cycC zT zTi hzi k (by lia) hTw _ _ cx.toNat cy.toNat _ hL2
      (fun u hu => by simp only [cfv, show ¬ u < cx.toNat by lia, ite_false]) hcx hcy _ _ t ht,
    cycC_cfv]
  exact (convScale_spec i hi k hk).2 _

public theorem pev_lt_mul (f : Nat → Nat) (x M : Nat) (hx : 2 ≤ x) (hf : ∀ u, f u < M) :
    ∀ n, pev f x n < M * x ^ n := by
  intro n
  induction n with
  | zero => have := hf 0; simp only [pev, Nat.pow_zero, Nat.mul_one]; lia
  | succ n ih =>
    have h2 : f n * x ^ n ≤ M * x ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt (hf n))
    have h3 : M * x ^ n * 2 ≤ M * x ^ n * x := Nat.mul_le_mul_left _ hx
    rw [pev, Nat.pow_succ, ← Nat.mul_assoc]
    lia

public theorem pconv_coefN_lt (X Y b cx cy k : Nat) (hcy : cy ≤ 2 ^ k) (t : Nat) :
    pconv (coefN X b cx) (coefN Y b cy) cy t < 2 ^ (2 * b + k) := by
  have h1 := pconv_le (coefN X b cx) (coefN Y b cy) (2 ^ b - 1) (coefN_le X b cx) (coefN_le Y b cy) cy t
  have hb := Nat.two_pow_pos b
  have h2 : (2 ^ b - 1) * (2 ^ b - 1) < 2 ^ b * 2 ^ b :=
    Nat.mul_lt_mul_of_lt_of_le (by lia) (by lia) hb
  have e : 2 ^ (2 * b + k) = 2 ^ k * (2 ^ b * 2 ^ b) := by
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm]; congr 1; lia
  rw [e]
  rcases Nat.eq_zero_or_pos cy with h0 | h0
  · subst h0; simp only [Nat.zero_mul] at h1
    have : 0 < 2 ^ k * (2 ^ b * 2 ^ b) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.mul_pos hb hb)
    lia
  · calc pconv (coefN X b cx) (coefN Y b cy) cy t ≤ cy * ((2 ^ b - 1) * (2 ^ b - 1)) := h1
      _ ≤ 2 ^ k * ((2 ^ b - 1) * (2 ^ b - 1)) := Nat.mul_le_mul_right _ hcy
      _ < 2 ^ k * (2 ^ b * 2 ^ b) := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos k)

public theorem cycC_coefN_lt (X Y b cx cy k L : Nat) (hcy : cy ≤ 2 ^ k) (t : Nat) :
    cycC (coefN X b cx) (coefN Y b cy) cy L t < 2 ^ (2 * b + k + 1) := by
  have h1 := pconv_coefN_lt X Y b cx cy k hcy t
  have h2 := pconv_coefN_lt X Y b cx cy k hcy (t + L)
  rw [Nat.pow_succ]; simp only [cycC]; lia

/-- `2^m ≡ 1` modulo `2^m - 1`. -/
public theorem mod_two_pow_fold (A B m : Nat) :
    (A + 2 ^ m * B) % (2 ^ m - 1) = (A + B) % (2 ^ m - 1) := by
  obtain ⟨W, hW⟩ : ∃ W, 2 ^ m = W + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); lia⟩
  rw [hW, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul,
    show A + (W * B + B) = (A + B) + W * B by lia, Nat.add_mul_mod_self_left]

public theorem nttMulCyc_core (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (bits : UInt64) (bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (z0 : BigNat) (out : BigNat)
    (hk2 : 2 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat) (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy)
    (hr3 : 3 ≤ r) (hr4 : r ≤ 4) (hz0 : r * (2 * half.toNat) ≤ z0.n)
    (hbits : 2 * bits.toNat + k + 2 ≤ 62 * r)
    (hX : x.valFrom xo.toNat nx.toNat < 2 ^ (bits.toNat * cx.toNat))
    (hY : y.valFrom yo.toNat ny.toNat < 2 ^ (bits.toNat * cy.toNat))
    (hs : bw.toNat * (2 * half.toNat) < USize.size) (hout : out.val = 0)
    (hW : bits.toNat * 2 ^ k + 2 * bits.toNat + k + 1 ≤ 64 * out.n) :
    (hornerAll (garnerAll (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r z0 r)
      (half + half) r 0) (half + half) (half + half) bw out r).val % (2 ^ (bits.toNat * 2 ^ k) - 1) =
        x.valFrom xo.toNat nx.toNat * y.valFrom yo.toNat ny.toNat % (2 ^ (bits.toNat * 2 ^ k) - 1) := by
  have hsz := z0.n_lt_size'
  have eL : (half + half).toNat = 2 * half.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; lia)]; lia
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  have hL0 : 0 < 2 * half.toNat := by lia
  have hcs := fun i (hi : i < r) => convPrimeCyc_spec i (by lia) x xo nx hx y yo ny hy sq bits bw cx cy
    k half hL h1 hk2 hk hhalf hb0 hb hbw hcx hcy hsx hsy hsq
  have hcd := convAll_digit x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r
    (fun i hi => (hcs i hi).1) r z0 (Nat.le_refl _) hz0
  have hCb : ∀ t, cycC (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
      (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t <
        2 ^ (2 * bits.toNat + k + 1) :=
    fun t => cycC_coefN_lt _ _ _ _ _ k _ (Nat.le_trans hcy (Nat.le_of_eq hL2)) t
  generalize hC : (fun t => cycC (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
    (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t) = C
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
  have hPP : 2 ^ (2 * bits.toNat + k + 1) ≤ nttPP r := by
    have := nttPP_bound r hr3 hr4
    have : 2 ^ (2 * bits.toNat + k + 1) ≤ 2 ^ (62 * r - 1) := Nat.pow_le_pow_right (by decide) (by lia)
    lia
  rw [hornerAll_spec _ _ _ _ r (by rw [n_garnerAll, eL, hAn]; exact hz0) (Nat.le_refl _)
    (by rw [eL]; exact hs) r out (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add, eL]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv (C u) l) (2 ^ bw.toNat) (2 * half.toNat)) (fun l hl =>
    pev_congr _ _ (fun u hu => hga l hl u hu)), hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact Nat.lt_of_lt_of_le (hCb u) hPP)])]
  have hbnd := pev_lt_mul C (2 ^ bw.toNat) (2 ^ (2 * bits.toNat + k + 1))
    (by rw [hbw]; exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hb0))
    (fun u => by rw [← hC]; exact hCb u) (2 * half.toNat)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hbnd (by
    rw [hbw, ← Nat.pow_mul, ← Nat.pow_add, hL2]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm bits.toNat]; lia)))]
  -- the product as the linear convolution of length 2L
  have hA0 : ∀ t, cx.toNat ≤ t → coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat t = 0 :=
    fun t ht => by simp only [coefN]; rw [ite_eq_right (by lia)]
  rw [← coefN_pev _ _ _ hX, ← coefN_pev _ _ _ hY,
    pev_pconv _ _ _ cx.toNat (2 * half.toNat + 2 * half.toNat) hA0 cy.toNat (by lia), pev_split, ← hC, hbw]
  rw [show (fun t => cycC (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
      (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t) =
      fun t => pconv (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
        (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t +
      pconv (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
        (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (t + 2 * half.toNat) from rfl,
    pev_add, ← Nat.pow_mul, hL2, mod_two_pow_fold]
  congr 2
  exact pev_congr _ _ (fun t _ => by rw [Nat.add_comm])

public theorem nttCycFits_spec {r k bits : Nat} (h : nttCycFits r k bits = true) :
    3 ≤ r ∧ r ≤ 4 ∧ 6 ≤ k ∧ k ≤ 32 ∧ 0 < bits ∧ bits ≤ 124 ∧ 2 * bits + k + 2 ≤ 62 * r := by
  simp only [nttCycFits, Bool.and_eq_true, decide_eq_true_eq] at h
  have : nttPrimes = 4 := rfl
  lia

/-- The modulus of a cyclic product is `2^(64 N) - 1` with `N = bits 2^k / 64`. -/
public theorem nttCycFits_dvd {r k bits : Nat} (h : nttCycFits r k bits = true) :
    bits * 2 ^ k = 64 * (bits * 2 ^ k / 64) := by
  have hk := (nttCycFits_spec h).2.2.1
  have e : bits * 2 ^ k = 64 * (bits * 2 ^ (k - 6)) := by
    rw [show k = (k - 6) + 6 by lia, Nat.pow_add]
    simp only [Nat.add_sub_cancel]
    rw [show (2 : Nat) ^ 6 = 64 by rfl]; grind
  rw [e, Nat.mul_div_cancel_left _ (by decide)]

public theorem nttCycPrimesFor_fits (k bits : Nat) (h : nttCycPrimesFor k bits ≠ 0) :
    nttCycFits (nttCycPrimesFor k bits) k bits = true := by
  unfold nttCycPrimesFor at h ⊢
  split
  · assumption
  · rename_i h3
    simp only [h3, Bool.false_eq_true, ite_false] at h
    split
    · assumption
    · simp_all

public theorem nttCycSearch_fits (s : UInt64) (k : Nat) (best : Nat × Nat × Nat) (cost : UInt64)
    (hb : best.1 ≠ 0 → nttCycFits best.1 best.2.1 best.2.2 = true) :
    (nttCycSearch s k best cost).1 ≠ 0 →
      nttCycFits (nttCycSearch s k best cost).1 (nttCycSearch s k best cost).2.1
        (nttCycSearch s k best cost).2.2 = true := by
  fun_induction nttCycSearch s k best cost with
  | case1 k best cost hk L b bits r c hc ih =>
    exact ih (fun h => nttCycPrimesFor_fits k bits (by simpa using h))
  | case2 k best cost hk L b bits r c hc ih => exact ih hb
  | case3 k best cost hk => exact hb

public theorem nttCycParams_spec (n : Nat) : (nttCycParams n).1 ≠ 0 →
    nttCycFits (nttCycParams n).1 (nttCycParams n).2.1 (nttCycParams n).2.2 = true :=
  nttCycSearch_fits (64 * n.toUInt64) 6 (0, 0, 0) 0 (fun h => absurd rfl h)

/-- The cyclic product is congruent to the product modulo `2^(bits 2^k) - 1`. -/
public theorem nttMulCyc_spec (x y : BigNat) (r k bits : Nat) (c : BigNat)
    (h : nttMulCyc x y r k bits = some c) :
    c.IsNorm ∧ c.val % (2 ^ (bits * 2 ^ k) - 1) = x.val * y.val % (2 ^ (bits * 2 ^ k) - 1) := by
  unfold nttMulCyc at h
  dsimp only at h
  split at h
  · rename_i hf
    injection h with h
    subst h
    obtain ⟨hfit, hx0, hy0, hcxL, hcyL, hkm, hwm⟩ := hf
    have hdvd := nttCycFits_dvd hfit
    obtain ⟨hr3, hr4, hk6, hk32, hb0, hb124, hbits⟩ := nttCycFits_spec hfit
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hcxL hcyL
    replace hkm := (nttBufFits_iff k r hk32 hr4).mp hkm
    replace hwm := (cycWordsFit_iff k bits hk32 hb124).mp hwm
    refine ⟨BigNat.isNorm_normalize _, ?_⟩
    rw [BigNat.val_normalize]
    have hm16 := maxBytes_mul16
    have hmb := maxBytes_lt
    have hX0 : x.valFrom (0 : USize).toNat x.usize.toNat < 2 ^ (bits * nttCount x.n bits) := by
      rw [USize.toNat_zero, x.usize_toNat]; exact val_lt_of_count x 0 x.n bits hb0
    have hY0 : y.valFrom (0 : USize).toNat y.usize.toNat < 2 ^ (bits * nttCount y.n bits) := by
      rw [USize.toNat_zero, y.usize_toNat]; exact val_lt_of_count y 0 y.n bits hb0
    have e1 : x.val = x.valFrom (0 : USize).toNat x.usize.toNat := by
      rw [USize.toNat_zero, x.usize_toNat, BigNat.val_eq_valFrom]
    have e2 : y.val = y.valFrom (0 : USize).toNat y.usize.toNat := by
      rw [USize.toNat_zero, y.usize_toNat, BigNat.val_eq_valFrom]
    rw [e1, e2]
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have hk3 : 2 ^ k * 3 * 16 ≤ 2 ^ k * r * 16 := Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ hr3)
    have hkb : bits * 2 ^ k ≤ 124 * 2 ^ k := Nat.mul_le_mul_right _ hb124
    have hcxb : (nttCount x.n bits) * bits ≤ 2 ^ k * 124 := Nat.mul_le_mul hcxL hb124
    have hcyb : (nttCount y.n bits) * bits ≤ 2 ^ k * 124 := Nat.mul_le_mul hcyL hb124
    have hks : 2 ^ k < USize.size := by lia
    have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) := pow2USize_toNat _ (by lia) (by lia)
    have ebits : bits.toUInt64.toNat = bits := by
      show (UInt64.ofNat bits).toNat = bits
      exact UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 18446744073709551616 := rfl; lia)
    have ebw : (USize.ofNat bits).toNat = bits := USize.toNat_ofNat_of_lt' (by lia)
    have hcxs : (nttCount x.n bits) < USize.size := by
      have : (nttCount x.n bits) ≤ (nttCount x.n bits) * bits := Nat.le_mul_of_pos_right _ hb0
      lia
    have hcys : (nttCount y.n bits) < USize.size := by
      have : (nttCount y.n bits) ≤ (nttCount y.n bits) * bits := Nat.le_mul_of_pos_right _ hb0
      lia
    have ecx : (USize.ofNat (nttCount x.n bits)).toNat = (nttCount x.n bits) := USize.toNat_ofNat_of_lt' hcxs
    have ecy : (USize.ofNat (nttCount y.n bits)).toNat = (nttCount y.n bits) := USize.toNat_ofNat_of_lt' hcys
    have ecw := cycWords_toNat k bits hk32 hb124
    have hw : (cycWords k bits).toNat < USize.size := by lia
    have ecw' : (cycWords k bits).toUSize.toNat = bits * 2 ^ k / 64 + 4 := by
      rw [toNat_toUSize_of_lt' _ hw, ecw]
    have key := nttMulCyc_core x 0 x.usize (by simp [usize_toNat]) y 0 y.usize (by simp [usize_toNat])
      false bits.toUInt64 (USize.ofNat bits) (USize.ofNat (nttCount x.n bits)) (USize.ofNat (nttCount y.n bits)) k
      (pow2USize (k - 1)) (by rw [ehalf]; lia) (by rw [ehalf]; exact Nat.two_pow_pos _) r
      (zeros (pow2MulUSize k r) (by rw [pow2MulUSize_toNat k r hk32 hr4 (by lia)]; lia))
      (zeros (cycWords k bits).toUSize (by rw [ecw']; exact hwm))
      (by lia) hk32 ehalf (by rw [ebits]; exact hb0) (by rw [ebits]; exact hb124) (by rw [ebw, ebits])
      (by rw [ecx, ehalf]; lia) (by rw [ecy, ehalf]; lia) (by rw [ecx, ebw]; lia) (by rw [ecy, ebw]; lia)
      (fun h => by simp at h) hr3 hr4
      (by rw [n_zeros, ehalf, ← hk1, Nat.mul_comm, pow2MulUSize_toNat k r hk32 hr4 (by lia)]; exact Nat.le_refl _)
      (by rw [ebits]; exact hbits) (by rw [ebits, ecx]; exact hX0) (by rw [ebits, ecy]; exact hY0)
      (by rw [ebw, ehalf, ← hk1]; lia) (by simp [BigNat.val, BigNat.valUpTo_zeros])
      (by rw [ebits, n_zeros, ecw']; lia)
    rw [ebits] at key
    exact key
  · contradiction

end Lean.Runtime.Big
