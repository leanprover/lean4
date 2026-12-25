module

public import Verif.Init.Data.Nat.Big.Ntt.Point

/-! The convolution modulo one prime. -/

namespace Lean.Runtime.Big

open BigNat

section
variable {q : Nat} [NeZero q]

public theorem ev_eq_pev (f : Nat → Fin q) (c : Fin q) (n : Nat) : ev f 0 c n = pev f c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev, pev, ih, Nat.zero_add]

public theorem pev_smul (f : Nat → Fin q) (c x : Fin q) (n : Nat) :
    pev (fun t => f t * c) x n = pev f x n * c := by
  induction n with
  | zero => simp only [pev]; grind
  | succ n ih => rw [pev, pev, ih]; grind

public theorem pconv_scale (A B : Nat → Fin q) (c : Fin q) (m t : Nat) :
    pconv (fun u => A u * c) (fun u => B u * c) m t = pconv A B m t * (c * c) := by
  induction m with
  | zero => simp only [pconv]; grind
  | succ m ih =>
    simp only [pconv, ih]
    split <;> grind

public theorem fp_pconv (A B : Nat → Nat) (m t : Nat) :
    fp q (pconv A B m t) = pconv (fun u => fp q (A u)) (fun u => fp q (B u)) m t := by
  induction m with
  | zero => simp only [pconv]; exact fp_zero
  | succ m ih =>
    simp only [pconv]
    rw [fp_add, fp_mul, ih]
    split
    · rfl
    · rw [fp_zero]

public theorem fpow_mul_distrib (a b : Fin q) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp only [fpow_zero]; grind
  | succ n ih => rw [fpow_succ, fpow_succ, fpow_succ, ih]; grind

omit [NeZero q] in
/-- An inverse level at `x < L` only reads the entries below `L`. -/
public theorem ilvlF_congr_lt (zi : Nat → Fin q) (B L : Nat) (hB : 0 < B) (hBL : L % (2 * B) = 0)
    (g g' : Nat → Fin q) (h : ∀ y, y < L → g y = g' y) (x : Nat) (hx : x < L) :
    ilvlF zi (2 * B) g x = ilvlF zi (2 * B) g' x := by
  simp only [ilvlF, show 2 * B / 2 = B by lia]
  have hq := Nat.div_add_mod x (2 * B)
  have hr := Nat.mod_lt x (show 0 < 2 * B by lia)
  have hblk : x / (2 * B) * (2 * B) + 2 * B ≤ L := by
    obtain ⟨N, hN⟩ : ∃ N, L = N * (2 * B) := ⟨L / (2 * B), by
      have := Nat.div_add_mod L (2 * B); rw [hBL] at this; lia⟩
    have : x / (2 * B) < N := by
      rw [Nat.div_lt_iff_lt_mul (by lia)]; lia
    have := Nat.mul_le_mul_right (2 * B) (show x / (2 * B) + 1 ≤ N by lia)
    rw [Nat.add_mul] at this; lia
  split
  · rw [h x hx, h (x + B) (by lia)]
  · rw [h x hx, h (x - B) (by lia)]

omit [NeZero q] in
public theorem invF_congr_lt (zi : Nat → Fin q) (L : Nat) : ∀ (e : Nat), L % 2 ^ e = 0 →
    ∀ (g g' : Nat → Fin q), (∀ y, y < L → g y = g' y) → ∀ x, x < L → invF zi e g x = invF zi e g' x := by
  intro e
  induction e with
  | zero => intro _ g g' h x hx; exact h x hx
  | succ e ih =>
    intro hL g g' h x hx
    have hL' : L % 2 ^ e = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by lia))
      (Nat.dvd_of_mod_eq_zero hL))
    simp only [invF]
    rw [Nat.pow_succ, Nat.mul_comm] at hL ⊢
    exact ilvlF_congr_lt zi (2 ^ e) L (Nat.two_pow_pos e) hL _ _ (ih hL' g g' h) x hx

/-- The split is the first level of the transform on the padded coefficients. -/
public theorem splitS_eq_lvlF (z : Nat → Fin q) (hz : z 0 = 1) (A : Nat → Fin q) (half cnt : Nat)
    (hA : ∀ u, cnt ≤ u → A u = 0) (_hc : cnt ≤ 2 * half) (y : Nat) (hy : y < 2 * half) :
    splitS A half cnt y = lvlF z (2 * half) A y := by
  simp only [splitS, lvlF, show 2 * half / 2 = half by lia, Nat.mod_eq_of_lt hy,
    Nat.div_eq_of_lt hy, hz]
  split
  · by_cases h1 : y < cnt <;> by_cases h2 : y + half < cnt <;> simp only [h1, h2, ite_true, ite_false] <;>
      (try rw [hA y (by lia)]) <;> (try rw [hA (y + half) (by lia)]) <;> grind
  · by_cases h1 : y - half < cnt <;> by_cases h2 : y < cnt <;> simp only [h1, h2, ite_true, ite_false] <;>
      (try rw [hA y (by lia)]) <;> (try rw [hA (y - half) (by lia)]) <;> grind

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.mv_of_fp (x : UInt64) (c : Fin p.toNat) (h : fp p.toNat x.toNat = c * fp p.toNat (2 ^ 64)) :
    mv p pinv x.toNat = c := by
  simp only [mv]; rw [h, Lean.Grind.Semiring.mul_assoc, hP.r_rinv]; grind

public theorem NttPrime.mont_one (r2 : UInt64) (hr2 : r2.toNat < p.toNat) :
    (red p (mont p pinv 1 r2)).toNat < p.toNat ∧
      mv p pinv (red p (mont p pinv 1 r2)).toNat = mv p pinv r2.toNat * rinv p pinv := by
  have hb : (1 : UInt64).toNat * r2.toNat < 2 ^ 64 * p.toNat := by simp; have := hP.lt; lia
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hb), ?_⟩
  simp only [mv]; rw [hP.fp_redp, hP.mv_mont _ _ hb]; simp only [mv]
  rw [show (1 : UInt64).toNat = 1 by rfl, fp_one]; grind

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem prime_fin (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat] :
    mv (nttP i) (nttPinv i) (nttR2 i).toNat = fp (nttP i).toNat (2 ^ 64) ∧
    (nttR2 i).toNat < (nttP i).toNat ∧
    mv (nttP i) (nttPinv i) (nttW i).toNat ^ (2 ^ 31) = -1 ∧
    mv (nttP i) (nttPinv i) (nttW i).toNat * mv (nttP i) (nttPinv i) (nttWi i).toNat = 1 := by
  have hC := nttConsts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  refine ⟨hP.mv_of_fp _ _ ?_, ?_, ?_, ?_⟩
  · rw [hC.r2, fp_mod, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl, fp_mul]
  · rw [hC.r2]; exact Nat.mod_lt _ (by have := hP.pos; lia)
  · rw [← (hP.sqrN_spec _ hC.w_lt 31).2]
    apply hP.mv_of_fp
    have h := hC.w_order
    have : fp (nttP i).toNat ((sqrN (nttP i) (nttPinv i) (nttW i) 31).toNat + 2 ^ 64) = 0 := by
      rw [← fp_mod, h]; exact fp_zero
    rw [fp_add] at this
    grind
  · simp only [mv]
    have h := hC.w_inv
    have : fp (nttP i).toNat ((nttW i).toNat * (nttWi i).toNat) = fp (nttP i).toNat (2 ^ 64) * fp (nttP i).toNat (2 ^ 64) := by
      rw [← fp_mod, h, fp_mod, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl, fp_mul]
    rw [fp_mul] at this
    have e : fp (nttP i).toNat (nttW i).toNat * rinv (nttP i) (nttPinv i) *
        (fp (nttP i).toNat (nttWi i).toNat * rinv (nttP i) (nttPinv i)) =
        (fp (nttP i).toNat (nttW i).toNat * fp (nttP i).toNat (nttWi i).toNat) *
          (rinv (nttP i) (nttPinv i) * rinv (nttP i) (nttPinv i)) := by grind
    rw [e, this]
    have e2 : fp (nttP i).toNat (2 ^ 64) * fp (nttP i).toNat (2 ^ 64) *
        (rinv (nttP i) (nttPinv i) * rinv (nttP i) (nttPinv i)) =
        (fp (nttP i).toNat (2 ^ 64) * rinv (nttP i) (nttPinv i)) *
          (fp (nttP i).toNat (2 ^ 64) * rinv (nttP i) (nttPinv i)) := by grind
    rw [e2, hr]; grind

/-- The inverse of `2^k` modulo `p_i`. -/
public theorem linv_spec (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat] (k : Nat) (hk : k ≤ 32) :
    (nttP i - ((nttP i - 1) >>> k.toUInt64)).toNat < (nttP i).toNat ∧
      fp (nttP i).toNat 2 ^ k * fp (nttP i).toNat (nttP i - ((nttP i - 1) >>> k.toUInt64)).toNat = 1 := by
  have hC := nttConsts i hi
  have hP := hC.prime
  have hp := hP.pos
  have hlt := hP.lt
  have hd := hC.dvd
  have hb := hC.big
  have e1 : (nttP i - 1).toNat = (nttP i).toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  have ek : (k.toUInt64).toNat = k := by
    rw [Nat.toUInt64_eq]; exact UInt64.toNat_ofNat_of_lt' (by
      have : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (by decide); exact this)
  have e2 : ((nttP i - 1) >>> k.toUInt64).toNat = ((nttP i).toNat - 1) / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, e1, ek, Nat.mod_eq_of_lt (by lia), Nat.shiftRight_eq_div_pow]
  have hdk : ((nttP i).toNat - 1) / 2 ^ k * 2 ^ k = (nttP i).toNat - 1 := by
    apply Nat.div_mul_cancel
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero hd)
  have hpos : 1 ≤ ((nttP i).toNat - 1) / 2 ^ k := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    lia
  have hle : ((nttP i).toNat - 1) / 2 ^ k ≤ (nttP i).toNat := Nat.le_trans (Nat.div_le_self _ _) (by lia)
  have e3 : (nttP i - ((nttP i - 1) >>> k.toUInt64)).toNat = (nttP i).toNat - ((nttP i).toNat - 1) / 2 ^ k := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2]; exact hle)), e2]
  refine ⟨by rw [e3]; lia, ?_⟩
  rw [e3, ← fp_pow, ← fp_mul]
  have : 2 ^ k * ((nttP i).toNat - ((nttP i).toNat - 1) / 2 ^ k) + 0 =
      1 + (2 ^ k - 1) * (nttP i).toNat := by
    have h1 := Nat.mul_sub (2 ^ k) (nttP i).toNat (((nttP i).toNat - 1) / 2 ^ k)
    have h2 : 2 ^ k * (((nttP i).toNat - 1) / 2 ^ k) = (nttP i).toNat - 1 := by rw [Nat.mul_comm]; exact hdk
    have h3 : (2 ^ k - 1) * (nttP i).toNat = 2 ^ k * (nttP i).toNat - (nttP i).toNat := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h4 : (nttP i).toNat ≤ 2 ^ k * (nttP i).toNat := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h5 : 2 ^ k * (((nttP i).toNat - 1) / 2 ^ k) ≤ 2 ^ k * (nttP i).toNat := Nat.mul_le_mul_left _ hle
    lia
  rw [← Nat.add_zero (2 ^ k * _), this, fp_add_mul_self, fp_one]

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

/-- The coefficient `u < c` of `b` bits of `X`. -/
@[expose] public def coefN (X b c : Nat) (u : Nat) : Nat := if u < c then X / 2 ^ (b * u) % 2 ^ b else 0

public theorem cfv_eq {p pinv : UInt64} [NeZero p.toNat] (X b c u : Nat) :
    cfv p pinv X b c u = fp p.toNat (coefN X b c u) * rinv p pinv := by
  simp only [cfv, coefN, mv]; split
  · rfl
  · rw [fp_zero]; grind

public theorem fp_two {q : Nat} [NeZero q] : fp q 2 = 2 := by
  rw [show (2 : Nat) = 1 + 1 by rfl, fp_add, fp_one]; grind

/-- The forward transform of the split computes the evaluations of the coefficients. -/
public theorem fwd_split_ev {q : Nat} [NeZero q] (z : Nat → Fin q) (k : Nat) (hk : 1 ≤ k)
    (hz : TwOK z (2 ^ (k - 1))) (A : Nat → Fin q) (cnt : Nat) (hA : ∀ u, cnt ≤ u → A u = 0)
    (hc : cnt ≤ 2 ^ k) (l : Nat) (hl : l < 2 ^ k) :
    fwdF z (k - 1) (splitS A (2 ^ (k - 1)) cnt) l = pev A (kap z l) cnt := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  have hT := evInv_top z (2 * 2 ^ (k - 1)) A
  rw [show 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) by rw [Nat.pow_succ]; lia] at hT
  have hE := evInv_lvlF z (2 ^ (k - 1)) hz A A (k - 1) (by
    rw [show 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) by rw [Nat.pow_succ]; lia]; exact hT)
  rw [show 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) by rw [Nat.pow_succ]; lia] at hE
  have hE' : EvInv z (2 * 2 ^ (k - 1)) A (splitS A (2 ^ (k - 1)) cnt) (2 ^ (k - 1)) := by
    intro l' hl'
    rw [← hE l' hl']
    apply ev_congr
    intro t ht
    have hsz := Nat.two_pow_pos (k - 1)
    have : l' / 2 ^ (k - 1) * 2 ^ (k - 1) + t < 2 * 2 ^ (k - 1) := by
      have h1 : l' / 2 ^ (k - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul hsz]; lia
      have : l' / 2 ^ (k - 1) * 2 ^ (k - 1) ≤ 1 * 2 ^ (k - 1) := Nat.mul_le_mul_right _ (by lia)
      lia
    rw [splitS_eq_lvlF z hz.1 A _ cnt hA (by lia) _ this]
  rw [fwdF_ev z _ hz A (k - 1) _ hE' l (by lia), ev_eq_pev]
  rw [show 2 * 2 ^ (k - 1) = cnt + (2 * 2 ^ (k - 1) - cnt) by lia, pev_zero_tail A _ cnt _ hA]

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

/-- The twiddles of the transform of length `2^k` modulo `p_i`, and their inverses. -/
public theorem convTw_spec (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat] (k : Nat) (hk2 : 2 ≤ k)
    (hk : k ≤ 32) :
    TwOK (Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l)))) (2 ^ (k - 1)) ∧
    ∀ j, Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l))) j * Tf (fun l => mv (nttP i) (nttPinv i)
        (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)).toNat ^ (2 ^ (k - 2 - l))) j = 1 := by
  have hC := nttConsts i hi
  have hP := hC.prime
  obtain ⟨-, -, hw31, hwwi⟩ := prime_fin i hi
  have hwL := hP.sqrN_spec (nttW i) hC.w_lt (32 - k)
  have hwLi := hP.sqrN_spec (nttWi i) hC.wi_lt (32 - k)
  refine ⟨?_, Tf_mul_inv _ _ fun l => ?_⟩
  · apply Tf_twOK _ (k - 1)
    · rw [hwL.2, ← fpow_mul, ← fpow_mul,
        show 2 ^ (32 - k) * (2 ^ (k - 2 - 0) * 2) = 2 ^ 31 by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; lia, hw31]
    · intro l hl
      rw [← fpow_mul, show 2 ^ (k - 2 - (l + 1)) * 2 = 2 ^ (k - 2 - l) by
        rw [← Nat.pow_succ]; congr 1; lia]
  · rw [← fpow_mul_distrib, hwL.2, hwLi.2, ← fpow_mul_distrib, hwwi, Lean.Grind.Semiring.one_pow,
      Lean.Grind.Semiring.one_pow]

/--
The constant of the pointwise products modulo `p_i`: it is below `p_i`, and it cancels the
Montgomery factors of the two operands and the factor `2^k` of the inverse transform.
-/
public theorem convScale_spec (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat] (k : Nat)
    (hk : k ≤ 32) :
    (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
      (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
        (nttR2 i) (nttR2 i))) (nttR2 i))) (nttR2 i))) (nttP i - (nttP i - 1) >>> k.toUInt64))).toNat <
      (nttP i).toNat ∧
    ∀ C : Fin (nttP i).toNat,
      2 ^ k * (C * (rinv (nttP i) (nttPinv i) * rinv (nttP i) (nttPinv i)) *
        (rinv (nttP i) (nttPinv i) * mv (nttP i) (nttPinv i)
          (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
            (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
              (nttR2 i) (nttR2 i))) (nttR2 i))) (nttR2 i))) (nttP i - (nttP i - 1) >>> k.toUInt64))).toNat)) =
        C := by
  have hC := nttConsts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  obtain ⟨hmr2, hr2, -, -⟩ := prime_fin i hi
  have hlinv := linv_spec i hi k hk
  rw [fp_two] at hlinv
  have m3 := hP.mulR _ _ hr2 hr2
  have m4 := hP.mulR _ _ m3.1 hr2
  have m5 := hP.mulR _ _ m4.1 hr2
  have mK := hP.mulR _ _ m5.1 hlinv.1
  rw [m5.2, m4.2, m3.2, hmr2] at mK
  refine ⟨mK.1, fun C => ?_⟩
  rw [mK.2]
  simp only [mv]
  have h2 := hlinv.2
  generalize fp (nttP i).toNat (nttP i - (nttP i - 1) >>> k.toUInt64).toNat = li at h2 ⊢
  generalize fp (nttP i).toNat (2 ^ 64) = R at hr ⊢
  generalize rinv (nttP i) (nttPinv i) = ri at hr ⊢
  generalize (2 : Fin (nttP i).toNat) ^ k = E at h2 ⊢
  grind

public theorem pconv_cfv {p pinv : UInt64} [NeZero p.toNat] (X Y b cx cy m t : Nat) :
    pconv (cfv p pinv X b cx) (cfv p pinv Y b cy) m t =
      fp p.toNat (pconv (coefN X b cx) (coefN Y b cy) m t) * (rinv p pinv * rinv p pinv) := by
  rw [show cfv p pinv X b cx = fun u => fp p.toNat (coefN X b cx u) * rinv p pinv from
      funext fun u => cfv_eq _ _ _ u,
    show cfv p pinv Y b cy = fun u => fp p.toNat (coefN Y b cy u) * rinv p pinv from
      funext fun u => cfv_eq _ _ _ u, pconv_scale, ← fp_pconv]

/--
The forward transform of a scaled linear convolution is the scaled product of the evaluations.
-/
public theorem fwdF_pconv_mul {q : Nat} [NeZero q] (z : Nat → Fin q) (k : Nat) (hk : 1 ≤ k)
    (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy : Nat) (hA : ∀ u, cx ≤ u → A u = 0)
    (hc : cx + cy ≤ 2 ^ k + 1) (c d : Fin q) (l : Nat) (hl : l < 2 ^ k) :
    fwdF z k (fun t => pconv A B cy t * (c * d)) l =
      pev A (kap z l) cx * pev B (kap z l) cy * c * d := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  have hT := evInv_top z (2 * 2 ^ (k - 1)) (fun t => pconv A B cy t * (c * d))
  rw [← hk2] at hT
  rw [fwdF_ev z (2 ^ (k - 1)) hz _ k _ (by rw [← hk2]; exact hT) l (by lia), ev_eq_pev, pev_smul,
    ← hk2, ← pev_pconv _ _ _ cx _ hA cy hc]
  grind

/-- The inverse transform of the products of the evaluations is the scaled linear convolution. -/
public theorem invF_pconv {q : Nat} [NeZero q] (z zi : Nat → Fin q) (hzi : ∀ j, z j * zi j = 1)
    (k : Nat) (hk : 1 ≤ k) (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy : Nat)
    (hA : ∀ u, cx ≤ u → A u = 0) (hc : cx + cy ≤ 2 ^ k + 1) (c d : Fin q) (t : Nat)
    (ht : t < 2 ^ k) :
    invF zi k (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d) t =
      2 ^ k * (pconv A B cy t * (c * d)) := by
  rw [invF_congr_lt zi (2 ^ k) k (by simp) _ (fwdF z k (fun t => pconv A B cy t * (c * d)))
    (fun l hl => (fwdF_pconv_mul z k hk hz A B cx cy hA hc c d l hl).symm) t ht,
    invF_fwdF z zi hzi k _ t]

/--
`convPrime` computes the inverse transform of the products of the evaluations of the two
coefficient functions, scaled by the constant of `convScale_spec`.
-/
public theorem convPrime_sem (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat]
    (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy) (sq : Bool) (bits : UInt64)
    (bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat) (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy) :
    (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).n = 2 * half.toNat ∧
    Sem (nttP i).toNat (2 * (nttP i).toNat) (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1)
      (invF (Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)).toNat ^
        (2 ^ (k - 2 - l)))) k (fun j =>
        pev (cfv (nttP i) (nttPinv i) (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
          (kap (Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
            (2 ^ (k - 2 - l)))) j) cx.toNat *
        pev (cfv (nttP i) (nttPinv i) (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat)
          (kap (Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
            (2 ^ (k - 2 - l)))) j) cy.toNat *
        rinv (nttP i) (nttPinv i) * mv (nttP i) (nttPinv i)
          (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
            (red (nttP i) (mont (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i)
              (nttR2 i) (nttR2 i))) (nttR2 i))) (nttR2 i))) (nttP i - (nttP i - 1) >>> k.toUInt64))).toNat)) := by
  have hC := nttConsts i hi
  have hP := hC.prime
  have hp60 := hC.big
  have hr := hP.r_rinv
  obtain ⟨hmr2, hr2, -, -⟩ := prime_fin i hi
  have hp := hP.pos
  have hlt := hP.lt
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by lia, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; lia
  -- constants
  have hone := hP.mont_one (nttR2 i) hr2
  rw [hmr2, hr] at hone
  have hwL := hP.sqrN_spec (nttW i) hC.w_lt (32 - k)
  have hwLi := hP.sqrN_spec (nttWi i) hC.wi_lt (32 - k)
  have hh : half.toNat * 8 ≤ maxBytes := by lia
  have htwS := twTable_spec hP _ _ k half hh h1 (k - 1) hhalf hone.1 hone.2 hwL.1
  have htwiS := twTable_spec hP _ _ k half hh h1 (k - 1) hhalf hone.1 hone.2 hwLi.1
  have hK := (convScale_spec i hi k hk).1
  -- twiddles
  obtain ⟨hTw, -⟩ := convTw_spec i hi k hk2 hk
  generalize Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l))) = zT at hTw htwS ⊢
  generalize Tf (fun l => mv (nttP i) (nttPinv i) (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)).toNat ^
      (2 ^ (k - 2 - l))) = zTi at htwiS ⊢
  have e2 : (half + half).toNat = half.toNat + half.toNat := toNat_add_of_lt_size (by have := maxBytes_lt; lia)
  have hz : (half + half).toNat * 8 ≤ maxBytes := by lia
  have hzn : half.toNat + half.toNat ≤ (zeros (half + half) hz).n := by rw [n_zeros, e2]; lia
  -- the forward transforms
  have hfwd : ∀ (z : BigNat) (zo nz : USize) (hzz) (cz : USize), cz.toNat ≤ 2 * half.toNat →
      cz.toNat * bw.toNat < USize.size →
      (fwdTop (nttP i) (nttPinv i) (splitLoop (nttP i) (nttPinv i) z zo nz hzz bits bw cz half
        (zeros (half + half) hz) hzn 0 0) (twTable (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i) 1 (nttR2 i)))
          (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)) k half hh h1) (half >>> 1) (k % 2 == 0)).n = 2 * half.toNat ∧
      Sem (nttP i).toNat (4 * (nttP i).toNat)
        (fwdTop (nttP i) (nttPinv i) (splitLoop (nttP i) (nttPinv i) z zo nz hzz bits bw cz half
          (zeros (half + half) hz) hzn 0 0) (twTable (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i) 1 (nttR2 i)))
            (sqrN (nttP i) (nttPinv i) (nttW i) (32 - k)) k half hh h1) (half >>> 1) (k % 2 == 0))
        (fwdF zT (k - 1) (splitS (cfv (nttP i) (nttPinv i) (z.valFrom zo.toNat nz.toNat) bits.toNat cz.toNat)
          half.toNat cz.toNat)) := by
    intro z zo nz hzz cz hcz hsz
    have hsp := splitLoop_spec hP z zo nz hzz bits bw cz half hb0 hb hp60 hbw (by lia) hsz
      (zeros (half + half) hz) hzn 0 0 (by rw [n_zeros, e2]) (by simp) (by simp)
      ((Sem.zeros _ _ (by lia) _ _).congr fun y _ => by simp [splitS])
      (fun y _ _ => by rw [digit_zeros]; lia)
    refine ⟨by simp only [n_fwdTop, n_splitLoop, n_zeros, e2]; lia, ?_⟩
    refine fwdTop_sem hP _ _ (half >>> 1) _ (fun j hj => (htwS.2 j hj).1) zT
      (fun j hj => (htwS.2 j hj).2 (by rw [← hhalf, ← htwS.1]; exact hj))
      (by simp only [n_splitLoop, n_zeros, e2, htwS.1]; lia) (k - 1) _
      (by rw [show half >>> 1 = half >>> USize.ofNat 1 from rfl, usize_shr_toNat half 1 (by decide), hhalf])
      (by simp only [n_splitLoop, n_zeros, e2]; rw [← hhalf]; simp [← Nat.two_mul])
      hsp
  have hev : ∀ (X cz : Nat), cz ≤ 2 * half.toNat → ∀ l, l < 2 * half.toNat →
      fwdF zT (k - 1) (splitS (cfv (nttP i) (nttPinv i) X bits.toNat cz) half.toNat cz) l =
        pev (cfv (nttP i) (nttPinv i) X bits.toNat cz) (kap zT l) cz := by
    intro X cz hcz l hl
    rw [hhalf]
    exact fwd_split_ev zT k (by lia) hTw _ cz
      (fun u hu => by simp only [cfv, show ¬ u < cz by lia, ite_false]) (by lia) l (by lia)
  -- the inverse transform
  have hfin : ∀ (P : BigNat) (g g' : Nat → Fin (nttP i).toNat), P.n = 2 * half.toNat →
      Sem (nttP i).toNat (2 * (nttP i).toNat) P g → (∀ l, l < 2 * half.toNat → g l = g' l) →
      (invLevels (nttP i) (nttPinv i) P (twTable (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i) 1 (nttR2 i)))
          (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)) k half hh h1) 1 (by simp)).n = 2 * half.toNat ∧
      Sem (nttP i).toNat (2 * (nttP i).toNat)
        (invLevels (nttP i) (nttPinv i) P (twTable (nttP i) (nttPinv i) (red (nttP i) (mont (nttP i) (nttPinv i) 1 (nttR2 i)))
          (sqrN (nttP i) (nttPinv i) (nttWi i) (32 - k)) k half hh h1) 1 (by simp)) (invF zTi k g') := by
    intro P g g' hPn hS hg
    refine ⟨by simp only [n_invLevels]; exact hPn, ?_⟩
    have hI := invLevels_sem hP _ (fun j hj => (htwiS.2 j hj).1) zTi
      (fun j hj => (htwiS.2 j hj).2 (by rw [← hhalf, ← htwiS.1]; exact hj)) P 1 (by simp)
      (by rw [hPn, htwiS.1]; lia) 0 k g (by simp) (by rw [hPn, hL2]) (by lia) hS
    exact hI.congr fun t ht => invF_congr_lt zTi (2 * half.toNat) k (by rw [hL2]; simp) g g' hg t
      (by simp only [n_invLevels] at ht; lia)
  simp only [convPrime]
  cases sq with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hna, hfa⟩ := hfwd x xo nx hx cx hcx hsx
    obtain ⟨hnb, hfb⟩ := hfwd y yo ny hy cy hcy hsy
    have hpm := pointMul_sem hP _ hK _ _ hfb _ (by lia) 0
      (fwdF zT (k - 1) (splitS (cfv (nttP i) (nttPinv i) (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat) half.toNat cx.toNat))
      (hfa.congr fun _ _ => by simp) (fun _ h _ => by simp at h)
    exact hfin _ _ _ (by simp only [n_pointMul]; exact hna) hpm
      (fun l hl => by rw [hev _ _ hcx l hl, hev _ _ hcy l hl])
  | true =>
    obtain ⟨hXY, hc⟩ := hsq rfl
    simp only [ite_true]
    obtain ⟨hna, hfa⟩ := hfwd x xo nx hx cx hcx hsx
    have hps := pointSqr_sem hP _ hK _ 0
      (fwdF zT (k - 1) (splitS (cfv (nttP i) (nttPinv i) (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat) half.toNat cx.toNat)) (hfa.congr fun _ _ => by simp) (fun _ h _ => by simp at h)
    refine hfin _ _ _ (by simp only [n_pointSqr]; exact hna) hps (fun l hl => ?_)
    rw [hev _ _ hcx l hl, ← hXY, ← hc]

public theorem convPrime_spec (i : Nat) (hi : i < 4) [NeZero (nttP i).toNat]
    (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy) (sq : Bool) (bits : UInt64)
    (bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ 32) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hbw : bw.toNat = bits.toNat)
    (hcxy : cx.toNat + cy.toNat ≤ 2 * half.toNat + 1) (hcx : cx.toNat ≤ 2 * half.toNat)
    (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → x.valFrom xo.toNat nx.toNat = y.valFrom yo.toNat ny.toNat ∧ cx = cy) :
    (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).n = 2 * half.toNat ∧
    ∀ t, t < 2 * half.toNat →
      (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit t < 2 * (nttP i).toNat ∧
      fp (nttP i).toNat ((convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit t) =
        fp (nttP i).toNat (pconv (coefN (x.valFrom xo.toNat nx.toNat) bits.toNat cx.toNat)
          (coefN (y.valFrom yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t) := by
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
  rw [invF_pconv zT zTi hzi k (by lia) hTw _ _ cx.toNat cy.toNat
      (fun u hu => by simp only [cfv, show ¬ u < cx.toNat by lia, ite_false]) (by lia) _ _ t (by lia),
    pconv_cfv]
  exact (convScale_spec i hi k hk).2 _

end Lean.Runtime.Big
