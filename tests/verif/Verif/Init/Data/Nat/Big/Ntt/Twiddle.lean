module

public import Verif.Init.Data.Nat.Big.Ntt.Inv

/-! The twiddle tables. -/

namespace Lean.Runtime.Big

open BigNat

/-- The twiddle of block `j`: the product of the factors `γ l` of the set bits `l` of `j`. -/
@[expose] public def Tf {q : Nat} [NeZero q] (γ : Nat → Fin q) (j : Nat) : Fin q :=
  if _h : j = 0 then 1 else Tf γ (j - 2 ^ j.log2) * γ j.log2
termination_by j
decreasing_by have := Nat.log2_self_le _h; have := Nat.two_pow_pos j.log2; lia

public theorem Tf_zero {q : Nat} [NeZero q] (γ : Nat → Fin q) : Tf γ 0 = 1 := by rw [Tf]; simp

public theorem Tf_add {q : Nat} [NeZero q] (γ : Nat → Fin q) (l j : Nat) (hj : j < 2 ^ l) :
    Tf γ (2 ^ l + j) = Tf γ j * γ l := by
  have hl : (2 ^ l + j).log2 = l := by
    rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos l; lia), Nat.pow_succ]; lia
  rw [Tf]; simp only [show 2 ^ l + j ≠ 0 by have := Nat.two_pow_pos l; lia, dite_false, hl,
    Nat.add_sub_cancel_left]

/-- Any `j > 0` is `2^l + j'` with `j' < 2^l`. -/
public theorem split_log2 (j : Nat) (hj : j ≠ 0) : ∃ l j', j = 2 ^ l + j' ∧ j' < 2 ^ l := by
  refine ⟨j.log2, j - 2 ^ j.log2, by have := Nat.log2_self_le hj; lia, ?_⟩
  have := Nat.lt_log2_self (n := j); rw [Nat.pow_succ] at this; lia

public theorem Tf_mul_inv {q : Nat} [NeZero q] (γ γi : Nat → Fin q) (h : ∀ l, γ l * γi l = 1) (j : Nat) :
    Tf γ j * Tf γi j = 1 := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
  by_cases hj : j = 0
  · subst hj; rw [Tf_zero, Tf_zero]; grind
  obtain ⟨l, j', rfl, hj'⟩ := split_log2 j hj
  rw [Tf_add _ l j' hj', Tf_add _ l j' hj']
  have := ih j' (by have := Nat.two_pow_pos l; lia)
  have := h l
  grind

/-- The twiddles `Tf γ` are a table for blocks below `2^K` if `γ 0 ^ 2 = -1` and `γ (l+1)^2 = γ l`. -/
public theorem Tf_twOK {q : Nat} [NeZero q] (γ : Nat → Fin q) (K : Nat) (h0 : γ 0 ^ 2 = -1)
    (hs : ∀ l, l + 1 < K → γ (l + 1) ^ 2 = γ l) : TwOK (Tf γ) (2 ^ K) := by
  refine ⟨Tf_zero γ, fun j hj => ?_⟩
  induction j using Nat.strongRecOn with
  | _ j ih =>
  by_cases hj0 : j = 0
  · subst hj0; simp only [kap, Nat.zero_mod, Nat.zero_div, ite_true, Tf_zero]; grind
  obtain ⟨l, j', rfl, hj'⟩ := split_log2 j hj0
  have hlK : l < K := by
    have : 2 ^ l < 2 ^ K := by lia
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  rw [Tf_add _ l j' hj']
  rcases l with _ | l
  · have : j' = 0 := by simp at hj'; lia
    subst this
    simp only [kap, Nat.pow_zero, Nat.add_zero, Tf_zero]
    simp only [show 1 % 2 = 1 by rfl, show ¬ (1 = 0) by lia, ite_false, show 1 / 2 = 0 by rfl, Tf_zero]
    rw [show (1 : Fin q) * γ 0 = γ 0 by grind, h0]
  · have hj2 : (2 ^ (l + 1) + j') / 2 = 2 ^ l + j' / 2 := by rw [Nat.pow_succ]; lia
    have hm2 : (2 ^ (l + 1) + j') % 2 = j' % 2 := by rw [Nat.pow_succ]; lia
    have hjl : j' / 2 < 2 ^ l := by rw [Nat.pow_succ] at hj'; lia
    have ihj := ih j' (by have := Nat.two_pow_pos (l + 1); lia) (by lia)
    have hsq := hs l (by lia)
    simp only [kap] at ihj ⊢
    rw [hj2, hm2, Tf_add _ l _ hjl]
    have e : (Tf γ j' * γ (l + 1)) ^ 2 = Tf γ j' ^ 2 * γ (l + 1) ^ 2 := by grind
    rw [e, ihj, hsq]
    split <;> grind

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.mont_lt_p (a b : UInt64) (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    a.toNat * b.toNat < 2 ^ 64 * p.toNat := by
  have := hP.lt
  have : a.toNat * b.toNat ≤ a.toNat * p.toNat := Nat.mul_le_mul_left _ (by lia)
  have : a.toNat * p.toNat < 2 ^ 64 * p.toNat := Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
  lia

/-- Montgomery multiplication of reduced residues, reduced. -/
public theorem NttPrime.mulR (a b : UInt64) (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    (red p (mont p pinv a b)).toNat < p.toNat ∧
      mv p pinv (red p (mont p pinv a b)).toNat = mv p pinv a.toNat * mv p pinv b.toNat := by
  have hab := hP.mont_lt_p a b ha hb
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hab), ?_⟩
  simp only [mv] at *
  rw [hP.fp_redp, hP.mv_mont _ _ hab]; simp only [mv]; grind

public theorem NttPrime.sqrN_spec (x : UInt64) (hx : x.toNat < p.toNat) (e : Nat) :
    (sqrN p pinv x e).toNat < p.toNat ∧ mv p pinv (sqrN p pinv x e).toNat = mv p pinv x.toNat ^ (2 ^ e) := by
  induction e generalizing x with
  | zero => exact ⟨hx, by simp [sqrN]; grind⟩
  | succ e ih =>
    have h := hP.mulR x x hx hx
    obtain ⟨h1, h2⟩ := ih _ h.1
    refine ⟨h1, ?_⟩
    simp only [sqrN]
    rw [h2, h.2, Nat.pow_succ', fpow_mul, Lean.Grind.Semiring.pow_two]

/-- The twiddle table state: entries below `t.n` are reduced, and the first `s` are `T`. -/
@[expose] public def TSem (p pinv : UInt64) [NeZero p.toNat] (t : BigNat) (s : Nat) (T : Nat → Fin p.toNat) : Prop :=
  ∀ y, y < t.n → t.digit y < p.toNat ∧ (y < s → mv p pinv (t.digit y) = T y)

public theorem twFill_spec (c : UInt64) (hc : c.toNat < p.toNat) (t : BigNat) (s : USize) (hs) (j : USize) :
    ∀ (T : Nat → Fin p.toNat), j.toNat ≤ s.toNat → TSem p pinv t s.toNat T →
    (∀ y, s.toNat ≤ y → y < s.toNat + j.toNat → mv p pinv (t.digit y) = T (y - s.toNat) * mv p pinv c.toNat) →
    TSem p pinv (twFill p pinv c t s hs j) (s.toNat + s.toNat)
      (fun y => if y < s.toNat then T y else T (y - s.toNat) * mv p pinv c.toNat) := by
  fun_induction twFill p pinv c t s hs j with
  | case1 t hs j h hj e ih =>
    intro T hjs hT hdone
    have hg := hT j.toNat (by lia)
    have hm := hP.mulR (t.get j (by lia)) c (by rw [get_toNat]; exact hg.1) hc
    rw [get_toNat, hg.2 hj] at hm
    refine ih T (by have := toNat_succ_of_lt h; lia) (fun y hy => ?_) (fun y hy1 hy2 => ?_)
    · rw [n_set] at hy
      rw [digit_set]
      split
      · exact ⟨hm.1, by lia⟩
      · exact hT y hy
    · rw [toNat_succ_of_lt h] at hy2
      rw [digit_set]
      split
      · next he => rw [hm.2, e] at *; rw [he, e]; simp
      · next he => rw [e] at he; exact hdone y hy1 (by lia)
  | case2 t hs j h =>
    intro T hjs hT hdone
    have hj := not_lt_toNat h
    intro y hy
    refine ⟨(hT y hy).1, fun hy2 => ?_⟩
    dsimp only
    split
    · exact (hT y hy).2 (by lia)
    · exact hdone y (by lia) (by lia)

public theorem twLoop_spec (w : UInt64) (hw : w.toNat < p.toNat) (e : Nat) (t : BigNat) (s : USize) (hs)
    (l : Nat) : ∀ (K : Nat), t.n = 2 ^ K → s.toNat = 2 ^ l → l ≤ K →
    TSem p pinv t s.toNat (Tf (fun l => mv p pinv w.toNat ^ (2 ^ (e - l)))) →
    TSem p pinv (twLoop p pinv w e t s hs l) (2 ^ K) (Tf (fun l => mv p pinv w.toNat ^ (2 ^ (e - l)))) := by
  fun_induction twLoop p pinv w e t s hs l with
  | case1 t s hs l h e2 ih =>
    intro K hK hsl hlK hT
    have hc := hP.sqrN_spec w hw (e - l)
    have hF := twFill_spec hP _ hc.1 t s h 0 _ (by simp) hT (fun y h1 h2 => by simp at h2; lia)
    refine ih K (by simp only [n_twFill]; exact hK) (by rw [e2, hsl, Nat.pow_succ]; lia)
      (by
        have : 2 ^ (l + 1) ≤ 2 ^ K := by rw [Nat.pow_succ, ← hK, ← hsl]; lia
        exact (Nat.pow_le_pow_iff_right (by decide)).mp this)
      (fun y hy => ⟨(hF y hy).1, fun hy2 => ?_⟩)
    rw [e2] at hy2
    rw [(hF y hy).2 hy2, hc.2]
    dsimp only
    split
    · rfl
    · rw [show y = 2 ^ l + (y - s.toNat) by lia, Tf_add _ l _ (by lia),
        show 2 ^ l + (y - s.toNat) - s.toNat = y - s.toNat by lia]
  | case2 t s hs l h =>
    intro K hK hsl hlK hT
    have : s.toNat = 2 ^ K := by
      have : 2 ^ l ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hlK
      rcases Nat.lt_or_ge l K with h' | h'
      · have : 2 ^ (l + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) h'
        rw [Nat.pow_succ] at this; lia
      · rw [hsl, show l = K by lia]
    rw [← this]; exact hT

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem twTable_spec (one wL : UInt64) (k : Nat) (half : USize) (h h1) (K : Nat)
    (hK : half.toNat = 2 ^ K) (hone : one.toNat < p.toNat) (hone' : mv p pinv one.toNat = 1)
    (hw : wL.toNat < p.toNat) :
    (twTable p pinv one wL k half h h1).n = half.toNat ∧
    TSem p pinv (twTable p pinv one wL k half h h1) (2 ^ K)
      (Tf (fun l => mv p pinv wL.toNat ^ (2 ^ (k - 2 - l)))) := by
  refine ⟨by simp [twTable], ?_⟩
  simp only [twTable]
  have h1' : (1 : USize).toNat = 1 := by simp
  refine twLoop_spec hP wL hw (k - 2) _ 1 _ 0 K (by simp [hK]) (by rw [h1']) (Nat.zero_le _) ?_
  intro y hy
  simp only [n_set, n_zeros] at hy
  rw [digit_set, digit_zeros]
  refine ⟨by split; exact hone; have := hP.pos; lia, fun hy1 => ?_⟩
  rw [h1'] at hy1
  have : y = 0 := by lia
  subst this
  simp only [USize.toNat_zero, ite_true, hone', Tf_zero]

end

end Lean.Runtime.Big
