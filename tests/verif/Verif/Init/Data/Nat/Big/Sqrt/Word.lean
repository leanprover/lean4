module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Bits
public import Verif.Init.Data.Nat.Big.Kernel.Slice

/-!
Correctness of the word-level square roots and of Zimmermann's step on numbers that fit in a few
digits.

The facts about `Nat.sqrt` and Zimmermann's step (`karatsuba_sqrt`) are adapted from
François G. Dorais's lean4-mpn (`MPN/Generic/Sqrt.lean`, Apache 2.0).
-/

namespace Lean.Runtime.Big

/-! ## Facts about `Nat.sqrt` -/

/-- `⌊√N⌋` is the `r` with `r² ≤ N < (r + 1)²`. -/
public theorem eq_sqrt {r N : Nat} (h₁ : r * r ≤ N) (h₂ : N < (r + 1) * (r + 1)) :
    r = Nat.sqrt N := by
  have s₁ := Nat.sqrt_le N
  have s₂ := Nat.lt_succ_sqrt N
  rcases Nat.lt_trichotomy r (Nat.sqrt N) with h | h | h
  · have := Nat.mul_self_le_mul_self (show r + 1 ≤ Nat.sqrt N by lia)
    lia
  · exact h
  · have := Nat.mul_self_le_mul_self (show Nat.sqrt N + 1 ≤ r by lia)
    simp only [Nat.succ_eq_add_one] at s₂
    lia

/-- `x ≤ ⌊√N⌋` when `x² ≤ N`. -/
public theorem le_sqrt_of {x N : Nat} (h : x * x ≤ N) : x ≤ Nat.sqrt N := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have := Nat.mul_self_le_mul_self (show Nat.sqrt N + 1 ≤ x from hlt)
  have := Nat.lt_succ_sqrt N
  simp only [Nat.succ_eq_add_one] at this
  lia

/-- The root of a value below `P²` is below `P`. -/
public theorem sqrt_lt_of {N P : Nat} (h : N < P * P) : Nat.sqrt N < P := by
  refine Nat.lt_of_not_le fun hge => ?_
  have := Nat.mul_self_le_mul_self hge
  have := Nat.sqrt_le N
  lia

/-- One step of Newton's iteration stays at or above `s` when `s² ≤ N`, by AM-GM. -/
public theorem le_newton {x s N : Nat} (hx : 0 < x) (hs : s * s ≤ N) :
    s ≤ (x + N / x) / 2 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hN : N < x * (N / x + 1) := Nat.lt_mul_div_succ N hx
  generalize N / x = q at *
  have h2 : x + q + 1 ≤ 2 * s := by lia
  have h3 := Nat.mul_self_le_mul_self h2
  -- `4 x (q + 1) ≤ (x + q + 1)²`, since their difference is a square.
  have h4 : 4 * (x * (q + 1)) ≤ (x + q + 1) * (x + q + 1) := by
    have e : ((x : Int) + q + 1) * ((x : Int) + q + 1) - 4 * ((x : Int) * (q + 1)) =
        ((x : Int) - (q + 1)) * ((x : Int) - (q + 1)) := by grind
    have hsq : 0 ≤ ((x : Int) - (q + 1)) * ((x : Int) - (q + 1)) := by
      rcases Int.le_total 0 ((x : Int) - (q + 1)) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have h : ((4 * (x * (q + 1)) : Nat) : Int) ≤ (((x + q + 1) * (x + q + 1) : Nat) : Int) := by
      push_cast; lia
    exact_mod_cast h
  have : 2 * s * (2 * s) = 4 * (s * s) := by rw [Nat.mul_mul_mul_comm]
  lia

/-- The remainder of the root is at most twice the root. -/
public theorem sqrt_rem_le (N : Nat) : N - Nat.sqrt N * Nat.sqrt N ≤ 2 * Nat.sqrt N := by
  have := Nat.lt_succ_sqrt N
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at this
  lia

/-- Normalizing by `4ᶜ`: `⌊√(a 4ᶜ)⌋ / 2ᶜ = ⌊√a⌋`. -/
public theorem sqrt_mul_four_pow (a c : Nat) :
    Nat.sqrt (a * 2 ^ (2 * c)) / 2 ^ c = Nat.sqrt a := by
  have h₁ := Nat.sqrt_le a
  have h₂ := Nat.lt_succ_sqrt a
  simp only [Nat.succ_eq_add_one] at h₂
  generalize Nat.sqrt a = t at *
  have hP : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [← Nat.pow_add]; congr 1; lia
  have hlo : t * 2 ^ c ≤ Nat.sqrt (a * 2 ^ (2 * c)) := le_sqrt_of (by
    rw [hP]
    have := Nat.mul_le_mul_right (2 ^ c * 2 ^ c) h₁
    calc t * 2 ^ c * (t * 2 ^ c) = t * t * (2 ^ c * 2 ^ c) := by
          rw [Nat.mul_mul_mul_comm]
      _ ≤ a * (2 ^ c * 2 ^ c) := this)
  have hhi : Nat.sqrt (a * 2 ^ (2 * c)) < (t + 1) * 2 ^ c := by
    apply sqrt_lt_of
    rw [hP]
    have := Nat.mul_lt_mul_of_pos_right h₂ (show 0 < 2 ^ c * 2 ^ c from
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    calc a * (2 ^ c * 2 ^ c) < (t + 1) * (t + 1) * (2 ^ c * 2 ^ c) := this
      _ = (t + 1) * 2 ^ c * ((t + 1) * 2 ^ c) := by rw [Nat.mul_mul_mul_comm]
  apply Nat.le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
    have := Nat.two_pow_pos c
    rw [Nat.add_mul, Nat.one_mul] at hhi
    lia
  · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 hlo

/-! ## Zimmermann's step -/

/--
Zimmermann's Karatsuba square root step, as in GMP's `mpn_dc_sqrtrem`: for `N = N' B² + a₁ B + a₀`
with `a₁, a₀ < B` and `B ≤ 2 t`, where `t = ⌊√N'⌋`, the quotient `q` and the remainder `u` of
`(N' - t²) B + a₁` by `2 t` give `s = t B + q` and `U = u B + a₀`; then `q ≤ B`, `⌊√N⌋ < (t + 1) B`,
and `⌊√N⌋` is `s` with the remainder `U - q²` when `q² ≤ U`, and `s - 1` with the remainder
`U + 2 s - 1 - q²` otherwise.
-/
public theorem karatsuba_sqrt {B N' a₁ a₀ t q u : Nat} (ht : t = Nat.sqrt N')
    (ha₁ : a₁ < B) (ha₀ : a₀ < B) (hs : B ≤ 2 * t)
    (hq : q = ((N' - t * t) * B + a₁) / (2 * t)) (hu : u = ((N' - t * t) * B + a₁) % (2 * t)) :
    q ≤ B ∧ Nat.sqrt (N' * B * B + a₁ * B + a₀) < (t + 1) * B ∧
    (q * q ≤ u * B + a₀ →
      Nat.sqrt (N' * B * B + a₁ * B + a₀) = t * B + q ∧
        N' * B * B + a₁ * B + a₀ - (t * B + q) * (t * B + q) = u * B + a₀ - q * q) ∧
    (u * B + a₀ < q * q →
      Nat.sqrt (N' * B * B + a₁ * B + a₀) = t * B + q - 1 ∧
        N' * B * B + a₁ * B + a₀ - (t * B + q - 1) * (t * B + q - 1) =
          u * B + a₀ + (2 * (t * B + q) - 1) - q * q ∧
        1 ≤ q ∧ q * q ≤ u * B + a₀ + (2 * (t * B + q) - 1)) := by
  subst hq hu
  have h₁ := Nat.sqrt_le N'
  have h₂ := Nat.lt_succ_sqrt N'
  simp only [Nat.succ_eq_add_one] at h₂
  rw [← ht] at h₁ h₂
  have hr : N' - t * t ≤ 2 * t := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h₂; lia
  have ht0 : 0 < 2 * t := by lia
  have hdm := Nat.div_add_mod ((N' - t * t) * B + a₁) (2 * t)
  have hu := Nat.mod_lt ((N' - t * t) * B + a₁) ht0
  generalize ((N' - t * t) * B + a₁) / (2 * t) = q at *
  generalize ((N' - t * t) * B + a₁) % (2 * t) = u at *
  generalize hR : N' - t * t = r at *
  have hN' : N' = t * t + r := by lia
  subst hN'
  have hqB : q ≤ B := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := Nat.mul_le_mul_left (2 * t) (show B + 1 ≤ q from hlt)
    have := Nat.mul_le_mul_right B hr
    have := Nat.mul_le_mul_left (2 * t) hs
    rw [Nat.mul_add, Nat.mul_one] at *
    lia
  -- the root is below `(t + 1) B`
  have hlt : Nat.sqrt ((t * t + r) * B * B + a₁ * B + a₀) < (t + 1) * B := by
    apply sqrt_lt_of
    have hr' : r + 1 ≤ 2 * t + 1 := by lia
    have e : (t + 1) * B * ((t + 1) * B) = (t * t + 2 * t + 1) * B * B := by grind
    rw [e]
    have : (t * t + r + 1) * B * B ≤ (t * t + 2 * t + 1) * B * B :=
      Nat.mul_le_mul_right B (Nat.mul_le_mul_right B (by lia))
    have : a₁ * B + a₀ < B * B := by
      have := Nat.mul_le_mul_right B (show a₁ + 1 ≤ B by lia)
      rw [Nat.add_mul, Nat.one_mul] at this
      lia
    have e2 : (t * t + r + 1) * B * B = (t * t + r) * B * B + B * B := by grind
    lia
  refine ⟨hqB, hlt, ?_⟩
  -- `N + q² = s² + U`.
  have key : (t * t + r) * B * B + a₁ * B + a₀ + q * q =
      (t * B + q) * (t * B + q) + (u * B + a₀) := by
    have e : r * B + a₁ = 2 * t * q + u := by lia
    have e' : (r * B + a₁) * B = (2 * t * q + u) * B := by rw [e]
    grind
  have hq2 : q * q ≤ B * B := Nat.mul_self_le_mul_self hqB
  have hBs : B * B ≤ 2 * t * B := Nat.mul_le_mul_right B hs
  have huB : u * B + a₀ < 2 * t * B := by
    have := Nat.mul_le_mul_right B (show u + 1 ≤ 2 * t from hu)
    rw [Nat.add_mul, Nat.one_mul] at this
    lia
  generalize (t * t + r) * B * B + a₁ * B + a₀ = N at *
  constructor
  · intro hle
    refine ⟨(eq_sqrt (by lia) ?_).symm, by lia⟩
    have : (t * B + q + 1) * (t * B + q + 1) =
        (t * B + q) * (t * B + q) + 2 * (t * B) + 2 * q + 1 := by grind
    have : 2 * (t * B) = 2 * t * B := by rw [Nat.mul_assoc]
    lia
  · intro hlt
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hlt
      · exact h
    have e : (t * B + q - 1) * (t * B + q - 1) + 2 * (t * B + q) =
        (t * B + q) * (t * B + q) + 1 := by
      obtain ⟨p, hp⟩ : ∃ p, t * B + q = p + 1 := ⟨t * B + q - 1, by lia⟩
      rw [hp, Nat.add_sub_cancel]
      grind
    have : 2 * (t * B) = 2 * t * B := by rw [Nat.mul_assoc]
    refine ⟨(eq_sqrt (by lia) ?_).symm, by lia, hq1, by lia⟩
    rw [Nat.sub_add_cancel (by lia)]
    lia

/-- The three parts of `N` at `B²` and `B`. -/
public theorem split3 (N B : Nat) : N = N / (B * B) * B * B + N / B % B * B + N % B := by
  have h1 := Nat.div_add_mod N B
  have h2 := Nat.div_add_mod (N / B) B
  rw [Nat.div_div_eq_div_mul] at h2
  generalize N / (B * B) = c at *
  generalize N / B % B = b at *
  generalize N % B = a at *
  generalize N / B = d at *
  subst h2 h1
  grind

/-- The quotient and remainder by `2 t` from those by `t`. -/
public theorem divmod_two_mul (X t : Nat) (ht : 0 < t) :
    X / (2 * t) = X / t / 2 ∧ X % (2 * t) = X % t + X / t % 2 * t := by
  have h1 := Nat.div_add_mod X t
  have h2 := Nat.div_add_mod (X / t) 2
  have h3 := Nat.mod_lt X ht
  have h4 := Nat.mod_lt (X / t) (show 0 < 2 by decide)
  generalize X / t = Q at *
  generalize X % t = R at *
  generalize Q / 2 = q at *
  generalize Q % 2 = b at *
  subst h1
  have e : t * (2 * q + b) + R = (2 * t) * q + (R + b * t) := by grind
  have hlt : R + b * t < 2 * t := by
    have : b * t ≤ 1 * t := Nat.mul_le_mul_right t (by lia)
    lia
  rw [← h2, e, Nat.mul_add_div (by lia), Nat.div_eq_of_lt hlt, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hlt]
  simp

/-! ## Words -/

public theorem toNat_mul_of_lt (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

public theorem toNat_add_of_lt' (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

public theorem toNat_sub_of_le' (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

public theorem toNat_shiftLeft' (a b : UInt64) (hb : b.toNat < 64) :
    (a <<< b).toNat = a.toNat * 2 ^ b.toNat % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]

public theorem toNat_shiftRight' (a b : UInt64) (hb : b.toNat < 64) :
    (a >>> b).toNat = a.toNat / 2 ^ b.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]

/-- `x * x ≤ n` as `isqrtLoop` tests it. -/
public theorem sq_le_iff (n x : UInt64) :
    (x.mulHi x == 0 && x * x ≤ n) = true ↔ x.toNat * x.toNat ≤ n.toNat := by
  have hm := UInt64.toNat_mulHi_mul_add x x
  have hn := n.toNat_lt
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [h.1] at hm
    have := UInt64.le_iff_toNat_le.mp h.2
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at hm
    lia
  · intro h
    have h0 : (x.mulHi x).toNat = 0 := by
      rcases Nat.eq_zero_or_pos (x.mulHi x).toNat with e | e
      · exact e
      · have : 2 ^ 64 ≤ (x.mulHi x).toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ e
        lia
    have h1 : x.mulHi x = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
    simp only [h1, Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]
    apply UInt64.le_iff_toNat_le.mpr
    lia

/-- Newton's iteration from `x ≥ ⌊√n⌋` computes `⌊√n⌋` if `x` leaves room for a carry. -/
public theorem isqrtLoop_spec (n x : UInt64) (hx : Nat.sqrt n.toNat ≤ x.toNat)
    (hb : x.toNat + 2 < 2 ^ 63) : (isqrtLoop n x).toNat = Nat.sqrt n.toNat := by
  fun_induction isqrtLoop n x with
  | case1 x h =>
    exact Nat.le_antisymm (le_sqrt_of ((sq_le_iff n x).mp h)) hx
  | case2 x h ih =>
    have hlt := isqrtLoop_dec h
    have hnot : ¬ x.toNat * x.toNat ≤ n.toNat := fun h' => h ((sq_le_iff n x).mpr h')
    have hx0 : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with e | e
      · rw [e] at hnot; simp at hnot
      · exact e
    -- `n / x ≤ x + 2`, so that `x + n / x` does not overflow
    have hs := Nat.lt_succ_sqrt n.toNat
    simp only [Nat.succ_eq_add_one] at hs
    have hs' : n.toNat < (x.toNat + 1) * (x.toNat + 1) :=
      Nat.lt_of_lt_of_le hs (Nat.mul_self_le_mul_self (by lia))
    have hq : n.toNat / x.toNat ≤ x.toNat + 2 := by
      apply Nat.div_le_of_le_mul
      have : (x.toNat + 1) * (x.toNat + 1) = x.toNat * (x.toNat + 2) + 1 := by grind
      lia
    have hnext : ((x + n / x) >>> 1).toNat = (x.toNat + n.toNat / x.toNat) / 2 := by
      rw [toNat_shiftRight' _ _ (by decide), toNat_add_of_lt' _ _ (by rw [UInt64.toNat_div]; lia),
        UInt64.toNat_div]
      rfl
    apply ih
    · rw [hnext]; exact le_newton hx0 (Nat.sqrt_le _)
    · lia

public theorem sqrt_zero_one (n : Nat) (h : n ≤ 1) : Nat.sqrt n = n := by
  unfold Nat.sqrt; simp [h]

/-- `isqrtWord` computes `Nat.sqrt`. -/
public theorem isqrtWord_spec (n : UInt64) : (isqrtWord n).toNat = Nat.sqrt n.toNat := by
  unfold isqrtWord
  split
  · next h => rw [sqrt_zero_one _ (UInt64.le_iff_toNat_le.mp h)]
  · next h =>
    have h2 : 2 ≤ n.toNat := by have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h); simp at this; lia
    have hn0 : n.toNat ≠ 0 := by lia
    have hL1 : 1 ≤ Nat.log2 n.toNat := (Nat.le_log2 hn0).mpr (by simpa using h2)
    have hL2 : Nat.log2 n.toNat < 64 := (Nat.log2_lt hn0).mpr n.toNat_lt
    have hm : ((n.log2 + 1) >>> 1).toNat = (Nat.log2 n.toNat + 1) / 2 := by
      rw [toNat_shiftRight' _ _ (by decide), toNat_add_of_lt' _ _ (by rw [UInt64.toNat_log2']; simp; lia),
        UInt64.toNat_log2']
      rfl
    generalize hM : (n.log2 + 1) >>> 1 = m at hm
    generalize hk : (Nat.log2 n.toNat + 1) / 2 = k at hm
    have hk1 : 1 ≤ k := by lia
    have hk2 : k ≤ 32 := by lia
    have hp : ((1 : UInt64) <<< m).toNat = 2 ^ k := by
      rw [toNat_shiftLeft' _ _ (by lia), hm]
      simp only [UInt64.toNat_one, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by lia))
    have hpk : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk2
    have hd : (n >>> m).toNat = n.toNat / 2 ^ k := by rw [toNat_shiftRight' _ _ (by lia), hm]
    have hd2 : n.toNat / 2 ^ k ≤ n.toNat / 2 :=
      Nat.div_le_div_left (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk1; simpa using this)
        (by decide)
    have hn := n.toNat_lt
    have hx : ((((1 : UInt64) <<< m) + (n >>> m)) >>> 1).toNat = (2 ^ k + n.toNat / 2 ^ k) / 2 := by
      rw [toNat_shiftRight' _ _ (by decide), toNat_add_of_lt' _ _ (by rw [hp, hd]; lia), hp, hd]
      rfl
    apply isqrtLoop_spec
    · rw [hx]; exact le_newton (Nat.two_pow_pos k) (Nat.sqrt_le _)
    · rw [hx]; lia

/-- The two-word remainder `N - s²` of `sqrtRem2`, for `s² ≤ N`. -/
public theorem sub_sq2_spec (hi lo s : UInt64)
    (hle : s.toNat * s.toNat ≤ hi.toNat * 2 ^ 64 + lo.toNat) :
    (lo - s * s).toNat + (hi - s.mulHi s - (if lo < s * s then 1 else 0)).toNat * 2 ^ 64 =
      hi.toNat * 2 ^ 64 + lo.toNat - s.toNat * s.toNat := by
  have hm := UInt64.toNat_mulHi_mul_add s s
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  generalize s * s = pl at *
  generalize s.mulHi s = ph at *
  have hpl := pl.toNat_lt
  have hph := ph.toNat_lt
  generalize s.toNat * s.toNat = P at *
  split
  · next hb =>
    have hb' := UInt64.lt_iff_toNat_lt.mp hb
    have h1 : (lo - pl).toNat = lo.toNat + 2 ^ 64 - pl.toNat := by
      rw [UInt64.toNat_sub]; lia
    have h2 : (hi - ph - 1).toNat = hi.toNat - ph.toNat - 1 := by
      rw [toNat_sub_of_le' _ _ (by rw [toNat_sub_of_le' _ _ (by lia)]; simp; lia),
        toNat_sub_of_le' _ _ (by lia)]
      simp
    rw [h1, h2]; lia
  · next hb =>
    have hb' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hb)
    have h1 : (lo - pl).toNat = lo.toNat - pl.toNat := toNat_sub_of_le' _ _ hb'
    have h2 : (hi - ph - 0).toNat = hi.toNat - ph.toNat := by
      rw [UInt64.sub_zero, toNat_sub_of_le' _ _ (by lia)]
    rw [h1, h2]; lia

public theorem or_shift32 (r a : UInt64) (ha : a.toNat < 2 ^ 32) :
    ((r <<< 32) ||| a).toNat = r.toNat % 2 ^ 32 * 2 ^ 32 + a.toNat := by
  rw [UInt64.toNat_or, toNat_shiftLeft' _ _ (by decide)]
  simp only [UInt64.reduceToNat]
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rfl, Nat.mul_mod_mul_right,
    ByteArray.or_shift_eq_add _ _ _ ha]

/-- The starting point of Newton's iteration in `sqrtRem2` is at least `⌊√hi⌋`, with room for a
carry. -/
public theorem sqrtRem2_start_spec (hi x : UInt64)
    (hx : x = (if hi ≥ 0x8000000000000000 then (0x80000000 : UInt64) + (hi >>> 33)
      else (0x40000000 : UInt64) + (hi >>> 32))) :
    Nat.sqrt hi.toNat ≤ x.toNat ∧ x.toNat + 2 < 2 ^ 63 := by
  have hhi := hi.toNat_lt
  subst hx
  split
  · rw [toNat_add_of_lt' _ _ (by rw [toNat_shiftRight' _ _ (by decide)]; simp; lia),
      toNat_shiftRight' _ _ (by decide)]
    simp only [UInt64.reduceToNat]
    refine ⟨?_, by lia⟩
    have := le_newton (x := 2 ^ 32) (N := hi.toNat) (by decide) (Nat.sqrt_le _)
    have e : hi.toNat / 8589934592 = hi.toNat / 2 ^ 32 / 2 := by
      rw [Nat.div_div_eq_div_mul]
    lia
  · rw [toNat_add_of_lt' _ _ (by rw [toNat_shiftRight' _ _ (by decide)]; simp; lia),
      toNat_shiftRight' _ _ (by decide)]
    simp only [UInt64.reduceToNat]
    refine ⟨?_, by lia⟩
    have := le_newton (x := 2 ^ 31) (N := hi.toNat) (by decide) (Nat.sqrt_le _)
    lia

/-- The final test of `sqrtRem2`: `q² ≤ u * 2^32 + lo % 2^32`. -/
public theorem sqrtRem2_test_iff (q u lo : UInt64) (hq' : q.toNat < 2 ^ 32) :
    (u >>> 32 != 0 || q * q ≤ (u <<< 32) ||| (lo &&& 0xFFFFFFFF)) = true ↔
      q.toNat * q.toNat ≤ u.toNat * 2 ^ 32 + lo.toNat % 2 ^ 32 := by
  have hqq : (q * q).toNat = q.toNat * q.toNat := toNat_mul_of_lt _ _ (by
    have := Nat.mul_lt_mul'' hq' hq'; simpa using this)
  have hand : (lo &&& 0xFFFFFFFF).toNat = lo.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]
    have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hush := toNat_shiftRight' u 32 (by decide)
  simp only [UInt64.reduceToNat] at hush
  by_cases hbig : 2 ^ 32 ≤ u.toNat
  · have h1 : (u >>> 32 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e; rw [e] at hush; simp at hush; lia
    simp only [h1, Bool.true_or, true_iff]
    have := Nat.mul_lt_mul'' hq' hq'
    have : 2 ^ 32 * 2 ^ 32 ≤ u.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ hbig
    lia
  · have h1 : (u >>> 32 != 0) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UInt64.toNat_inj.mp; rw [hush]; simp; lia
    rw [h1, Bool.false_or, decide_eq_true_iff, UInt64.le_iff_toNat_le, hqq,
      or_shift32 _ _ (by rw [hand]; lia), hand, Nat.mod_eq_of_lt (by lia)]

/-- `sqrtRem2` computes the root and the remainder of a double word with one of its top two bits set. -/
public theorem sqrtRem2_spec (hi lo : UInt64) (h : 2 ^ 62 ≤ hi.toNat) :
    (sqrtRem2 hi lo).1.toNat = Nat.sqrt (hi.toNat * 2 ^ 64 + lo.toNat) ∧
      (sqrtRem2 hi lo).2.1.toNat + (sqrtRem2 hi lo).2.2.toNat * 2 ^ 64 =
        hi.toNat * 2 ^ 64 + lo.toNat -
          Nat.sqrt (hi.toNat * 2 ^ 64 + lo.toNat) * Nat.sqrt (hi.toNat * 2 ^ 64 + lo.toNat) := by
  have hhi := hi.toNat_lt
  have hlo := lo.toNat_lt
  have hsub := sub_sq2_spec hi lo
  generalize hN : hi.toNat * 2 ^ 64 + lo.toNat = N at hsub ⊢
  have hsplit : N =
      hi.toNat * 2 ^ 32 * 2 ^ 32 + lo.toNat / 2 ^ 32 * 2 ^ 32 + lo.toNat % 2 ^ 32 := by
    have := Nat.div_add_mod lo.toNat (2 ^ 32)
    rw [← hN, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc, Nat.mul_comm (lo.toNat / 2 ^ 32), this]
  clear hN
  -- the root `t` of `hi`
  unfold sqrtRem2
  dsimp only
  generalize hX0 : (if hi ≥ 0x8000000000000000 then (0x80000000 : UInt64) + (hi >>> 33)
      else (0x40000000 : UInt64) + (hi >>> 32)) = x0
  obtain ⟨hx1, hx2⟩ := sqrtRem2_start_spec hi x0 hX0.symm
  have ht := isqrtLoop_spec hi x0 hx1 hx2
  clear hX0 hx1 hx2
  generalize isqrtLoop hi x0 = t at ht
  have htl : 2 ^ 31 ≤ t.toNat := by rw [ht]; exact le_sqrt_of (by simpa using h)
  have htu : t.toNat < 2 ^ 32 := by rw [ht]; exact sqrt_lt_of (by simpa using hhi)
  have htt : (t * t).toNat = t.toNat * t.toNat := toNat_mul_of_lt _ _ (by
    have := Nat.mul_lt_mul'' htu htu; simpa using this)
  have hsq := Nat.sqrt_le hi.toNat
  have hrem := sqrt_rem_le hi.toNat
  rw [← ht] at hsq hrem
  have hr : (hi - t * t).toNat = hi.toNat - t.toNat * t.toNat := by
    rw [toNat_sub_of_le' _ _ (by rw [htt]; exact hsq), htt]
  generalize hi - t * t = r at hr
  have hd : (t <<< 1).toNat = 2 * t.toNat := by
    rw [toNat_shiftLeft' _ _ (by decide)]; simp; lia
  generalize t <<< 1 = d at hd
  -- `X = r 2^32 + lo / 2^32 = xh 2^64 + xl`
  have ha1 : (lo >>> 32).toNat = lo.toNat / 2 ^ 32 := toNat_shiftRight' _ _ (by decide)
  have hxl : ((r <<< 32) ||| (lo >>> 32)).toNat = r.toNat % 2 ^ 32 * 2 ^ 32 + lo.toNat / 2 ^ 32 := by
    rw [or_shift32 _ _ (by rw [ha1]; lia), ha1]
  generalize (r <<< 32) ||| (lo >>> 32) = xl at hxl
  have hxh : (r >>> 32).toNat = r.toNat / 2 ^ 32 := toNat_shiftRight' _ _ (by decide)
  have hxhd : (r >>> 32).toNat < d.toNat := by rw [hxh, hd]; lia
  have hX : (r >>> 32).toNat * 2 ^ 64 + xl.toNat =
      (hi.toNat - t.toNat * t.toNat) * 2 ^ 32 + lo.toNat / 2 ^ 32 := by
    rw [hxh, hxl, ← hr]
    have := Nat.div_add_mod r.toNat (2 ^ 32)
    lia
  have hq := UInt64.toNat_divWide (lo := xl) hxhd
  have hu := UInt64.toNat_sub_mul_divWide (lo := xl) hxhd
  rw [hX, hd] at hq hu
  generalize UInt64.divWide (r >>> 32) xl d = q at hq hu
  generalize hU : xl - q * d = u at hu
  -- Zimmermann's step with `B = 2^32`
  obtain ⟨hqB, hlt, k₁, k₂⟩ := karatsuba_sqrt (B := 2 ^ 32) (N' := hi.toNat)
    (a₁ := lo.toNat / 2 ^ 32) (a₀ := lo.toNat % 2 ^ 32) ht (Nat.div_lt_of_lt_mul (by lia))
    (Nat.mod_lt _ (by decide)) (by lia) hq hu
  rw [← hsplit] at hlt k₁ k₂
  -- the root
  have hroot : ∀ s : UInt64, s = (if q == 0x100000000 then (t <<< 32) + 0xFFFFFFFF
      else if u >>> 32 != 0 || q * q ≤ (u <<< 32) ||| (lo &&& 0xFFFFFFFF) then (t <<< 32) + q
      else (t <<< 32) + q - 1) → s.toNat = Nat.sqrt N := by
    intro s hs
    have htB : (t <<< 32).toNat = t.toNat * 2 ^ 32 := by
      rw [toNat_shiftLeft' _ _ (by decide)]; simp; lia
    subst hs
    split
    · next hqe =>
      have hq' : q.toNat = 2 ^ 32 := by simpa using congrArg UInt64.toNat (eq_of_beq hqe)
      rw [toNat_add_of_lt' _ _ (by rw [htB]; simp; lia), htB]
      by_cases hc : q.toNat * q.toNat ≤ u.toNat * 2 ^ 32 + lo.toNat % 2 ^ 32
      · have := (k₁ hc).1; rw [hq'] at this
        exact absurd hlt (by rw [this, Nat.add_mul, Nat.one_mul]; exact Nat.lt_irrefl _)
      · have := (k₂ (Nat.lt_of_not_le hc)).1; rw [hq'] at this
        rw [this, Nat.add_sub_assoc (by decide)]; rfl
    · next hqe =>
      have hq' : q.toNat < 2 ^ 32 := by
        have : q.toNat ≠ 2 ^ 32 := fun e => hqe (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : q.toNat = (0x100000000 : UInt64).toNat)])
        lia
      have hs0 : ((t <<< 32) + q).toNat = t.toNat * 2 ^ 32 + q.toNat :=
        by rw [toNat_add_of_lt' _ _ (by rw [htB]; lia), htB]
      have hu2 : u.toNat < 2 ^ 33 := by rw [hu]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by lia)) (by lia)
      have hcond := sqrtRem2_test_iff q u lo hq'
      split
      · next hc => rw [hs0]; exact ((k₁ (hcond.mp hc)).1).symm
      · next hc =>
        have hc' : ¬ q.toNat * q.toNat ≤ u.toNat * 2 ^ 32 + lo.toNat % 2 ^ 32 :=
          fun h' => hc (hcond.mpr h')
        obtain ⟨e1, -, e3, -⟩ := k₂ (by lia)
        rw [toNat_sub_of_le' _ _ (by rw [hs0]; simp; lia), hs0, e1]
        simp
  generalize hS : (if q == 0x100000000 then (t <<< 32) + 0xFFFFFFFF
      else if u >>> 32 != 0 || q * q ≤ (u <<< 32) ||| (lo &&& 0xFFFFFFFF) then (t <<< 32) + q
      else (t <<< 32) + q - 1) = s
  have hs := hroot s hS.symm
  refine ⟨hs, ?_⟩
  rw [hsub s (by rw [hs]; exact Nat.sqrt_le _), hs]

public theorem toNat_sub_eq (a b : UInt64) :
    (a - b).toNat + b.toNat = a.toNat + (if a < b then 1 else 0) * 2 ^ 64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt64.toNat_sub]
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; lia
  · next h => have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h); lia

public theorem toNat_add_eq (a b : UInt64) :
    (a + b).toNat + (if a + b < a then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have e := UInt64.toNat_add a b
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; lia
  · next h => have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h); lia

public theorem sq3_carry {A0 A1 M0 M1 X1 Y1 P2 Q Q0 Q1 q k j c1 c2 : Nat}
    (ha : A1 * 2 ^ 64 + A0 = Q0) (hm : M1 * 2 ^ 64 + M0 = Q1) (hk : q + k * 2 ^ 64 = Q)
    (hx1 : X1 + c1 * 2 ^ 64 = A1 + M0) (hy1 : Y1 + c2 * 2 ^ 64 = X1 + M0)
    (hj : P2 + j * 2 ^ 64 = M1 + M1 + q + c1 + c2) :
    Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0 = P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0 + (j + k) * 2 ^ 192 := by
  lia

public theorem sub3_borrow {c3 c4 c5 c6 c7 R0 R1 R2 T P2 Y1 A0 D1 B0 B1 N0 N1 N2 : Nat}
    (hb0 : B0 = c5) (hr1 : R1 + B0 = D1 + c4 * 2 ^ 64) (hb1 : B1 = c3 + c4)
    (hr2 : R2 + B1 = T + c7 * 2 ^ 64) (hr0 : R0 + A0 = N0 + c5 * 2 ^ 64)
    (hd1 : D1 + Y1 = N1 + c3 * 2 ^ 64) (hr2a : T + P2 = N2 + c6 * 2 ^ 64) :
    R0 + R1 * 2 ^ 64 + R2 * 2 ^ 128 + (P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0) =
      N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0 + (c6 + c7) * 2 ^ 192 := by
  lia

public theorem sub3_final {R0 R1 R2 P2 Y1 A0 N0 N1 N2 N3 Q Q1 Q0 j k c : Nat}
    (h0 : R0 < 2 ^ 64) (h1 : R1 < 2 ^ 64) (h2 : R2 < 2 ^ 64)
    (P1 : Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0 = P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0 + (j + k) * 2 ^ 192)
    (P2' : R0 + R1 * 2 ^ 64 + R2 * 2 ^ 128 + (P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0) =
      N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0 + c * 2 ^ 192)
    (hle : Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0 ≤ N3 * 2 ^ 192 + N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0)
    (hlt : N3 * 2 ^ 192 + N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0 - (Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0) <
      2 ^ 192) :
    R0 + R1 * 2 ^ 64 + R2 * 2 ^ 128 =
      N3 * 2 ^ 192 + N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0 - (Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0) := by
  lia

public theorem sub_sq4_spec (n3 n2 n1 n0 s1 s0 : UInt64)
    (hle : (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) ≤
      n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat)
    (hlt : n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat -
      (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) < 2 ^ 192) :
    let a0 := s0 * s0
    let a1 := s0.mulHi s0
    let m0 := s0 * s1
    let m1 := s0.mulHi s1
    let x1 := a1 + m0
    let y1 := x1 + m0
    let p2 := m1 + m1 + s1 * s1 + (if x1 < a1 then 1 else 0) + (if y1 < x1 then 1 else 0)
    let d1 := n1 - y1
    let b0 : UInt64 := if n0 < a0 then 1 else 0
    let b1 : UInt64 := (if n1 < y1 then 1 else 0) + (if d1 < b0 then 1 else 0)
    (n0 - a0).toNat + (d1 - b0).toNat * 2 ^ 64 + (n2 - p2 - b1).toNat * 2 ^ 128 =
      n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat -
        (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) := by
  intro a0 a1 m0 m1 x1 y1 p2 d1 b0 b1
  have ha : a1.toNat * 2 ^ 64 + a0.toNat = s0.toNat * s0.toNat := UInt64.toNat_mulHi_mul_add s0 s0
  have hm : m1.toNat * 2 ^ 64 + m0.toNat = s0.toNat * s1.toNat := UInt64.toNat_mulHi_mul_add s0 s1
  have hx1 : x1.toNat + (if x1 < a1 then 1 else 0) * 2 ^ 64 = a1.toNat + m0.toNat :=
    toNat_add_eq a1 m0
  have hy1 : y1.toNat + (if y1 < x1 then 1 else 0) * 2 ^ 64 = x1.toNat + m0.toNat :=
    toNat_add_eq x1 m0
  have hr0 := toNat_sub_eq n0 a0
  have hd1 : d1.toNat + y1.toNat = n1.toNat + (if n1 < y1 then 1 else 0) * 2 ^ 64 :=
    toNat_sub_eq n1 y1
  have hr1 := toNat_sub_eq d1 b0
  have hr2a := toNat_sub_eq n2 p2
  have hr2 := toNat_sub_eq (n2 - p2) b1
  have hss : ∃ k, (s1 * s1).toNat + k * 2 ^ 64 = s1.toNat * s1.toNat :=
    ⟨s1.toNat * s1.toNat / 2 ^ 64, by rw [UInt64.toNat_mul]; lia⟩
  obtain ⟨k, hk⟩ := hss
  have hp2 : ∃ j, p2.toNat + j * 2 ^ 64 = m1.toNat + m1.toNat + (s1 * s1).toNat +
      (if x1 < a1 then 1 else 0) + (if y1 < x1 then 1 else 0) := by
    refine ⟨(m1.toNat + m1.toNat + (s1 * s1).toNat + (if x1 < a1 then 1 else 0) +
      (if y1 < x1 then 1 else 0)) / 2 ^ 64, ?_⟩
    simp only [p2, UInt64.toNat_add, toNat_ite_01]
    have := Nat.div_add_mod (m1.toNat + m1.toNat + (s1 * s1).toNat + (if x1 < a1 then 1 else 0) +
      (if y1 < x1 then 1 else 0)) (2 ^ 64)
    split <;> split <;> simp only [Nat.mod_add_mod] <;> lia
  obtain ⟨j, hj⟩ := hp2
  have hb0 : b0.toNat = if n0 < a0 then 1 else 0 := toNat_ite_01 _
  have hb1 : b1.toNat = (if n1 < y1 then 1 else 0) + (if d1 < b0 then 1 else 0) := by
    simp only [b1]; rw [UInt64.toNat_add, toNat_ite_01, toNat_ite_01]
    split <;> split <;> rfl
  have hS : (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) =
      s1.toNat * s1.toNat * 2 ^ 128 + s0.toNat * s1.toNat * 2 * 2 ^ 64 + s0.toNat * s0.toNat := by
    simp only [Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm s0.toNat (s1.toNat * 2 ^ 64)]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    lia
  rw [hS] at hle hlt ⊢
  clear_value b1 b0 d1 p2 y1 x1 m1 m0 a1 a0
  have i1 : (if x1 < a1 then 1 else 0) ≤ 1 := by split <;> decide
  have i2 : (if y1 < x1 then 1 else 0) ≤ 1 := by split <;> decide
  have i3 : (if n1 < y1 then 1 else 0) ≤ 1 := by split <;> decide
  have i4 : (if d1 < b0 then 1 else 0) ≤ 1 := by split <;> decide
  have i5 : (if n0 < a0 then 1 else 0) ≤ 1 := by split <;> decide
  generalize (if x1 < a1 then 1 else 0) = c1 at *
  generalize (if y1 < x1 then 1 else 0) = c2 at *
  generalize (if n1 < y1 then 1 else 0) = c3 at *
  generalize (if d1 < b0 then 1 else 0) = c4 at *
  generalize (if n0 < a0 then 1 else 0) = c5 at *
  generalize (if n2 < p2 then 1 else 0) = c6 at *
  generalize (if n2 - p2 < b1 then 1 else 0) = c7 at *
  have := (n0 - a0).toNat_lt; have := (d1 - b0).toNat_lt; have := (n2 - p2 - b1).toNat_lt
  have := (n2 - p2).toNat_lt; have := p2.toNat_lt; have := y1.toNat_lt; have := a0.toNat_lt
  have := d1.toNat_lt; have := b0.toNat_lt; have := b1.toNat_lt
  generalize (n0 - a0).toNat = R0 at *
  generalize (d1 - b0).toNat = R1 at *
  generalize (n2 - p2 - b1).toNat = R2 at *
  generalize (n2 - p2).toNat = T at *
  generalize p2.toNat = P2 at *
  generalize y1.toNat = Y1 at *
  generalize x1.toNat = X1 at *
  generalize a0.toNat = A0 at *
  generalize a1.toNat = A1 at *
  generalize m0.toNat = M0 at *
  generalize m1.toNat = M1 at *
  generalize d1.toNat = D1 at *
  generalize b0.toNat = B0 at *
  generalize b1.toNat = B1 at *
  generalize n0.toNat = N0 at *
  generalize n1.toNat = N1 at *
  generalize n2.toNat = N2 at *
  generalize n3.toNat = N3 at *
  generalize (s1 * s1).toNat = q at *
  generalize s0.toNat * s0.toNat = Q0 at *
  generalize s0.toNat * s1.toNat = Q1 at *
  generalize s1.toNat * s1.toNat = Q at *
  have P1 : Q * 2 ^ 128 + Q1 * 2 * 2 ^ 64 + Q0 =
      P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0 + (j + k) * 2 ^ 192 := by
    exact sq3_carry ha hm hk hx1 hy1 hj
  have P2' : R0 + R1 * 2 ^ 64 + R2 * 2 ^ 128 + (P2 * 2 ^ 128 + Y1 * 2 ^ 64 + A0) =
      N2 * 2 ^ 128 + N1 * 2 ^ 64 + N0 + (c6 + c7) * 2 ^ 192 := by
    exact sub3_borrow hb0 hr1 hb1 hr2 hr0 hd1 hr2a
  exact sub3_final (by assumption) (by assumption) (by assumption) P1 P2' hle hlt

public theorem subSq4_spec (n3 n2 n1 n0 s1 s0 : UInt64)
    (hle : (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) ≤
      n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat)
    (hlt : n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat -
      (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) < 2 ^ 192) :
    (subSq4 n2 n1 n0 s1 s0).2.2.toNat + (subSq4 n2 n1 n0 s1 s0).2.1.toNat * 2 ^ 64 +
        (subSq4 n2 n1 n0 s1 s0).1.toNat * 2 ^ 128 =
      n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat -
        (s1.toNat * 2 ^ 64 + s0.toNat) * (s1.toNat * 2 ^ 64 + s0.toNat) :=
  sub_sq4_spec n3 n2 n1 n0 s1 s0 hle hlt

public theorem or_shift63 (q1 q0 : UInt64) (h : q1 ≤ 1) :
    ((q1 <<< 63) ||| (q0 >>> 1)).toNat = q1.toNat * 2 ^ 63 + q0.toNat / 2 := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.toNat_one] at h1
  have hq0 := q0.toNat_lt
  have hs : (q1 <<< 63).toNat = q1.toNat * 2 ^ 63 := by
    rw [toNat_shiftLeft' _ _ (by decide)]; simp only [UInt64.reduceToNat]
    exact Nat.mod_eq_of_lt (by lia)
  have hr : (q0 >>> 1).toNat = q0.toNat / 2 := by
    rw [toNat_shiftRight' _ _ (by decide)]; rfl
  rw [UInt64.toNat_or, hs, hr, ByteArray.or_shift_eq_add _ _ _ (by lia)]

public theorem and1_eq_one (x : UInt64) : (x &&& 1 == 1) = true ↔ x.toNat % 2 = 1 := by
  have : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
  constructor
  · intro h; rw [← this, eq_of_beq h]; rfl
  · intro h; simp only [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [this, h]; rfl

/-- The quotient test of `sqrtRem4`: `q² ≤ u * 2^64 + n0` for `u = uhi * 2^64 + ulo`. -/
public theorem sq_test_iff (q ulo n0 : UInt64) (uhi : UInt64) (hu : uhi.toNat ≤ 1) :
    (uhi != 0 || q.mulHi q < ulo || (q.mulHi q == ulo && q * q ≤ n0)) = true ↔
      q.toNat * q.toNat ≤ (uhi.toNat * 2 ^ 64 + ulo.toNat) * 2 ^ 64 + n0.toNat := by
  have hm := UInt64.toNat_mulHi_mul_add q q
  have hq := q.toNat_lt
  have hl := (q * q).toNat_lt
  have hh := (q.mulHi q).toNat_lt
  have hqq : q.toNat * q.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hq hq
  have hn := n0.toNat_lt
  have hul := ulo.toNat_lt
  generalize q.toNat * q.toNat = Q at *
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero]
  generalize (q.mulHi q).toNat = H at *
  generalize (q * q).toNat = L at *
  generalize ulo.toNat = U at *
  generalize n0.toNat = M at *
  generalize uhi.toNat = V at *
  constructor
  · rintro ((h | h) | ⟨h1, h2⟩)
    · have : V = 1 := by lia
      subst this; lia
    · have : H + 1 ≤ U := h
      have : (H + 1) * 2 ^ 64 ≤ U * 2 ^ 64 := Nat.mul_le_mul_right _ this
      lia
    · subst h1; lia
  · intro h
    by_cases hV : V = 0
    · subst hV
      by_cases hc : H < U
      · exact Or.inl (Or.inr hc)
      · right
        have : U ≤ H := by lia
        rcases Nat.lt_or_eq_of_le this with h' | h'
        · have : (U + 1) * 2 ^ 64 ≤ H * 2 ^ 64 := Nat.mul_le_mul_right _ h'
          lia
        · subst h'; exact ⟨rfl, by lia⟩
    · exact Or.inl (Or.inl hV)

/--
The remainder by `2 t` in `sqrtRem4`, from the remainder `R` by `t` and the parity of `q0`, as
the two words `uhi, ulo` of `R + (q0 % 2) t`.
-/
public theorem sqrtRem4_addBack_spec (q0 R t ulo uhi : UInt64)
    (hulo : ulo = (if (q0 &&& 1 == 1) = true then R + t else R))
    (huhi : uhi = (if ((q0 &&& 1 == 1) && decide (ulo < t)) = true then 1 else 0)) :
    uhi.toNat ≤ 1 ∧ uhi.toNat * 2 ^ 64 + ulo.toNat = R.toNat + q0.toNat % 2 * t.toNat := by
  have hodd := and1_eq_one q0
  have hRl := R.toNat_lt; have htl := t.toNat_lt
  by_cases ho : (q0 &&& 1 == 1) = true
  · have ho' := hodd.mp ho
    simp only [ho, ↓reduceIte] at hulo
    subst hulo
    rw [ho'] at *
    have hs := UInt64.toNat_add R t
    by_cases hc : R.toNat + t.toNat < 2 ^ 64
    · have hge : ¬ (R + t < t) := by
        rw [UInt64.lt_iff_toNat_lt, hs, Nat.mod_eq_of_lt hc]; lia
      simp only [ho, hge, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] at huhi
      subst huhi; simp only [UInt64.toNat_zero]; rw [hs, Nat.mod_eq_of_lt hc]; lia
    · have hv : (R + t).toNat = R.toNat + t.toNat - 2 ^ 64 := by rw [hs]; lia
      have hlt' : R + t < t := by rw [UInt64.lt_iff_toNat_lt, hv]; lia
      simp only [ho, hlt', decide_true, Bool.and_self, ite_true] at huhi
      subst huhi; simp only [UInt64.toNat_one]; rw [hv]; lia
  · have ho' : q0.toNat % 2 = 0 := by
      have : ¬ q0.toNat % 2 = 1 := fun e => ho (hodd.mpr e)
      lia
    simp only [ho, Bool.false_eq_true, ↓reduceIte] at hulo
    simp only [ho, Bool.false_and, Bool.false_eq_true, ite_false] at huhi
    subst hulo huhi
    rw [ho']; simp

public theorem sqrtRem4Root_spec (t rlo rhi n1 n0 : UInt64) {N' N : Nat} (hN'l : 2 ^ 126 ≤ N')
    (hp1 : t.toNat = Nat.sqrt N') (hp2 : rlo.toNat + rhi.toNat * 2 ^ 64 = N' - t.toNat * t.toNat)
    (hsplit : N = N' * 2 ^ 64 * 2 ^ 64 + n1.toNat * 2 ^ 64 + n0.toNat) :
    (sqrtRem4Root t rlo rhi n1 n0).1.toNat * 2 ^ 64 + (sqrtRem4Root t rlo rhi n1 n0).2.toNat =
      Nat.sqrt N := by
  have hn1 := n1.toNat_lt; have hn0 := n0.toNat_lt
  have htl : 2 ^ 63 ≤ t.toNat := by
    rw [hp1]; exact le_sqrt_of (by lia)
  have htu := t.toNat_lt
  have hrr := sqrt_rem_le N'
  rw [← hp1] at hrr
  have hrhi : rhi.toNat < t.toNat := by have := rlo.toNat_lt; lia
  generalize hs : sqrtRem4Root t rlo rhi n1 n0 = s
  unfold sqrtRem4Root at hs
  dsimp only at hs
  subst hs
  -- the division by `t`
  have hq1 := UInt64.toNat_divWide (lo := rlo) hrhi
  have hr1 := UInt64.toNat_sub_mul_divWide (lo := rlo) hrhi
  generalize UInt64.divWide rhi rlo t = q1 at hq1 hr1 ⊢
  generalize rlo - q1 * t = r1 at hr1 ⊢
  have hr1t : r1.toNat < t.toNat := by rw [hr1]; exact Nat.mod_lt _ (by lia)
  have hq0 := UInt64.toNat_divWide (lo := n1) hr1t
  have hR := UInt64.toNat_sub_mul_divWide (lo := n1) hr1t
  generalize UInt64.divWide r1 n1 t = q0 at hq0 hR ⊢
  generalize n1 - q0 * t = R at hR ⊢
  have hRt : R.toNat < t.toNat := by rw [hR]; exact Nat.mod_lt _ (by lia)
  -- `X = (N' - t²) * 2^64 + n1 = (q1 * 2^64 + q0) * t + R`
  have hX : (N' - t.toNat * t.toNat) * 2 ^ 64 + n1.toNat =
      (q1.toNat * 2 ^ 64 + q0.toNat) * t.toNat + R.toNat := by
    rw [← hp2]
    have e1 := Nat.div_add_mod (rhi.toNat * 2 ^ 64 + rlo.toNat) t.toNat
    have e2 := Nat.div_add_mod (r1.toNat * 2 ^ 64 + n1.toNat) t.toNat
    rw [← hq1, ← hr1] at e1
    rw [← hq0, ← hR] at e2
    have e3 : (rlo.toNat + rhi.toNat * 2 ^ 64) * 2 ^ 64 = (t.toNat * q1.toNat + r1.toNat) * 2 ^ 64 := by
      rw [e1]; lia
    rw [e3]
    grind
  obtain ⟨X, hXe⟩ : ∃ X, (N' - t.toNat * t.toNat) * 2 ^ 64 + n1.toNat = X := ⟨_, rfl⟩
  rw [hXe] at hX
  have ht0 : 0 < t.toNat := by lia
  obtain ⟨hXd, hXm⟩ := div_mod_of_eq ht0 hX hRt
  obtain ⟨d1, d2⟩ := divmod_two_mul X t.toNat ht0
  rw [hXd] at d1 d2; rw [hXm] at d2
  obtain ⟨hqB, hlt, k₁, k₂⟩ := karatsuba_sqrt (B := 2 ^ 64) (N' := N') (a₁ := n1.toNat)
    (a₀ := n0.toNat) hp1 hn1 hn0 (by lia) (q := X / (2 * t.toNat)) (u := X % (2 * t.toNat))
    (by rw [hXe]) (by rw [hXe])
  rw [← hsplit] at hlt k₁ k₂
  rw [d1, d2] at k₁ k₂
  rw [d1] at hqB
  clear d1 d2 hXd hXm hX hXe hq1 hr1 hq0 hR hp2 hrr hsplit
  have hq0l := q0.toNat_lt
  split
  · next hq2 =>
    have hq2' : q1.toNat = 2 := by simpa using congrArg UInt64.toNat (eq_of_beq hq2)
    rw [hq2'] at hqB k₁ k₂
    have hQ : (2 * 2 ^ 64 + q0.toNat) / 2 = 2 ^ 64 := by lia
    rw [hQ] at k₁ k₂
    by_cases hc : 2 ^ 64 * 2 ^ 64 ≤ (R.toNat + (2 * 2 ^ 64 + q0.toNat) % 2 * t.toNat) * 2 ^ 64 + n0.toNat
    · have := (k₁ hc).1; rw [this] at hlt; lia
    · have := (k₂ (by lia)).1
      rw [this]; simp only [UInt64.reduceToNat]; lia
  · next hq2 =>
    have hq1l : q1.toNat ≤ 1 := by
      have : q1.toNat ≠ 2 := fun e => hq2 (by simp [UInt64.toNat_inj.mp (by rw [e]; rfl : q1.toNat = (2 : UInt64).toNat)])
      lia
    have hq := or_shift63 q1 q0 (UInt64.le_iff_toNat_le.mpr hq1l)
    have hqv : q1.toNat * 2 ^ 63 + q0.toNat / 2 = (q1.toNat * 2 ^ 64 + q0.toNat) / 2 := by lia
    rw [hqv] at hq
    generalize (q1 <<< 63) ||| (q0 >>> 1) = q at hq ⊢
    have hqlt : q.toNat < 2 ^ 64 := q.toNat_lt
    have hpar : (q1.toNat * 2 ^ 64 + q0.toNat) % 2 = q0.toNat % 2 := by lia
    rw [hpar] at k₁ k₂
    rw [← hq] at k₁ k₂
    -- `u = uhi * 2^64 + ulo`
    generalize hUlo : (if (q0 &&& 1 == 1) = true then R + t else R) = ulo
    generalize hUhi : (if ((q0 &&& 1 == 1) && decide (ulo < t)) = true then (1 : UInt64) else 0) = uhi
    obtain ⟨hu1, hu2⟩ := sqrtRem4_addBack_spec q0 R t ulo uhi hUlo.symm hUhi.symm
    rw [← hu2] at k₁ k₂
    have ht := sq_test_iff q ulo n0 uhi hu1
    split
    · next hc =>
      rw [← (k₁ (ht.mp hc)).1]
    · next hc =>
      have hc' : ¬ q.toNat * q.toNat ≤ (uhi.toNat * 2 ^ 64 + ulo.toNat) * 2 ^ 64 + n0.toNat :=
        fun h' => hc (ht.mpr h')
      obtain ⟨e1, -, e3, -⟩ := k₂ (by lia)
      have hq0' : (q == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro e; rw [e] at e3; simp at e3
      simp only [hq0', Bool.false_eq_true, ite_false]
      rw [e1, toNat_sub_of_le' _ _ (by simpa using e3)]
      simp only [UInt64.toNat_one]; lia

public theorem sqrtRem4_spec (n3 n2 n1 n0 : UInt64) (h : 2 ^ 62 ≤ n3.toNat) {N : Nat}
    (hN : n3.toNat * 2 ^ 192 + n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat = N) :
    (sqrtRem4 n3 n2 n1 n0).s1.toNat * 2 ^ 64 + (sqrtRem4 n3 n2 n1 n0).s0.toNat = Nat.sqrt N ∧
    (sqrtRem4 n3 n2 n1 n0).r0.toNat + (sqrtRem4 n3 n2 n1 n0).r1.toNat * 2 ^ 64 +
        (sqrtRem4 n3 n2 n1 n0).r2.toNat * 2 ^ 128 = N - Nat.sqrt N * Nat.sqrt N := by
  have hn3 := n3.toNat_lt; have hn2 := n2.toNat_lt; have hn1 := n1.toNat_lt; have hn0 := n0.toNat_lt
  have hsplit : N = (n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 64 * 2 ^ 64 + n1.toNat * 2 ^ 64 + n0.toNat := by
    subst hN; lia
  obtain ⟨hp1, hp2⟩ := sqrtRem2_spec n3 n2 h
  have hN'l : 2 ^ 126 ≤ n3.toNat * 2 ^ 64 + n2.toNat := by lia
  obtain ⟨N', hN'⟩ : ∃ N', n3.toNat * 2 ^ 64 + n2.toNat = N' := ⟨_, rfl⟩
  rw [hN'] at hp1 hp2 hsplit hN'l
  have hs := sqrtRem4Root_spec (sqrtRem2 n3 n2).1 (sqrtRem2 n3 n2).2.1 (sqrtRem2 n3 n2).2.2 n1 n0
    hN'l hp1 (by rw [hp1]; exact hp2) hsplit
  generalize hP : sqrtRem4 n3 n2 n1 n0 = P
  obtain ⟨a, b, c, d, e⟩ := P
  dsimp only
  unfold sqrtRem4 at hP
  dsimp only at hP
  generalize sqrtRem4Root (sqrtRem2 n3 n2).1 (sqrtRem2 n3 n2).2.1 (sqrtRem2 n3 n2).2.2 n1 n0 = s at hs hP
  simp only [SqrtRem4Result.mk.injEq] at hP
  obtain ⟨ha, hb, hc, hd, he⟩ := hP
  rw [← ha, ← hb, ← hc, ← hd, ← he]
  refine ⟨hs, ?_⟩
  have hle := Nat.sqrt_le N
  have hlt : N - Nat.sqrt N * Nat.sqrt N < 2 ^ 192 := by
    have := sqrt_rem_le N
    have : Nat.sqrt N < 2 ^ 128 := sqrt_lt_of (by lia)
    lia
  rw [← hs, ← hN] at hle hlt
  have := subSq4_spec n3 n2 n1 n0 s.1 s.2 hle hlt
  rw [hN, hs] at this
  exact this

public theorem sqrtWords2_spec (a1 a0 : UInt64) (h : a1 ≠ 0) :
    (sqrtWords2 a1 a0).toNat = Nat.sqrt (a1.toNat * 2 ^ 64 + a0.toNat) := by
  have ha1 := a1.toNat_lt; have ha0 := a0.toNat_lt
  have hn0 : a1.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  have hL1 := Nat.log2_self_le hn0
  have hL2 := Nat.lt_log2_self (n := a1.toNat)
  have hL : Nat.log2 a1.toNat < 64 := (Nat.log2_lt hn0).mpr ha1
  unfold sqrtWords2
  have hsh : ((63 - a1.log2) &&& 62).toNat = (63 - Nat.log2 a1.toNat) / 2 * 2 := by
    rw [UInt64.toNat_and, toNat_shift31]
    have : (62 : UInt64).toNat = 2 ^ 6 - 2 := rfl
    rw [this]
    have hm : 63 - Nat.log2 a1.toNat < 64 := by lia
    generalize 63 - Nat.log2 a1.toNat = m at hm ⊢
    have key : ∀ m, m < 64 → m &&& (2 ^ 6 - 2) = m / 2 * 2 := by decide
    exact key m hm
  generalize (63 - a1.log2) &&& 62 = sh at hsh ⊢
  generalize hc : (63 - Nat.log2 a1.toNat) / 2 = c at hsh
  have hc1 : 62 ≤ Nat.log2 a1.toNat + 2 * c := by lia
  have hc2 : Nat.log2 a1.toNat + 2 * c ≤ 63 := by lia
  have hsh' : sh.toNat = 2 * c := by lia
  have hshl : sh.toNat < 64 := by lia
  -- `a1 * 2^sh` fits into a word
  have hfit : a1.toNat * 2 ^ (2 * c) < 2 ^ 64 := by
    calc a1.toNat * 2 ^ (2 * c) < 2 ^ (Nat.log2 a1.toNat + 1) * 2 ^ (2 * c) :=
          Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      _ = 2 ^ (Nat.log2 a1.toNat + 1 + 2 * c) := by rw [Nat.pow_add _ (Nat.log2 a1.toNat + 1)]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
  have hlow : ((a0 >>> 1) >>> (63 - sh)).toNat = a0.toNat / 2 ^ (64 - 2 * c) := by
    have h63 : (63 - sh).toNat = 63 - 2 * c := by
      rw [toNat_sub_of_le' _ _ (by simp; lia), hsh']; rfl
    rw [toNat_shiftRight' _ _ (by rw [h63]; lia), h63, toNat_shiftRight' _ _ (by decide)]
    simp only [UInt64.reduceToNat, Nat.pow_one, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    congr 2; lia
  have hlowlt : a0.toNat / 2 ^ (64 - 2 * c) < 2 ^ (2 * c) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) (by lia))
  have hhi : ((a1 <<< sh) ||| ((a0 >>> 1) >>> (63 - sh))).toNat =
      a1.toNat * 2 ^ (2 * c) + a0.toNat / 2 ^ (64 - 2 * c) := by
    rw [UInt64.toNat_or, toNat_shiftLeft' _ _ hshl, hsh', Nat.mod_eq_of_lt hfit, hlow,
      ByteArray.or_shift_eq_add _ _ _ hlowlt]
  have hlo : (a0 <<< sh).toNat = a0.toNat * 2 ^ (2 * c) % 2 ^ 64 := by
    rw [toNat_shiftLeft' _ _ hshl, hsh']
  have hsum : (a1.toNat * 2 ^ (2 * c) + a0.toNat / 2 ^ (64 - 2 * c)) * 2 ^ 64 +
      a0.toNat * 2 ^ (2 * c) % 2 ^ 64 = (a1.toNat * 2 ^ 64 + a0.toNat) * 2 ^ (2 * c) := by
    have e : a0.toNat * 2 ^ (2 * c) / 2 ^ 64 = a0.toNat / 2 ^ (64 - 2 * c) := by
      have : (2 : Nat) ^ 64 = 2 ^ (64 - 2 * c) * 2 ^ (2 * c) := by rw [← Nat.pow_add]; congr 1; lia
      rw [this, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
    have := Nat.div_add_mod (a0.toNat * 2 ^ (2 * c)) (2 ^ 64)
    rw [e] at this
    rw [Nat.add_mul, Nat.add_mul]
    have : a1.toNat * 2 ^ (2 * c) * 2 ^ 64 = a1.toNat * 2 ^ 64 * 2 ^ (2 * c) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * c)), ← Nat.mul_assoc]
    lia
  have hge : 2 ^ 62 ≤ a1.toNat * 2 ^ (2 * c) := by
    calc 2 ^ 62 ≤ 2 ^ (Nat.log2 a1.toNat + 2 * c) := Nat.pow_le_pow_right (by decide) hc1
      _ = 2 ^ Nat.log2 a1.toNat * 2 ^ (2 * c) := Nat.pow_add _ _ _
      _ ≤ a1.toNat * 2 ^ (2 * c) := Nat.mul_le_mul_right _ hL1
  have hs := (sqrtRem2_spec ((a1 <<< sh) ||| ((a0 >>> 1) >>> (63 - sh))) (a0 <<< sh)
    (by rw [hhi]; lia)).1
  rw [hhi, hlo, hsum] at hs
  have hsh2 : (sh >>> 1).toNat = c := by rw [toNat_shiftRight' _ _ (by decide), hsh']; simp
  rw [toNat_shiftRight' _ _ (by lia), hsh2, hs, sqrt_mul_four_pow]

public theorem val_ofWords3 (d0 d1 d2 : UInt64) :
    (ofWords3 d0 d1 d2).val = d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 ∧
      (ofWords3 d0 d1 d2).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofWords3
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, three_usize_toNat]

public theorem BigNat.n_of_joined (hi lo S : BigNat) (l k : Nat) (hk : k ≤ l) (hkn : k ≤ lo.n)
    (hS : S.bytes = lo.bytes.copySlice 0
      (hi.bytes.copySlice 0 (ByteArray.replicate ((hi.n + l) * 8) 0) (l * 8) (hi.n * 8)) 0 (k * 8)) :
    S.n = hi.n + l := by
  have h1 := hi.n_mul_eight_le; have h2 := lo.n_mul_eight_le
  show S.bytes.size / 8 = _
  rw [hS, size_copySlice_le _ _ _ _ (by
      rw [size_copySlice_le _ _ _ _ (by rw [BigNat.size_replicate]; lia) (by lia), BigNat.size_replicate]
      lia) (by lia),
    size_copySlice_le _ _ _ _ (by rw [BigNat.size_replicate]; lia) (by lia), BigNat.size_replicate]
  lia

public theorem BigNat.digit_of_joined (hi lo S : BigNat) (l k : Nat) (hk : k ≤ l) (hkn : k ≤ lo.n)
    (hS : S.bytes = lo.bytes.copySlice 0
      (hi.bytes.copySlice 0 (ByteArray.replicate ((hi.n + l) * 8) 0) (l * 8) (hi.n * 8)) 0 (k * 8))
    (p : Nat) :
    S.digit p = if p < k then lo.digit p else if l ≤ p ∧ p < l + hi.n then hi.digit (p - l) else 0 := by
  have h1 := hi.n_mul_eight_le; have h2 := lo.n_mul_eight_le
  have hn := BigNat.n_of_joined hi lo S l k hk hkn hS
  have hb : (hi.bytes.copySlice 0 (ByteArray.replicate ((hi.n + l) * 8) 0) (l * 8) (hi.n * 8)).size =
      (hi.n + l) * 8 := by
    rw [size_copySlice_le _ _ _ _ (by rw [BigNat.size_replicate]; lia) (by lia), BigNat.size_replicate]
  by_cases hpn : p < hi.n + l
  case neg =>
    have : ¬ p < k := by lia
    have : ¬ (l ≤ p ∧ p < l + hi.n) := by lia
    simp only [BigNat.digit, *, ↓reduceIte]
  simp only [BigNat.digit, hn, hpn, ↓reduceIte]
  simp only [hS, ByteArray.readU64]
  simp (disch := first | lia | (rw [hb]; lia) | (rw [BigNat.size_replicate]; lia)) only
    [ByteArray.getElem!_copySlice]
  by_cases hp : p < k
  · have hpl : p < lo.n := by lia
    simp only [hp, hpl, ↓reduceIte]
    have e : ∀ m, m < 8 → (0 ≤ p * 8 + m ∧ p * 8 + m < 0 + k * 8) := fun m _ => by lia
    have e0 : (0 ≤ p * 8 ∧ p * 8 < 0 + k * 8) := by lia
    have f : ∀ m, 0 + (p * 8 + m - 0) = p * 8 + m := fun m => by lia
    have f0 : 0 + (p * 8 - 0) = p * 8 := by lia
    simp (disch := lia) only [e, e0, f, f0, and_self, ite_true]
  · simp only [hp, ↓reduceIte]
    have e : ∀ m, m < 8 → ¬ (0 ≤ p * 8 + m ∧ p * 8 + m < 0 + k * 8) := fun m _ => by lia
    have e0 : ¬ (0 ≤ p * 8 ∧ p * 8 < 0 + k * 8) := by lia
    simp (disch := lia) only [e, e0, ite_false]
    by_cases hq : l ≤ p ∧ p < l + hi.n
    · have hql : p - l < hi.n := by lia
      simp only [hq, hql, and_self, ↓reduceIte]
      have g : ∀ m, m < 8 → (l * 8 ≤ p * 8 + m ∧ p * 8 + m < l * 8 + hi.n * 8) := fun m _ => by lia
      have g0 : (l * 8 ≤ p * 8 ∧ p * 8 < l * 8 + hi.n * 8) := by lia
      have f : ∀ m, m < 8 → 0 + (p * 8 + m - l * 8) = (p - l) * 8 + m := fun m _ => by lia
      have f0 : 0 + (p * 8 - l * 8) = (p - l) * 8 := by lia
      simp (disch := lia) only [g, g0, f, f0, and_self, ite_true]
    · simp only [hq, ↓reduceIte]
      have g : ∀ m, m < 8 → ¬ (l * 8 ≤ p * 8 + m ∧ p * 8 + m < l * 8 + hi.n * 8) := fun m _ => by lia
      have g0 : ¬ (l * 8 ≤ p * 8 ∧ p * 8 < l * 8 + hi.n * 8) := by lia
      simp (disch := lia) only [g, g0, ite_false, BigNat.getElem!_replicate]
      rfl

public theorem BigNat.val_of_joined (hi lo S : BigNat) (l k : Nat) (hk : k = min l lo.n)
    (hS : S.bytes = lo.bytes.copySlice 0
      (hi.bytes.copySlice 0 (ByteArray.replicate ((hi.n + l) * 8) 0) (l * 8) (hi.n * 8)) 0 (k * 8)) :
    S.val = hi.val * 2 ^ (64 * l) + lo.val % 2 ^ (64 * l) := by
  have hn := BigNat.n_of_joined hi lo S l k (by lia) (by lia) hS
  have hd := BigNat.digit_of_joined hi lo S l k (by lia) (by lia) hS
  have hlow : S.valUpTo l = lo.valUpTo l := BigNat.valUpTo_congr fun p hp => by
    rw [hd]
    by_cases hpk : p < k
    · rw [ite_eq_left hpk]
    · rw [ite_eq_right hpk, ite_eq_right (by lia), BigNat.digit_of_n_le _ _ (by lia)]
  have hfrom : ∀ i, i ≤ hi.n → S.valFrom l i = hi.valUpTo i := by
    intro i hi'
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [BigNat.valFrom, ih (by lia), BigNat.valUpTo, hd, ite_eq_right (by lia), ite_eq_left (by lia),
        show l + i - l = i by lia]
  rw [BigNat.val, hn, Nat.add_comm, BigNat.valUpTo_add, hlow, hfrom hi.n (Nat.le_refl _),
    BigNat.valUpTo_eq_mod, Nat.add_comm, Nat.mul_comm]
  rfl

public theorem val_joinDigits (hi lo : BigNat) (l : USize) (hok : (joinDigits hi lo l).ok) :
    (joinDigits hi lo l).get.val = hi.val * 2 ^ (64 * l.toNat) + lo.val % 2 ^ (64 * l.toNat) ∧
      (joinDigits hi lo l).get.IsNorm := by
  revert hok
  unfold joinDigits
  split
  · next h0 =>
    intro _
    have hn : hi.n = 0 := by
      have := hi.usize_toNat; simp at h0; rw [h0] at this; simpa using this.symm
    obtain ⟨v, nm⟩ := val_slice lo 0 l (by simp)
    refine ⟨?_, nm⟩
    rw [Res.pure_get, v, hi.val_eq_zero_of_n hn, Nat.zero_mul, Nat.zero_add]
    simp only [USize.toNat_zero, Nat.sub_zero, BigNat.valFrom_zero]
    rw [BigNat.valUpTo_eq_mod]
    by_cases hl : l.toNat ≤ lo.n
    · rw [Nat.min_eq_left hl]
    · rw [Nat.min_eq_right (by lia), Nat.mod_eq_of_lt lo.val_lt, Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le lo.val_lt (Nat.pow_le_pow_right (by decide) (by lia)))]
  · split
    case isFalse => exact False.elim
    rename_i h
    intro _
    simp only [Res.pure_get]
    refine ⟨?_, BigNat.isNorm_normalize _⟩
    rw [BigNat.val_normalize]
    have := maxBytes_lt
    have hk := (clampHi lo l).2
    refine BigNat.val_of_joined hi lo _ l.toNat (clampHi lo l).1.toNat hk ?_
    have := lo.n_le
    simp only [BigNat.bytes_zeros, hi.usize_add_toNat' l h, BigNat.shiftLeft_toNat l (by lia),
      BigNat.shiftLeft_toNat hi.usize (by rw [hi.usize_toNat]; lia), hi.usize_toNat,
      BigNat.shiftLeft_toNat (clampHi lo l).1 (by lia)]

public theorem shlLoopIn_spec (a : BigNat) (la q : USize) (s : UInt64) (hs0 : 0 < s.toNat)
    (hs1 : s.toNat < 64) (i : USize) (hla) (prev : UInt64) (c : BigNat) (hc) (hi)
    (hz : ∀ p, q.toNat + i.toNat ≤ p → c.digit p = 0)
    (hinv : c.valUpTo (q.toNat + i.toNat) + (prev >>> (64 - s)).toNat * 2 ^ (64 * (q.toNat + i.toNat)) =
      a.valUpTo i.toNat * 2 ^ s.toNat * 2 ^ (64 * q.toNat))
    (hfit : a.val * 2 ^ s.toNat * 2 ^ (64 * q.toNat) < 2 ^ (64 * c.n)) :
    (shlLoopIn a la q s i hla prev c hc hi).val = a.val * 2 ^ s.toNat * 2 ^ (64 * q.toNat) := by
  fun_induction shlLoopIn a la q s i hla prev c hc hi with
  | case1 i prev c hc hi h hi' hqi x ih =>
    have hsucc := toNat_succ_of_lt h
    have hg : x.toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    have hstep := shl_step x prev s hs0 hs1
    refine ih (fun p hp => by
        rw [BigNat.digit_set, ite_eq_right (by rw [hqi]; lia), hz p (by lia)]) ?_
      (by rw [show (c.set (q + i) (by lia) ((x <<< s) ||| (prev >>> (64 - s)))).n = c.n by simp]
          exact hfit)
    rw [hg] at hstep
    rw [hsucc, show q.toNat + (i.toNat + 1) = (q.toNat + i.toNat) + 1 by lia,
      BigNat.valUpTo_set_succ' _ _ _ _ _ hqi, BigNat.valUpTo,
      show 64 * (q.toNat + i.toNat + 1) = 64 * q.toNat + 64 * i.toNat + 64 by lia,
      show 64 * (q.toNat + i.toNat) = 64 * q.toNat + 64 * i.toNat by lia]
    simp only [Nat.pow_add]
    rw [show 64 * (q.toNat + i.toNat) = 64 * q.toNat + 64 * i.toNat by lia, Nat.pow_add] at hinv
    generalize (2 : Nat) ^ (64 * q.toNat) = Y at hinv ⊢
    generalize (2 : Nat) ^ (64 * i.toNat) = Z at hinv ⊢
    generalize (2 : Nat) ^ s.toNat = E at hinv hstep ⊢
    generalize (x <<< s ||| prev >>> (64 - s)).toNat = d at hstep ⊢
    generalize (x >>> (64 - s)).toNat = c' at hstep ⊢
    generalize (prev >>> (64 - s)).toNat = cr at hstep hinv ⊢
    have h1 := congrArg (· * (Y * Z)) hstep
    simp only [Nat.add_mul] at h1
    grind
  | case2 i prev c hc hi h h' hql =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    rw [hil] at hz hinv
    rw [BigNat.val, show (c.set (q + la) (by lia) (prev >>> (64 - s))).n = c.n by simp,
      BigNat.valUpTo_eq_of_zero _ (q.toNat + la.toNat + 1) _ (by lia) (fun p hp _ => by
        rw [BigNat.digit_set, ite_eq_right (by rw [hql]; lia), hz p (by lia)]),
      BigNat.valUpTo_set_succ' _ _ _ _ _ hql, hinv, BigNat.valUpTo_of_n_le a la.toNat (by lia)]
  | case3 i prev c hc hi h h' =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    rw [hil] at hz hinv
    have hcn : c.n = q.toNat + la.toNat := by lia
    rw [BigNat.valUpTo_of_n_le a la.toNat (by lia)] at hinv
    rw [hcn] at hfit
    have hlt := c.valUpTo_lt (q.toNat + la.toNat)
    have hcr : (prev >>> (64 - s)).toNat = 0 := by
      rcases Nat.eq_zero_or_pos (prev >>> (64 - s)).toNat with h0 | h0
      · exact h0
      · have := Nat.le_mul_of_pos_left (2 ^ (64 * (q.toNat + la.toNat))) h0
        lia
    rw [hcr, Nat.zero_mul, Nat.add_zero] at hinv
    rw [BigNat.val, hcn, hinv]

public theorem val_shiftLeftIn (a : BigNat) (sh m : USize)
    (hfit : a.val * 2 ^ sh.toNat < 2 ^ (64 * m.toNat)) (hok : (shiftLeftIn a sh m).ok) :
    (shiftLeftIn a sh m).get.val = a.val * 2 ^ sh.toNat ∧ (shiftLeftIn a sh m).get.IsNorm := by
  revert hok
  unfold shiftLeftIn
  dsimp only
  split
  case isFalse => exact False.elim
  rename_i h
  intro _
  rw [Res.pure_get]
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  rw [BigNat.val_normalize]
  have hq := shiftRight5_toNat sh
  have hs := and31_toNat sh
  have hsh : 2 ^ sh.toNat = 2 ^ (sh &&& 63).toUInt64.toNat * 2 ^ (64 * (sh >>> 6).toNat) := by
    rw [← Nat.pow_add, hq, hs]; congr 1; lia
  rw [hsh] at hfit ⊢
  have hcz := fun p => BigNat.digit_zeros m h.2 p
  have hcn : (BigNat.zeros m h.2).n = m.toNat := BigNat.n_zeros _ _
  split
  · next h0 =>
    have hs0 : (sh &&& 63).toUInt64.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    rw [hs0, Nat.pow_zero, Nat.one_mul]
    obtain ⟨h1, h2, h3⟩ := copyLoop_spec a a.usize (sh >>> 6) 0 (BigNat.usize_toNat a) (BigNat.zeros m h.2)
      (by rw [hcn, BigNat.usize_toNat]; lia) (by simp) (fun p _ => hcz p) (by
        rw [show (0 : USize).toNat = 0 from rfl, Nat.add_zero,
          BigNat.valUpTo_eq_of_zero _ 0 _ (by lia) (fun p _ _ => hcz p)]; simp [BigNat.valUpTo])
    simp only [BigNat.usize_toNat] at h1 h2
    rw [BigNat.val, h3, hcn, BigNat.valUpTo_eq_of_zero _ ((sh >>> 6).toNat + a.n) _ (by lia)
      (fun p hp _ => h2 p hp)]
    exact h1
  · next h0 =>
    have hs0 : 0 < (sh &&& 63).toUInt64.toNat := by
      have : (sh &&& 63).toUInt64.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
      lia
    rw [← Nat.mul_assoc] at hfit ⊢
    exact shlLoopIn_spec a a.usize (sh >>> 6) _ hs0 (by rw [hs]; lia) 0 (BigNat.usize_toNat a) 0
      (BigNat.zeros m h.2) _ _ (fun p _ => hcz p) (by
        rw [show (0 : USize).toNat = 0 from rfl, Nat.add_zero,
          BigNat.valUpTo_eq_of_zero _ 0 _ (by lia) (fun p _ _ => hcz p)]; simp [BigNat.valUpTo])
      (by rw [hcn]; exact hfit)

public theorem shiftLeftIn_ok (a : BigNat) (sh m : USize) (h : a.n + sh.toNat / 64 ≤ m.toNat)
    (hm : m.toNat * 8 ≤ maxBytes) : (shiftLeftIn a sh m).ok := by
  unfold shiftLeftIn
  dsimp only
  rw [dite_eq_left ⟨by rw [shiftRight5_toNat]; exact h, hm⟩]
  trivial

public theorem joinDigits_ok (hi lo : BigNat) (l : USize) (h : (hi.n + l.toNat) * 8 ≤ maxBytes) :
    (joinDigits hi lo l).ok := by
  unfold joinDigits
  split
  · trivial
  · simp only
    trivial

end Lean.Runtime.Big
