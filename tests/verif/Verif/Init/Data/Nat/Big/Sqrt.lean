module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Sqrt.Fixed
public import Verif.Init.Data.Nat.Big.Div.Barrett

/-!
Correctness of the square root of `BigNat`s, `sqrtBig`: it computes `Nat.sqrt` (`sqrtBig_spec`), and
it never runs out of memory (`sqrtBig_ok`).
-/

namespace Lean.Runtime.Big

public theorem sqrtDivMod_ok (x t : BigNat) (hx : x.IsNorm) (ht : t.IsNorm)
    (hfit : (x.n + 1) * 8 ≤ maxBytes) : (sqrtDivMod x t).ok := by
  unfold sqrtDivMod
  split
  · split
    · trivial
    · exact divModBasecase_ok x t hfit
  · next h =>
    simp only [not_or, Nat.not_lt] at h
    exact divMod_ok x t hx ht h.2

public theorem sqrtDivMod_spec (x t : BigNat) (hx : x.IsNorm) (ht : t.IsNorm) (hok : (sqrtDivMod x t).ok) :
    (sqrtDivMod x t).get.1.val = x.val / t.val ∧ (sqrtDivMod x t).get.2.val = x.val % t.val ∧
      (sqrtDivMod x t).get.1.IsNorm ∧ (sqrtDivMod x t).get.2.IsNorm := by
  revert hok
  unfold sqrtDivMod
  split
  · split
    · next h => intro _; exact knuth_spec x t h hx ht
    · exact divModBasecase_spec x t hx ht
  · exact divMod_spec x t hx ht

public theorem shiftLeft1_toNat' (l : USize) (hl : l.toNat * 2 < USize.size) : (l <<< 1).toNat = l.toNat * 2 := by
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftLeft, e1, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by
    rw [← USize.size_eq_two_pow]; exact hl)]

public theorem sqrtStep_tail (t q u : BigNat) (l : USize)
    (hok : (if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).ok) :
    (if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).get =
      ((if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).get.1, q, u) ∧
    (if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).get.1.val =
        t.val * 2 ^ (64 * l.toNat) + q.val ∧
    (if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).get.1.IsNorm := by
  by_cases h : q.usize ≤ l
  · simp only [h, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true] at hok ⊢
    obtain ⟨v, n⟩ := val_joinDigits t q l hok
    refine ⟨trivial, ?_, n⟩
    rw [v, Nat.mod_eq_of_lt]
    have hn : q.n ≤ l.toNat := by
      have := USize.le_iff_toNat_le.mp h; rw [q.usize_toNat] at this; exact this
    exact Nat.lt_of_lt_of_le q.val_lt (Nat.pow_le_pow_right (by decide) (by lia))
  · simp only [h, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true] at hok ⊢
    obtain ⟨v1, -⟩ := val_shiftDigits t l hok.1
    obtain ⟨v, n⟩ := add_spec _ q hok.2
    exact ⟨trivial, by rw [v, v1], n⟩

public theorem sqrtStep_spec (N t r : BigNat) (l : USize) (ht : t.IsNorm)
    (htpos : 0 < t.val) (hl : l.toNat * 2 < USize.size) (hok : (sqrtStep N t r l).ok) :
    (sqrtStep N t r l).get.2.1.val =
        (r.val * 2 ^ (64 * l.toNat) + N.val / 2 ^ (64 * l.toNat) % 2 ^ (64 * l.toNat)) / (2 * t.val) ∧
      (sqrtStep N t r l).get.2.2.val =
        (r.val * 2 ^ (64 * l.toNat) + N.val / 2 ^ (64 * l.toNat) % 2 ^ (64 * l.toNat)) % (2 * t.val) ∧
      (sqrtStep N t r l).get.1.val = t.val * 2 ^ (64 * l.toNat) + (sqrtStep N t r l).get.2.1.val ∧
      (sqrtStep N t r l).get.1.IsNorm ∧ (sqrtStep N t r l).get.2.1.IsNorm ∧
      (sqrtStep N t r l).get.2.2.IsNorm := by
  revert hok
  unfold sqrtStep
  simp only [Res.bind_get, Res.bind_ok]
  intro ⟨hx, hd, hrest⟩
  have hl2 := shiftLeft1_toNat' l hl
  obtain ⟨vs, ns⟩ := val_slice' N l (l <<< 1) (by lia)
  rw [hl2, show l.toNat * 2 - l.toNat = l.toNat by lia] at vs
  obtain ⟨vx, nx⟩ := val_joinDigits _ _ _ hx
  rw [vs, Nat.mod_mod] at vx
  generalize (joinDigits r (slice N l (l <<< 1)) l).get = x at *
  obtain ⟨vq, vr, nq, nr⟩ := sqrtDivMod_spec x t nx ht hd
  generalize (sqrtDivMod x t).get = d at *
  obtain ⟨q1, q2⟩ := val_shiftRight d.1 1
  generalize shiftRight d.1 1 = q at *
  obtain ⟨e1, e2⟩ := divmod_two_mul x.val t.val htpos
  simp only [USize.toNat_one, Nat.pow_one] at q1
  rw [vx] at e1 e2 vq vr
  generalize r.val * 2 ^ (64 * l.toNat) + N.val / 2 ^ (64 * l.toNat) % 2 ^ (64 * l.toNat) = X at *
  have hodd : (low64 d.1 &&& 1 == 1) = true ↔ X / t.val % 2 = 1 := by
    rw [and1_eq_one, low64_spec, vq, Nat.mod_mod_of_dvd _ (by decide)]
  -- the remainder by `2 t`
  have hu : ∀ u : Res BigNat, u = (if (low64 d.1 &&& 1 == 1) = true then add d.2 t else pure d.2) →
      u.ok → u.get.val = X % (2 * t.val) ∧ u.get.IsNorm := by
    intro u hu hok
    subst hu
    by_cases h : (low64 d.1 &&& 1 == 1) = true
    · simp only [h, ↓reduceIte] at hok ⊢
      obtain ⟨v, n⟩ := add_spec d.2 t hok
      refine ⟨?_, n⟩
      rw [v, vr, e2, hodd.mp h]; lia
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      refine ⟨?_, nr⟩
      have : X / t.val % 2 = 0 := by have := fun e => h (hodd.mpr e); lia
      rw [Res.pure_get, vr, e2, this]; lia
  have hqv : q.val = X / (2 * t.val) := by rw [q1, vq, e1]
  by_cases ho : (low64 d.1 &&& 1 == 1) = true
  · simp only [ho, ↓reduceIte, Res.bind_get, Res.bind_ok] at hrest ⊢
    obtain ⟨hu1, hrest⟩ := hrest
    obtain ⟨vu, nu⟩ := hu _ (by simp [ho]) hu1
    generalize (add d.2 t).get = u at *
    obtain ⟨e, v, n⟩ := sqrtStep_tail t q u l hrest
    rw [e]
    exact ⟨hqv, vu, by rw [v], n, q2, nu⟩
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get,
      Res.pure_ok, true_and] at hrest ⊢
    obtain ⟨vu, nu⟩ := hu (pure d.2) (by simp [ho]) trivial
    simp only [Res.pure_get] at vu nu
    generalize d.2 = u at vu nu hrest ⊢
    obtain ⟨e, v, n⟩ := sqrtStep_tail t q u l hrest
    rw [e]
    exact ⟨hqv, vu, by rw [v], n, q2, nu⟩

/-- Zimmermann's step on `N = M B² + a₁ B + a₀`, as `sqrtRemRec` and `sqrtTop` use it. -/
public theorem sqrt_step_arith {N B t X U : Nat} (hB : 0 < B) (ht : t = Nat.sqrt (N / (B * B)))
    (hX : X = (N / (B * B) - t * t) * B + N / B % B) (hU : U = X % (2 * t) * B + N % B)
    (hs : B ≤ 2 * t) :
    (X / (2 * t) * (X / (2 * t)) ≤ U →
      Nat.sqrt N = t * B + X / (2 * t) ∧ N - Nat.sqrt N * Nat.sqrt N = U - X / (2 * t) * (X / (2 * t))) ∧
    (U < X / (2 * t) * (X / (2 * t)) →
      Nat.sqrt N = t * B + X / (2 * t) - 1 ∧
      N - Nat.sqrt N * Nat.sqrt N = U + (2 * (t * B + X / (2 * t)) - 1) - X / (2 * t) * (X / (2 * t)) ∧
      1 ≤ X / (2 * t) ∧ X / (2 * t) * (X / (2 * t)) ≤ U + (2 * (t * B + X / (2 * t)) - 1)) ∧
    (B ≤ X % (2 * t) → X / (2 * t) * (X / (2 * t)) ≤ U) := by
  have hsp := split3 N B
  obtain ⟨hqB, -, k₁, k₂⟩ := karatsuba_sqrt (B := B) (N' := N / (B * B)) (a₁ := N / B % B)
    (a₀ := N % B) ht (Nat.mod_lt _ hB) (Nat.mod_lt _ hB) hs (q := X / (2 * t)) (u := X % (2 * t))
    (by rw [hX]) (by rw [hX])
  rw [← hsp, ← hU] at k₁ k₂
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e1, e2⟩ := k₁ h; exact ⟨e1, by rw [e1]; exact e2⟩
  · obtain ⟨e1, e2, e3⟩ := k₂ h; exact ⟨e1, by rw [e1]; exact e2, e3⟩
  have : X / (2 * t) * (X / (2 * t)) ≤ B * B := Nat.mul_le_mul hqB hqB
  have : B * B ≤ X % (2 * t) * B := Nat.mul_le_mul_right _ h
  lia

public theorem BigNat.val_two (a : BigNat) (h : a.n ≤ 2) : a.val = a.digit 0 + a.digit 1 * 2 ^ 64 := by
  rw [← a.valUpTo_of_n_le 2 h]; simp [BigNat.valUpTo]

public theorem BigNat.val_four (a : BigNat) (h : a.n ≤ 4) :
    a.val = a.digit 0 + a.digit 1 * 2 ^ 64 + a.digit 2 * 2 ^ 128 + a.digit 3 * 2 ^ 192 := by
  rw [← a.valUpTo_of_n_le 4 h]; simp [BigNat.valUpTo]

public theorem cmp_ne_gt_iff (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (cmp x y != .gt) = true ↔ x.val ≤ y.val := by
  have := cmp_gt_iff x y hx hy
  constructor
  · intro h; have : ¬ y.val < x.val := fun h' => by
      have := this.mpr h'; simp_all
    lia
  · intro h; have : ¬ (cmp x y == .gt) = true := fun h' => by have := this.mp h'; lia
    simpa using this

/-- The top part of `N` for the recursive call, and its bounds. -/
public theorem sqrt_top_bounds {N n l : Nat} (hl : l < n) (hlt : N < 2 ^ (128 * n))
    (hge : 2 ^ (128 * n) ≤ 4 * N) :
    N / 2 ^ (128 * l) < 2 ^ (128 * (n - l)) ∧ 2 ^ (128 * (n - l)) ≤ 4 * (N / 2 ^ (128 * l)) := by
  have e : 2 ^ (128 * n) = 2 ^ (128 * (n - l)) * 2 ^ (128 * l) := by
    rw [← Nat.pow_add]; congr 1; lia
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← e]; exact hlt
  · have e2 : 2 ^ (128 * (n - l)) = 4 * 2 ^ (128 * (n - l) - 2) := by
        rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
    rw [e2]
    apply Nat.mul_le_mul_left
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have : 4 * (2 ^ (128 * (n - l) - 2) * 2 ^ (128 * l)) ≤ 4 * N := by
      rw [← Nat.mul_assoc, ← e2, ← e]; exact hge
    lia

/-! ## Zimmermann's step on digits -/

/-! ## The recursion -/

public theorem sqrt_base1 (N : BigNat) (n : USize) (hN : N.IsNorm) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hn : n ≤ 1) :
    2 ^ 62 ≤ (getOr0 N 1).toNat ∧ (getOr0 N 1).toNat * 2 ^ 64 + (getOr0 N 0).toNat = N.val := by
  have hn1 : n.toNat = 1 := by
    have := USize.le_iff_toNat_le.mp hn
    simp only [USize.toNat_one] at this
    rcases Nat.lt_or_eq_of_le this with h | h
    · have h0 : n.toNat = 0 := by lia
      rw [h0] at hlt hge; simp at hlt; lia
    · exact h
  rw [hn1] at hlt hge
  have hNn : N.n ≤ 2 := N.n_le_of_val_lt hN 2 (by simpa using hlt)
  have hv := N.val_two hNn
  have hd0 := N.digit_lt 0
  rw [getOr0_toNat, getOr0_toNat, USize.toNat_one, USize.toNat_zero]
  lia

public theorem sqrt_base2 (N : BigNat) (n : USize) (hN : N.IsNorm) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hn1 : ¬ n ≤ 1) (hn : n ≤ 2) :
    2 ^ 62 ≤ (getOr0 N 3).toNat ∧ (getOr0 N 3).toNat * 2 ^ 192 + (getOr0 N 2).toNat * 2 ^ 128 +
        (getOr0 N 1).toNat * 2 ^ 64 + (getOr0 N 0).toNat = N.val := by
  have hn2 : n.toNat = 2 := by
    have := USize.le_iff_toNat_le.mp hn
    have := not_le_toNat hn1
    rw [two_usize_toNat] at *
    simp only [USize.toNat_one] at *
    lia
  rw [hn2] at hlt hge
  have hNn : N.n ≤ 4 := N.n_le_of_val_lt hN 4 (by simpa using hlt)
  have hv := N.val_four hNn
  have hd0 := N.digit_lt 0; have hd1 := N.digit_lt 1; have hd2 := N.digit_lt 2
  rw [getOr0_toNat, getOr0_toNat, getOr0_toNat, getOr0_toNat, USize.toNat_one, USize.toNat_zero,
    three_usize_toNat, two_usize_toNat]
  lia

/-- A normalized `N` with `2^(128 n) ≤ 4 N` has at least `2 n` digits. -/
public theorem sqrt_digits_ge (N : BigNat) (n : Nat) (hn : 1 ≤ n)
    (hge : 2 ^ (128 * n) ≤ 4 * N.val) : 2 * n ≤ N.n := by
  have h1 : 2 ^ (128 * n - 2) ≤ N.val := by
    have e2 : 2 ^ (128 * n) = 4 * 2 ^ (128 * n - 2) := by
      rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
    lia
  have h2 := Nat.lt_of_le_of_lt h1 N.val_lt
  have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2
  lia

public theorem sqrtRemRec_spec (N : BigNat) (n : USize) (hN : N.IsNorm) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hok : (sqrtRemRec N n).ok) :
    (sqrtRemRec N n).get.1.val = Nat.sqrt N.val ∧
      (sqrtRemRec N n).get.2.val = N.val - Nat.sqrt N.val * Nat.sqrt N.val ∧
      (sqrtRemRec N n).get.1.IsNorm ∧ (sqrtRemRec N n).get.2.IsNorm := by
  fun_induction sqrtRemRec N n
  case case1 N n hn p =>
    obtain ⟨hg1, hv'⟩ := sqrt_base1 N n hN hlt hge hn
    obtain ⟨s1, s2⟩ := sqrtRem2_spec (getOr0 N 1) (getOr0 N 0) hg1
    rw [hv'] at s1 s2
    simp only [Res.pure_get]
    obtain ⟨v1, n1⟩ := val_ofUInt64 p.1
    obtain ⟨v2, n2⟩ := val_ofWords2 p.2.1 p.2.2
    exact ⟨by rw [v1]; exact s1, by rw [v2]; exact s2, n1, n2⟩
  case case2 N n hn1 hn p =>
    obtain ⟨hg1, hv'⟩ := sqrt_base2 N n hN hlt hge hn1 hn
    obtain ⟨s1, s2⟩ := sqrtRem4_spec (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0) hg1 hv'
    simp only [Res.pure_get]
    obtain ⟨v1, n1⟩ := val_ofWords2 p.s0 p.s1
    obtain ⟨v2, n2⟩ := val_ofWords3 p.r0 p.r1 p.r2
    exact ⟨by rw [v1, ← s1]; lia, by rw [v2, ← s2], n1, n2⟩
  case case3 N n hn1 hn2 r hr =>
    simp only [Res.pure_get]
    exact sqrtRemFast_spec N n hN hlt hge hr
  case case4 N n hn1 hn2 hnone l ih =>
    have hn3 : 3 ≤ n.toNat := by
      have := not_le_toNat hn2; rw [two_usize_toNat] at this; lia
    have hlv : l.toNat = n.toNat / 2 := shr1_toNat n
    have hpos : 0 < N.val := by
      have := Nat.two_pow_pos (128 * n.toNat); lia
    have hNn := sqrt_digits_ge N n.toNat (by lia) hge
    have hmax := maxBytes_lt
    have hNb := N.n_le
    have hn2' := shiftLeft1_toNat' n (by lia)
    have hl2 := shiftLeft1_toNat' l (by lia)
    have hh : (n - l).toNat = n.toNat - l.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by lia))
    obtain ⟨vM, nM⟩ := val_slice' N (l <<< 1) (n <<< 1) (by lia)
    rw [hl2, hn2'] at vM
    have hMv : (slice N (l <<< 1) (n <<< 1)).val = N.val / 2 ^ (128 * l.toNat) := by
      rw [vM, show 64 * (l.toNat * 2) = 128 * l.toNat by lia, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by lia))
    obtain ⟨b1, b2⟩ := sqrt_top_bounds (N := N.val) (n := n.toNat) (l := l.toNat) (by lia) hlt hge
    rw [← hh, ← hMv] at b1 b2
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    obtain ⟨hp, hst, hU, hq2, hrest⟩ := hok
    obtain ⟨vt, vr, nt, nr⟩ := ih nM b1 b2 hp
    generalize (sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)).get = p at *
    clear ih
    rw [hMv] at vt vr b2
    rw [hh] at b2
    generalize hM : N.val / 2 ^ (128 * l.toNat) = M at vt vr b2
    have hh1 : 1 ≤ n.toNat - l.toNat := by lia
    -- the root of the top part has at least `64 (n - l)` bits
    have hsq : 2 ^ (64 * (n.toNat - l.toNat) - 1) ≤ p.1.val := by
      rw [vt]; apply le_sqrt_of
      rw [← Nat.pow_add]
      have e2 : 2 ^ (128 * (n.toNat - l.toNat)) = 4 * 2 ^ (128 * (n.toNat - l.toNat) - 2) := by
        rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
      rw [show 64 * (n.toNat - l.toNat) - 1 + (64 * (n.toNat - l.toNat) - 1) =
        128 * (n.toNat - l.toNat) - 2 by lia]
      lia
    have hB : 2 ^ (64 * l.toNat) ≤ 2 * p.1.val := by
      have : 2 ^ (64 * l.toNat) ≤ 2 ^ (64 * (n.toNat - l.toNat) - 1 + 1) :=
        Nat.pow_le_pow_right (by decide) (by lia)
      rw [Nat.pow_succ] at this; lia
    have htpos : 0 < p.1.val := by have := Nat.two_pow_pos (64 * l.toNat); lia
    obtain ⟨sq, su, ss, ns, nq, nu⟩ := sqrtStep_spec N p.1 p.2 l nt htpos (by lia) hst
    generalize (sqrtStep N p.1 p.2 l).get = st at *
    obtain ⟨vU, nU⟩ := val_joinDigits st.2.2 N l hU
    generalize (joinDigits st.2.2 N l).get = U at *
    obtain ⟨vq2, nq2⟩ := mul_spec st.2.1 st.2.1 nq nq hq2
    generalize (mul st.2.1 st.2.1).get = q2 at *
    have hBB : 2 ^ (128 * l.toNat) = 2 ^ (64 * l.toNat) * 2 ^ (64 * l.toNat) := by
      rw [← Nat.pow_add]; congr 1; lia
    rw [hBB] at hM
    rw [su] at vU
    obtain ⟨k₁, k₂, -⟩ := sqrt_step_arith (N := N.val) (B := 2 ^ (64 * l.toNat)) (t := p.1.val)
      (X := p.2.val * 2 ^ (64 * l.toNat) + N.val / 2 ^ (64 * l.toNat) % 2 ^ (64 * l.toNat))
      (U := U.val) (Nat.two_pow_pos _) (by rw [hM]; exact vt) (by rw [hM, vr, vt]) vU hB
    rw [← sq, ← vq2] at k₁ k₂
    by_cases hc : (cmp q2 U != .gt) = true
    · simp only [hc, ↓reduceIte, Res.pure_get]
      obtain ⟨e1, e2⟩ := k₁ ((cmp_ne_gt_iff q2 U nq2 nU).mp hc)
      obtain ⟨vs, nsub⟩ := sub_spec U q2 nU nq2
      exact ⟨by rw [ss, e1, sq], by rw [vs, e2], ns, nsub⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get,
        Res.pure_ok, and_true] at hrest ⊢
      have hlt' : U.val < q2.val := by
        have := fun h => hc ((cmp_ne_gt_iff q2 U nq2 nU).mpr h); lia
      obtain ⟨e1, e2, e3, e4⟩ := k₂ hlt'
      obtain ⟨v1, n1⟩ := val_one
      obtain ⟨vss, nss⟩ := add_spec st.1 st.1 hrest.1
      obtain ⟨vd, nd⟩ := sub_spec _ (ofUInt64 1) nss n1
      obtain ⟨va, na⟩ := add_spec U _ hrest.2
      obtain ⟨vr', nr'⟩ := sub_spec _ q2 na nq2
      obtain ⟨vs1, ns1⟩ := sub_spec st.1 (ofUInt64 1) ns n1
      refine ⟨by rw [vs1, v1, ss, e1, sq], ?_, ns1, nr'⟩
      rw [vr', va, vd, vss, v1, ss, e2, sq]
      lia

public theorem sqrtTop_spec (N : BigNat) (n : USize) (hN : N.IsNorm) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hok : (sqrtTop N n).ok) :
    (sqrtTop N n).get.val = Nat.sqrt N.val ∧ (sqrtTop N n).get.IsNorm := by
  revert hok
  unfold sqrtTop
  split
  · next hn =>
    intro _
    obtain ⟨hg, hv⟩ := sqrt_base1 N n hN hlt hge hn
    obtain ⟨s1, -⟩ := sqrtRem2_spec _ _ hg
    rw [hv] at s1
    obtain ⟨v1, n1⟩ := val_ofUInt64 (sqrtRem2 (getOr0 N 1) (getOr0 N 0)).1
    exact ⟨by rw [Res.pure_get, v1, s1], n1⟩
  · split
    · next hn1 hn =>
      intro _
      obtain ⟨hg, hv⟩ := sqrt_base2 N n hN hlt hge hn1 hn
      obtain ⟨s1, -⟩ := sqrtRem4_spec _ _ _ _ hg hv
      simp only [Res.pure_get]
      generalize sqrtRem4 (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0) = p at s1 ⊢
      obtain ⟨v1, n1⟩ := val_ofWords2 p.s0 p.s1
      exact ⟨by rw [v1, ← s1]; lia, n1⟩
    · next hn1 hn2 =>
      split
      · next r hr =>
        intro _
        simp only [Res.pure_get]
        exact sqrtTopFast_spec N n hN hlt hge hr
      · next hnone =>
        simp only [Res.bind_get, Res.bind_ok]
        intro ⟨hp, hst, hrest⟩
        have hn3 : 3 ≤ n.toNat := by
          have := not_le_toNat hn2; rw [two_usize_toNat] at this; lia
        have hn1' : (n - 1).toNat = n.toNat - 1 := toNat_pred (by lia)
        have hlv : ((n - 1) >>> 1).toNat = (n.toNat - 1) / 2 := by rw [shr1_toNat, hn1']
        generalize (n - 1) >>> 1 = l at *
        have hpos : 0 < N.val := by
          have := Nat.two_pow_pos (128 * n.toNat); lia
        have hNn := sqrt_digits_ge N n.toNat (by lia) hge
        have hmax := maxBytes_lt
        have hNb := N.n_le
        have hn2' := shiftLeft1_toNat' n (by lia)
        have hl2 := shiftLeft1_toNat' l (by lia)
        have hh : (n - l).toNat = n.toNat - l.toNat :=
          USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by lia))
        obtain ⟨vM, nM⟩ := val_slice' N (l <<< 1) (n <<< 1) (by lia)
        rw [hl2, hn2'] at vM
        have hMv : (slice N (l <<< 1) (n <<< 1)).val = N.val / 2 ^ (128 * l.toNat) := by
          rw [vM, show 64 * (l.toNat * 2) = 128 * l.toNat by lia, Nat.mod_eq_of_lt]
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by lia))
        obtain ⟨b1, b2⟩ := sqrt_top_bounds (N := N.val) (n := n.toNat) (l := l.toNat) (by lia) hlt hge
        rw [← hh, ← hMv] at b1 b2
        obtain ⟨vt, vr, nt, nr⟩ := sqrtRemRec_spec _ _ nM b1 b2 hp
        generalize (sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)).get = p at *
        rw [hMv] at vt vr b2
        rw [hh] at b2
        generalize hM : N.val / 2 ^ (128 * l.toNat) = M at vt vr b2
        have hh1 : 1 ≤ n.toNat - l.toNat := by lia
        have hsq : 2 ^ (64 * (n.toNat - l.toNat) - 1) ≤ p.1.val := by
          rw [vt]; apply le_sqrt_of
          rw [← Nat.pow_add]
          have e2 : 2 ^ (128 * (n.toNat - l.toNat)) = 4 * 2 ^ (128 * (n.toNat - l.toNat) - 2) := by
            rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
          rw [show 64 * (n.toNat - l.toNat) - 1 + (64 * (n.toNat - l.toNat) - 1) =
            128 * (n.toNat - l.toNat) - 2 by lia]
          lia
        have hB : 2 ^ (64 * l.toNat) ≤ 2 * p.1.val := by
          have : 2 ^ (64 * l.toNat) ≤ 2 ^ (64 * (n.toNat - l.toNat) - 1 + 1) :=
            Nat.pow_le_pow_right (by decide) (by lia)
          rw [Nat.pow_succ] at this; lia
        have htpos : 0 < p.1.val := by have := Nat.two_pow_pos (64 * l.toNat); lia
        obtain ⟨sq, su, ss, ns, nq, nu⟩ := sqrtStep_spec N p.1 p.2 l nt htpos (by lia) hst
        generalize (sqrtStep N p.1 p.2 l).get = st at *
        have hBB : 2 ^ (128 * l.toNat) = 2 ^ (64 * l.toNat) * 2 ^ (64 * l.toNat) := by
          rw [← Nat.pow_add]; congr 1; lia
        rw [hBB] at hM
        obtain ⟨k₁, k₂, k₃⟩ := sqrt_step_arith (N := N.val) (B := 2 ^ (64 * l.toNat)) (t := p.1.val)
          (X := p.2.val * 2 ^ (64 * l.toNat) + N.val / 2 ^ (64 * l.toNat) % 2 ^ (64 * l.toNat))
          (U := st.2.2.val * 2 ^ (64 * l.toNat) + N.val % 2 ^ (64 * l.toNat)) (Nat.two_pow_pos _)
          (by rw [hM]; exact vt) (by rw [hM, vr, vt]) (by rw [su]) hB
        rw [← sq] at k₁ k₂ k₃
        rw [← su] at k₃
        by_cases hc : l < st.2.2.usize
        · simp only [hc, ↓reduceIte, Res.pure_get]
          have hun : l.toNat + 1 ≤ st.2.2.n := by
            have := USize.lt_iff_toNat_lt.mp hc; rw [st.2.2.usize_toNat] at this; lia
          have hu := st.2.2.pow_le_val nu (by lia)
          have : 2 ^ (64 * l.toNat) ≤ 2 ^ (64 * (st.2.2.n - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
          exact ⟨by rw [ss, (k₁ (k₃ (by lia))).1, sq], ns⟩
        · simp only [hc, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
            at hrest ⊢
          obtain ⟨hU, hq2⟩ := hrest
          obtain ⟨vU, nU⟩ := val_joinDigits st.2.2 N l hU
          generalize (joinDigits st.2.2 N l).get = U at *
          obtain ⟨vq2, nq2⟩ := mul_spec st.2.1 st.2.1 nq nq hq2
          generalize (mul st.2.1 st.2.1).get = q2 at *
          rw [← vU, ← vq2] at k₁ k₂
          by_cases hc2 : (cmp q2 U != .gt) = true
          · simp only [hc2, ↓reduceIte]
            exact ⟨by rw [ss, (k₁ ((cmp_ne_gt_iff q2 U nq2 nU).mp hc2)).1, sq], ns⟩
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            have hlt' : U.val < q2.val := by
              have := fun h => hc2 ((cmp_ne_gt_iff q2 U nq2 nU).mpr h); lia
            obtain ⟨e1, -⟩ := k₂ hlt'
            obtain ⟨v1, n1⟩ := val_one
            obtain ⟨vs1, ns1⟩ := sub_spec st.1 (ofUInt64 1) ns n1
            exact ⟨by rw [vs1, v1, ss, e1, sq], ns1⟩

public theorem seven_usize_mod : (7 : USize).toNat % System.Platform.numBits = 7 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem usize_shr7 (x : USize) : (x >>> 7).toNat = x.toNat / 128 := by
  rw [USize.toNat_shiftRight, seven_usize_mod, Nat.shiftRight_eq_div_pow]

public theorem usize_shl7 (x : USize) (h : x.toNat * 128 < USize.size) : (x <<< 7).toNat = x.toNat * 128 := by
  rw [USize.toNat_shiftLeft, seven_usize_mod, Nat.shiftLeft_eq, ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt h]

public theorem usize_add127 (x : USize) (h : x.toNat + 127 < USize.size) : (x + 127).toNat = x.toNat + 127 := by
  have e : (127 : USize).toNat = 127 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  rw [USize.toNat_add, e, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

/-! ## Memory -/

public theorem one_le_n_of_pos (t : BigNat) (h : 0 < t.val) : 1 ≤ t.n := by
  rcases Nat.eq_zero_or_pos t.n with h0 | h0
  · have := t.val_lt; rw [h0] at this; simp at this; lia
  · exact h0

/-- `r B + m < 2 T B` for `r ≤ 2 t`, `t < T` and `m < B`. -/
public theorem join_bound {r t m B T : Nat} (hrt : r ≤ 2 * t) (htT : t < T) (hm : m < B) :
    r * B + m < 2 * T * B :=
  calc r * B + m < (r + 1) * B := by rw [Nat.add_mul, Nat.one_mul]; lia
    _ ≤ 2 * T * B := Nat.mul_le_mul_right B (by lia)

/-- `joinDigits` of `hi ≤ 2 t` has at most `t.n + l + 1` digits. -/
public theorem n_joinDigits_le (hi lo t : BigNat) (l : USize) (hhi : hi.val ≤ 2 * t.val)
    (hok : (joinDigits hi lo l).ok) : (joinDigits hi lo l).get.n ≤ t.n + l.toNat + 1 := by
  obtain ⟨v, n⟩ := val_joinDigits hi lo l hok
  refine BigNat.n_le_of_val_lt _ n _ ?_
  rw [v]
  refine Nat.lt_of_lt_of_le
    (join_bound hhi t.val_lt (Nat.mod_lt _ (Nat.two_pow_pos (64 * l.toNat)))) ?_
  rw [show 64 * (t.n + l.toNat + 1) = 1 + 64 * t.n + 64 * l.toNat + 63 by lia, Nat.pow_add,
    Nat.pow_add, Nat.pow_add, Nat.pow_one]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

/-- `x / t / 2 < 2 B` for `x < (2 t + 1) B`. -/
public theorem quot_bound {x t B : Nat} (ht : 0 < t) (hx : x < (2 * t + 1) * B) : x / t / 2 < 2 * B := by
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by lia)]
  have : (2 * t + 1) * B ≤ (4 * t) * B := Nat.mul_le_mul_right B (by lia)
  have e : 2 * B * (t * 2) = (4 * t) * B := by grind
  lia

public theorem sqrtStep_tail_ok (t q u : BigNat) (l : USize) (hq : q.n ≤ l.toNat + 1) (ht1 : 1 ≤ t.n)
    (hfit : (t.n + l.toNat + 1) * 8 ≤ maxBytes) :
    (if q.usize ≤ l then (do let s ← joinDigits t q l; pure (s, q, u))
      else (do let z ← shiftDigits t l; let s ← add z q; pure (s, q, u)) : Res _).ok := by
  split
  · simp only [Res.bind_ok, Res.pure_ok, and_true]
    exact joinDigits_ok t q l (by lia)
  · simp only [Res.bind_ok, Res.pure_ok, and_true]
    have hz := shiftDigits_ok t l (by lia)
    refine ⟨hz, add_ok _ _ ?_⟩
    have := (val_shiftDigits t l hz).2
    have : max (shiftDigits t l).get.n q.n ≤ t.n + l.toNat := Nat.max_le.mpr ⟨by lia, by lia⟩
    lia

/-- The quotient, remainder and root of `sqrtStep` for `r ≤ 2 t`. -/
public theorem sqrtStep_sizes (N t r : BigNat) (l : USize) (ht : t.IsNorm) (htpos : 0 < t.val)
    (hrt : r.val ≤ 2 * t.val) (hl : l.toNat * 2 < USize.size) (hok : (sqrtStep N t r l).ok) :
    (sqrtStep N t r l).get.2.1.n ≤ l.toNat + 1 ∧ (sqrtStep N t r l).get.2.2.val < 2 * t.val ∧
      (sqrtStep N t r l).get.1.val < 2 * 2 ^ (64 * (t.n + l.toNat)) := by
  obtain ⟨sq, su, ss, -, nq, -⟩ := sqrtStep_spec N t r l ht htpos hl hok
  generalize (sqrtStep N t r l).get = st at *
  have hTB : 2 ^ (64 * (t.n + l.toNat)) = 2 ^ (64 * t.n) * 2 ^ (64 * l.toNat) := by
    rw [Nat.mul_add, Nat.pow_add]
  have htT := t.val_lt
  have ht1 := one_le_n_of_pos t htpos
  have hT1 : 1 ≤ 2 ^ (64 * t.n) := Nat.one_le_two_pow
  rw [hTB]
  generalize 2 ^ (64 * t.n) = T at *
  have hlq : 2 * 2 ^ (64 * l.toNat) ≤ 2 ^ (64 * (l.toNat + 1)) := by
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
  generalize hB : 2 ^ (64 * l.toNat) = B at *
  have hBpos : 0 < B := by rw [← hB]; exact Nat.two_pow_pos _
  have hm := Nat.mod_lt (N.val / B) hBpos
  generalize N.val / B % B = m at *
  have hX : r.val * B + m < (2 * t.val + 1) * B :=
    calc r.val * B + m < (r.val + 1) * B := by rw [Nat.add_mul, Nat.one_mul]; lia
      _ ≤ (2 * t.val + 1) * B := Nat.mul_le_mul_right B (by lia)
  have hq : st.2.1.val < 2 * B := by
    rw [sq, (divmod_two_mul _ _ htpos).1]
    exact quot_bound htpos hX
  refine ⟨st.2.1.n_le_of_val_lt nq _ (by lia), by rw [su]; exact Nat.mod_lt _ (by lia), ?_⟩
  rw [ss]
  have h1 : (t.val + 1) * B ≤ T * B := Nat.mul_le_mul_right B htT
  have h2 : B ≤ T * B := Nat.le_mul_of_pos_left B (by lia)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have e : 2 * (T * B) = 2 * T * B := by rw [Nat.mul_assoc]
  lia

/-- `sqrtStep` does not run out of memory for `r ≤ 2 t` if `t.n + l + 2` digits fit. -/
public theorem sqrtStep_ok (N t r : BigNat) (l : USize) (ht : t.IsNorm) (hr : r.IsNorm)
    (htpos : 0 < t.val) (hrt : r.val ≤ 2 * t.val)
    (hfit : (t.n + l.toNat + 2) * 8 ≤ maxBytes) : (sqrtStep N t r l).ok := by
  have ht1 := one_le_n_of_pos t htpos
  have hrn : r.n ≤ t.n + 1 := r.n_le_of_val_lt hr _ (by
    rw [Nat.mul_add, Nat.pow_add]
    have := t.val_lt
    have : 2 * 2 ^ (64 * t.n) ≤ 2 ^ (64 * t.n) * 2 ^ 64 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
    lia)
  unfold sqrtStep
  simp only [Res.bind_ok]
  have hx := joinDigits_ok r (slice N l (l <<< 1)) l (by lia)
  refine ⟨hx, ?_⟩
  have hxn := n_joinDigits_le r (slice N l (l <<< 1)) t l hrt hx
  obtain ⟨vx, nx⟩ := val_joinDigits _ _ _ hx
  generalize (joinDigits r (slice N l (l <<< 1)) l).get = x at *
  have hd := sqrtDivMod_ok x t nx ht (by lia)
  refine ⟨hd, ?_⟩
  obtain ⟨vq, vr, nq, nr⟩ := sqrtDivMod_spec x t nx ht hd
  generalize (sqrtDivMod x t).get = d at *
  have hX : x.val < (2 * t.val + 1) * 2 ^ (64 * l.toNat) := by
    rw [vx]
    have := Nat.mod_lt (slice N l (l <<< 1)).val (Nat.two_pow_pos (64 * l.toNat))
    calc r.val * 2 ^ (64 * l.toNat) + _ < (r.val + 1) * 2 ^ (64 * l.toNat) := by
          rw [Nat.add_mul, Nat.one_mul]; lia
      _ ≤ (2 * t.val + 1) * 2 ^ (64 * l.toNat) := Nat.mul_le_mul_right _ (by lia)
  obtain ⟨q1, q2⟩ := val_shiftRight d.1 1
  simp only [USize.toNat_one, Nat.pow_one] at q1
  have hqn : (shiftRight d.1 1).n ≤ l.toNat + 1 := (shiftRight d.1 1).n_le_of_val_lt q2 _ (by
    rw [q1, vq]
    have := quot_bound htpos hX
    have : 2 * 2 ^ (64 * l.toNat) ≤ 2 ^ (64 * (l.toNat + 1)) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
    lia)
  have hd2 : d.2.n ≤ t.n := BigNat.n_le_of_val_le t d.2 nr (by
    rw [vr]; exact Nat.le_of_lt (Nat.mod_lt _ htpos))
  by_cases ho : (low64 d.1 &&& 1 == 1) = true
  · simp only [ho, ↓reduceIte, Res.bind_ok]
    have : max d.2.n t.n ≤ t.n := Nat.max_le.mpr ⟨hd2, Nat.le_refl _⟩
    exact ⟨add_ok _ _ (by lia), sqrtStep_tail_ok _ _ _ _ hqn ht1 (by lia)⟩
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, Res.bind_ok, Res.pure_get, Res.pure_ok, true_and]
    exact sqrtStep_tail_ok _ _ _ _ hqn ht1 (by lia)

/-- A root of `M < 2^(128 h)` has at most `h` digits. -/
public theorem sqrt_n_le (t : BigNat) (ht : t.IsNorm) {M h : Nat} (hv : t.val = Nat.sqrt M)
    (hM : M < 2 ^ (128 * h)) : t.n ≤ h := by
  refine t.n_le_of_val_lt ht h (Nat.lt_of_not_le fun hle => ?_)
  have h1 := Nat.mul_le_mul hle hle
  have h2 := Nat.sqrt_le M
  rw [← Nat.pow_add, show 64 * h + 64 * h = 128 * h by lia, hv] at h1
  lia

/-- One level `n`, `l` of the recursion, on the root `t` and remainder `r` of `M`: `sqrtStep` does
not run out of memory, and the sizes of its results. -/
public theorem sqrt_level_ok (N t r : BigNat) (n l : USize) (ht : t.IsNorm) (hr : r.IsNorm)
    {M : Nat} (hvt : t.val = Nat.sqrt M) (hvr : r.val = M - Nat.sqrt M * Nat.sqrt M)
    (hM : M < 2 ^ (128 * (n.toNat - l.toNat))) (htpos : 0 < t.val) (hln : l.toNat * 2 ≤ n.toNat)
    (hn3 : 3 ≤ n.toNat) (hfit : n.toNat * 16 ≤ maxBytes) :
    (sqrtStep N t r l).ok ∧ (sqrtStep N t r l).get.2.2.n + l.toNat ≤ n.toNat + 1 ∧
      (sqrtStep N t r l).get.2.1.n ≤ l.toNat + 1 ∧
      (sqrtStep N t r l).get.1.val < 2 * 2 ^ (64 * n.toNat) ∧
      (sqrtStep N t r l).get.2.2.val ≤ 2 * t.val ∧ t.n + l.toNat ≤ n.toNat := by
  have hmax := maxBytes_lt
  have htn := sqrt_n_le t ht hvt hM
  have hrt : r.val ≤ 2 * t.val := by rw [hvr, hvt]; exact sqrt_rem_le M
  have hst := sqrtStep_ok N t r l ht hr htpos hrt (by lia)
  obtain ⟨-, -, -, -, -, nu⟩ := sqrtStep_spec N t r l ht htpos (by lia) hst
  obtain ⟨hq, hu, hs⟩ := sqrtStep_sizes N t r l ht htpos hrt (by lia) hst
  have hun : (sqrtStep N t r l).get.2.2.n ≤ t.n + 1 := BigNat.n_le_of_val_lt _ nu _ (by
    have := t.val_lt
    have : 2 * 2 ^ (64 * t.n) ≤ 2 ^ (64 * (t.n + 1)) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
    lia)
  have hs' : (sqrtStep N t r l).get.1.val < 2 * 2 ^ (64 * n.toNat) :=
    Nat.lt_of_lt_of_le hs (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by lia)))
  exact ⟨hst, by lia, hq, hs', by lia, by lia⟩

public theorem two_pow_succ_le (k : Nat) : 2 * 2 ^ (64 * k) ≤ 2 ^ (64 * (k + 1)) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)

/-- `sqrtRemRec` does not run out of memory if `2 n` digits fit. -/
public theorem sqrtRemRec_ok (N : BigNat) (n : USize) (hN : N.IsNorm) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hfit : n.toNat * 16 ≤ maxBytes) : (sqrtRemRec N n).ok := by
  fun_induction sqrtRemRec N n
  case case1 => trivial
  case case2 => trivial
  case case3 => trivial
  case case4 N n hn1 hn2 hnone l ih =>
    have hn3 : 3 ≤ n.toNat := by
      have := not_le_toNat hn2; rw [two_usize_toNat] at this; lia
    have hlv : l.toNat = n.toNat / 2 := shr1_toNat n
    have hmax := maxBytes_lt
    have hNb := N.n_le
    have hn2' := shiftLeft1_toNat' n (by lia)
    have hl2 := shiftLeft1_toNat' l (by lia)
    have hh : (n - l).toNat = n.toNat - l.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by lia))
    obtain ⟨vM, nM⟩ := val_slice' N (l <<< 1) (n <<< 1) (by lia)
    rw [hl2, hn2'] at vM
    have hMv : (slice N (l <<< 1) (n <<< 1)).val = N.val / 2 ^ (128 * l.toNat) := by
      rw [vM, show 64 * (l.toNat * 2) = 128 * l.toNat by lia, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by lia))
    obtain ⟨b1, b2⟩ := sqrt_top_bounds (N := N.val) (n := n.toNat) (l := l.toNat) (by lia) hlt hge
    rw [← hh, ← hMv] at b1 b2
    simp only [Res.bind_ok]
    have hp := ih nM b1 b2 (by rw [hh]; lia)
    refine ⟨hp, ?_⟩
    obtain ⟨vt, vr, nt, nr⟩ := sqrtRemRec_spec _ _ nM b1 b2 hp
    generalize (sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)).get = p at *
    clear ih
    rw [hMv] at vt vr b1 b2
    rw [hh] at b1 b2
    generalize hM : N.val / 2 ^ (128 * l.toNat) = M at vt vr b1 b2
    have hh1 : 1 ≤ n.toNat - l.toNat := by lia
    have hsq : 2 ^ (64 * (n.toNat - l.toNat) - 1) ≤ p.1.val := by
      rw [vt]; apply le_sqrt_of
      rw [← Nat.pow_add]
      have e2 : 2 ^ (128 * (n.toNat - l.toNat)) = 4 * 2 ^ (128 * (n.toNat - l.toNat) - 2) := by
        rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
      rw [show 64 * (n.toNat - l.toNat) - 1 + (64 * (n.toNat - l.toNat) - 1) =
        128 * (n.toNat - l.toNat) - 2 by lia]
      lia
    have htpos : 0 < p.1.val := by
      have := Nat.two_pow_pos (64 * (n.toNat - l.toNat) - 1); lia
    obtain ⟨hst, hun, hqn, hs, hut, -⟩ :=
      sqrt_level_ok N p.1 p.2 n l nt nr vt vr b1 htpos (by lia) hn3 hfit
    refine ⟨hst, ?_⟩
    obtain ⟨-, -, -, ns, nq, -⟩ := sqrtStep_spec N p.1 p.2 l nt htpos (by lia) hst
    generalize (sqrtStep N p.1 p.2 l).get = st at *
    have hU := joinDigits_ok st.2.2 N l (by lia)
    refine ⟨hU, ?_⟩
    have hUn := n_joinDigits_le st.2.2 N p.1 l hut hU
    have := sqrt_n_le p.1 nt vt b1
    generalize (joinDigits st.2.2 N l).get = U at *
    have hq2 := mul_ok st.2.1 st.2.1 nq nq (by lia)
    refine ⟨hq2, ?_⟩
    generalize (mul st.2.1 st.2.1).get = q2 at *
    split
    · trivial
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      have hk := two_pow_succ_le n.toNat
      have hsn : st.1.n ≤ n.toNat + 1 := st.1.n_le_of_val_lt ns _ (by lia)
      have ha1 := add_ok st.1 st.1 (by rw [Nat.max_self]; lia)
      refine ⟨ha1, ?_⟩
      obtain ⟨vss, nss⟩ := add_spec st.1 st.1 ha1
      have hk2 := two_pow_succ_le (n.toNat + 1)
      have hssn : (add st.1 st.1).get.n ≤ n.toNat + 1 :=
        BigNat.n_le_of_val_lt _ nss _ (by rw [vss]; lia)
      obtain ⟨vsub, nsub⟩ := sub_spec (add st.1 st.1).get (ofUInt64 1) nss val_one.2
      have hsubn := BigNat.n_le_of_val_le (add st.1 st.1).get _ nsub (by rw [vsub]; lia)
      have : max U.n (sub (add st.1 st.1).get (ofUInt64 1)).n ≤ n.toNat + 1 :=
        Nat.max_le.mpr ⟨by lia, by lia⟩
      exact add_ok _ _ (by lia)

/-- `sqrtTop` does not run out of memory if `2 n` digits fit. -/
public theorem sqrtTop_ok (N : BigNat) (n : USize) (hlt : N.val < 2 ^ (128 * n.toNat))
    (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val) (hfit : n.toNat * 16 ≤ maxBytes) : (sqrtTop N n).ok := by
  unfold sqrtTop
  split
  · trivial
  · split
    · trivial
    · next hn1 hn2 =>
      split
      · trivial
      · next hnone =>
        simp only [Res.bind_ok]
        have hn3 : 3 ≤ n.toNat := by
          have := not_le_toNat hn2; rw [two_usize_toNat] at this; lia
        have hn1' : (n - 1).toNat = n.toNat - 1 := toNat_pred (by lia)
        have hlv : ((n - 1) >>> 1).toNat = (n.toNat - 1) / 2 := by rw [shr1_toNat, hn1']
        generalize (n - 1) >>> 1 = l at *
        have hmax := maxBytes_lt
        have hNb := N.n_le
        have hn2' := shiftLeft1_toNat' n (by lia)
        have hl2 := shiftLeft1_toNat' l (by lia)
        have hh : (n - l).toNat = n.toNat - l.toNat :=
          USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by lia))
        obtain ⟨vM, nM⟩ := val_slice' N (l <<< 1) (n <<< 1) (by lia)
        rw [hl2, hn2'] at vM
        have hMv : (slice N (l <<< 1) (n <<< 1)).val = N.val / 2 ^ (128 * l.toNat) := by
          rw [vM, show 64 * (l.toNat * 2) = 128 * l.toNat by lia, Nat.mod_eq_of_lt]
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by lia))
        obtain ⟨b1, b2⟩ := sqrt_top_bounds (N := N.val) (n := n.toNat) (l := l.toNat) (by lia) hlt hge
        rw [← hh, ← hMv] at b1 b2
        have hp := sqrtRemRec_ok _ _ nM b1 b2 (by rw [hh]; lia)
        refine ⟨hp, ?_⟩
        obtain ⟨vt, vr, nt, nr⟩ := sqrtRemRec_spec _ _ nM b1 b2 hp
        generalize (sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)).get = p at *
        rw [hMv] at vt vr b1 b2
        rw [hh] at b1 b2
        generalize hM : N.val / 2 ^ (128 * l.toNat) = M at vt vr b1 b2
        have hh1 : 1 ≤ n.toNat - l.toNat := by lia
        have hsq : 2 ^ (64 * (n.toNat - l.toNat) - 1) ≤ p.1.val := by
          rw [vt]; apply le_sqrt_of
          rw [← Nat.pow_add]
          have e2 : 2 ^ (128 * (n.toNat - l.toNat)) = 4 * 2 ^ (128 * (n.toNat - l.toNat) - 2) := by
            rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; congr 1; lia
          rw [show 64 * (n.toNat - l.toNat) - 1 + (64 * (n.toNat - l.toNat) - 1) =
            128 * (n.toNat - l.toNat) - 2 by lia]
          lia
        have htpos : 0 < p.1.val := by
          have := Nat.two_pow_pos (64 * (n.toNat - l.toNat) - 1); lia
        obtain ⟨hst, hun, hqn, -, -, -⟩ :=
          sqrt_level_ok N p.1 p.2 n l nt nr vt vr b1 htpos (by lia) hn3 hfit
        refine ⟨hst, ?_⟩
        obtain ⟨-, -, -, -, nq, -⟩ := sqrtStep_spec N p.1 p.2 l nt htpos (by lia) hst
        generalize (sqrtStep N p.1 p.2 l).get = st at *
        split
        · trivial
        · simp only [Res.bind_ok, Res.pure_ok, and_true]
          exact ⟨joinDigits_ok _ _ _ (by lia), mul_ok _ _ nq nq (by lia)⟩

public theorem maxBytes_mod_sixteen : maxBytes % 16 = 0 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

/-- The facts about the normalizing shift of `sqrtBig`: `a * 4^c` has `2 n` digits, with one of
the top two bits set, and fits into a buffer of `2 n` digits. -/
public theorem sqrtBig_shift (a : BigNat) (ha : a.IsNorm) (hn3 : 3 ≤ a.n) :
    ((((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1 <<< 1).toNat =
        ((((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1).toNat * 2 ∧
      (((bitLen a + 127) >>> 7) <<< 1).toNat = ((bitLen a + 127) >>> 7).toNat * 2 ∧
      a.n + ((((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1 <<< 1).toNat / 64 ≤
        (((bitLen a + 127) >>> 7) <<< 1).toNat ∧
      (((bitLen a + 127) >>> 7) <<< 1).toNat * 8 ≤ maxBytes ∧
      a.val * 2 ^ (((((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1).toNat * 2) <
        2 ^ (128 * ((bitLen a + 127) >>> 7).toNat) ∧
      2 ^ (128 * ((bitLen a + 127) >>> 7).toNat) ≤
        4 * (a.val * 2 ^ (((((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1).toNat * 2)) := by
  have hpos : 0 < a.val := by
    have := a.pow_le_val ha (by lia); have := Nat.two_pow_pos (64 * (a.n - 1)); lia
  obtain ⟨b1, b2, b3, b4⟩ := bitLen_facts a ha hpos
  have b5 : 64 * (a.n - 1) < (bitLen a).toNat := by
    have := Nat.lt_of_le_of_lt (a.pow_le_val ha (by lia)) b3
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  have hmax := maxBytes_lt'
  have hna := a.n_le
  have h16 := maxBytes_mod_sixteen
  generalize bitLen a = bits at *
  -- Keep the kernel from unfolding `maxBytes` when it checks the `lia` proofs below.
  generalize maxBytes = M at *
  have hb127 := usize_add127 bits (by lia)
  have hn : ((bits + 127) >>> 7).toNat = (bits.toNat + 127) / 128 := by rw [usize_shr7, hb127]
  generalize (bits + 127) >>> 7 = n at *
  have hn7 := usize_shl7 n (by lia)
  have hsub : (n <<< 7 - bits).toNat = n.toNat * 128 - bits.toNat := by
    rw [USize.toNat_sub_of_le (n <<< 7) bits (USize.le_iff_toNat_le.mpr (by rw [hn7]; lia)), hn7]
  have hc : ((n <<< 7 - bits) >>> 1).toNat = (n.toNat * 128 - bits.toNat) / 2 := by
    rw [shr1_toNat, hsub]
  generalize (n <<< 7 - bits) >>> 1 = c at *
  have hc2 := shiftLeft1_toNat' c (by lia)
  have hn2 := shiftLeft1_toNat' n (by lia)
  refine ⟨hc2, hn2, by rw [hc2, hn2]; lia, by rw [hn2]; lia, ?_, ?_⟩
  · calc a.val * 2 ^ (c.toNat * 2) < 2 ^ bits.toNat * 2 ^ (c.toNat * 2) :=
          Nat.mul_lt_mul_of_pos_right b3 (Nat.two_pow_pos _)
      _ = 2 ^ (bits.toNat + c.toNat * 2) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (128 * n.toNat) := Nat.pow_le_pow_right (by decide) (by lia)
  · calc 2 ^ (128 * n.toNat) ≤ 2 ^ (2 + (bits.toNat - 1 + c.toNat * 2)) :=
          Nat.pow_le_pow_right (by decide) (by lia)
      _ = 4 * (2 ^ (bits.toNat - 1) * 2 ^ (c.toNat * 2)) := by
          rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 4 * (a.val * 2 ^ (c.toNat * 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b4)

public theorem sqrtBig_spec (a : BigNat) (ha : a.IsNorm) (hok : (sqrtBig a).ok) :
    (sqrtBig a).get.val = Nat.sqrt a.val ∧ (sqrtBig a).get.IsNorm := by
  revert hok
  unfold sqrtBig
  have hau := a.usize_toNat
  split
  · next h =>
    intro _
    have hn : a.n ≤ 1 := by have := USize.le_iff_toNat_le.mp h; simp at this; lia
    have hv : a.val < 2 ^ 64 := Nat.lt_of_lt_of_le a.val_lt (Nat.pow_le_pow_right (by decide) (by lia))
    obtain ⟨v, n⟩ := val_ofUInt64 (isqrtWord (low64 a))
    exact ⟨by rw [Res.pure_get, v, isqrtWord_spec, low64_spec, Nat.mod_eq_of_lt hv], n⟩
  split
  · next h1 h =>
    intro _
    have hn : a.n = 2 := by
      have := USize.le_iff_toNat_le.mp h; have := not_le_toNat h1
      rw [two_usize_toNat] at *; simp at *; lia
    have hv := a.val_two (by lia)
    have hd1 : a.digit 1 ≠ 0 := by
      rcases ha with h0 | h0
      · lia
      · rw [hn] at h0; exact h0
    have hg : getOr0 a 1 ≠ 0 := by
      intro e; apply hd1; rw [← USize.toNat_one, ← getOr0_toNat, e]; rfl
    obtain ⟨v, n⟩ := val_ofUInt64 (sqrtWords2 (getOr0 a 1) (getOr0 a 0))
    refine ⟨?_, n⟩
    rw [Res.pure_get, v, sqrtWords2_spec _ _ hg, getOr0_toNat, getOr0_toNat, USize.toNat_one,
      USize.toNat_zero, hv]
    congr 1; lia
  · next h1 h2 =>
    simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
    intro ⟨hsl, htop⟩
    have hn3 : 3 ≤ a.n := by have := not_le_toNat h2; rw [two_usize_toNat] at this; lia
    obtain ⟨hc2, hn2, -, -, hA1, hA2⟩ := sqrtBig_shift a ha hn3
    generalize (((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1 = c at *
    generalize (bitLen a + 127) >>> 7 = n at *
    obtain ⟨vA, nA⟩ := val_shiftLeftIn a (c <<< 1) (n <<< 1) (by
      rw [hc2, hn2, show 64 * (n.toNat * 2) = 128 * n.toNat by lia]; exact hA1) hsl
    rw [hc2] at vA
    generalize (shiftLeftIn a (c <<< 1) (n <<< 1)).get = A at *
    rw [← vA] at hA1 hA2
    obtain ⟨vt, nt⟩ := sqrtTop_spec A n nA hA1 hA2 htop
    obtain ⟨vs, ns⟩ := val_shiftRight (sqrtTop A n).get c
    refine ⟨?_, ns⟩
    rw [vs, vt, vA, Nat.mul_comm c.toNat 2, sqrt_mul_four_pow]

/-- `sqrtBig` never runs out of memory. -/
public theorem sqrtBig_ok (a : BigNat) (ha : a.IsNorm) : (sqrtBig a).ok := by
  unfold sqrtBig
  have hau := a.usize_toNat
  split
  · trivial
  split
  · trivial
  · next h1 h2 =>
    simp only [Res.bind_ok, Res.pure_ok, and_true]
    have hn3 : 3 ≤ a.n := by have := not_le_toNat h2; rw [two_usize_toNat] at this; lia
    obtain ⟨hc2, hn2, hfit1, hfit2, hA1, hA2⟩ := sqrtBig_shift a ha hn3
    generalize (((bitLen a + 127) >>> 7) <<< 7 - bitLen a) >>> 1 = c at *
    generalize (bitLen a + 127) >>> 7 = n at *
    have hsl := shiftLeftIn_ok a (c <<< 1) (n <<< 1) hfit1 hfit2
    refine ⟨hsl, ?_⟩
    obtain ⟨vA, nA⟩ := val_shiftLeftIn a (c <<< 1) (n <<< 1) (by
      rw [hc2, hn2, show 64 * (n.toNat * 2) = 128 * n.toNat by lia]; exact hA1) hsl
    rw [hc2] at vA
    generalize (shiftLeftIn a (c <<< 1) (n <<< 1)).get = A at *
    rw [← vA] at hA1 hA2
    exact sqrtTop_ok A n hA1 hA2 (by rw [hn2] at hfit2; lia)

end Lean.Runtime.Big
