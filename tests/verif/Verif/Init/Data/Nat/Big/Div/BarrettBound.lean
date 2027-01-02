module

/-! The error bound of Barrett's estimate of a block of quotient digits, as `muBlock` computes it. -/

namespace Lean.Runtime.Big

theorem barrett_abs (blk v x vh S H D β rt qq : Nat)
    (hH2 : 4 ≤ H) (hHβ : 2 * H + 5 ≤ H * β) (hSH : S * H = D * β)
    (hvlo : S * H ≤ 2 * v) (hvhi : v < S * H) (hvh1 : vh * S ≤ v) (hvh2 : v < (vh + 1) * S)
    (hvhH : H ≤ 2 * vh)
    (hx1 : x * vh ≤ H * H + 2 * vh) (hx2 : H * H < (x + 3) * vh) (hblk : blk < v * H)
    (hrt1 : rt * D ≤ blk) (hrt2 : blk < (rt + 1) * D)
    (hq1 : qq * (H * β) ≤ rt * x) (hq2 : rt * x < (qq + 1) * (H * β)) :
    qq * v ≤ blk + 10 * v ∧ blk < qq * v + 10 * v := by
  have hH0 : 0 < H := by lia
  have hvh0 : 0 < vh := by lia
  have hvhlt : vh < H := Nat.lt_of_mul_lt_mul_right (a := S) (by grind)
  -- upper bound
  have u1 : qq * vh * S * (H * H) ≤ blk * (H * H) + blk * (2 * vh) := by
    calc qq * vh * S * (H * H) = qq * (H * β) * (D * vh) := by grind
      _ ≤ rt * x * (D * vh) := Nat.mul_le_mul_right _ hq1
      _ = (rt * D) * (x * vh) := by grind
      _ ≤ blk * (H * H + 2 * vh) := Nat.mul_le_mul hrt1 hx1
      _ = blk * (H * H) + blk * (2 * vh) := by rw [Nat.mul_add]
  have u1' : blk * (2 * vh) < 2 * v * (H * H) := by
    have : blk * (2 * vh) ≤ blk * (2 * H) := Nat.mul_le_mul_left _ (by lia)
    have : blk * (2 * H) < v * H * (2 * H) := Nat.mul_lt_mul_of_pos_right hblk (by lia)
    grind
  have u2 : qq * vh * S < blk + 2 * v := by
    have : qq * vh * S * (H * H) < (blk + 2 * v) * (H * H) := by rw [Nat.add_mul]; lia
    exact Nat.lt_of_mul_lt_mul_right this
  have u3 : qq < H + 5 := by
    have h1 : qq * vh * S < (vh + 1) * (H + 2) * S := by
      calc qq * vh * S < blk + 2 * v := u2
        _ < v * H + 2 * v := by lia
        _ = v * (H + 2) := by grind
        _ ≤ (vh + 1) * S * (H + 2) := Nat.mul_le_mul_right _ (Nat.le_of_lt hvh2)
        _ = (vh + 1) * (H + 2) * S := by grind
    have h2 : qq * vh < (vh + 1) * (H + 2) := Nat.lt_of_mul_lt_mul_right h1
    have h3 : (vh + 1) * (H + 2) ≤ (H + 5) * vh := by
      have e1 : (vh + 1) * (H + 2) = vh * H + 2 * vh + H + 2 := by grind
      have e2 : (H + 5) * vh = vh * H + 5 * vh := by grind
      lia
    exact Nat.lt_of_mul_lt_mul_right (a := vh) (by lia)
  have u4 : qq * v ≤ qq * vh * S + qq * S := by
    have : qq * v ≤ qq * ((vh + 1) * S) := Nat.mul_le_mul_left _ (Nat.le_of_lt hvh2)
    grind
  have u5 : qq * S ≤ (H + 5) * S := Nat.mul_le_mul_right _ (by lia)
  have u6 : 2 * S ≤ S * H := by
    have := Nat.mul_le_mul_left S hH2
    grind
  refine ⟨by grind, ?_⟩
  -- lower bound
  have l1 : blk * (H * H) < (rt + 1) * D * ((x + 3) * vh) := Nat.mul_lt_mul'' hrt2 hx2
  have hrt : rt < H * β := by
    refine Nat.lt_of_mul_lt_mul_right (a := D) ?_
    calc rt * D ≤ blk := hrt1
      _ < v * H := hblk
      _ ≤ S * H * H := Nat.mul_le_mul_right _ (Nat.le_of_lt hvhi)
      _ = H * β * D := by rw [hSH]; grind
  have hx : x ≤ 2 * H + 2 := by
    have h4 : x * vh ≤ (2 * H + 2) * vh := by
      have : H * H ≤ 2 * H * vh := by
        have := Nat.mul_le_mul_left H hvhH
        grind
      grind
    exact Nat.le_of_mul_le_mul_right h4 hvh0
  have l2 : (rt + 1) * (x + 3) < (qq + 5) * (H * β) := by grind
  have l3 : blk * (H * H) < (qq + 5) * vh * S * (H * H) := by
    calc blk * (H * H) < (rt + 1) * D * ((x + 3) * vh) := l1
      _ = (rt + 1) * (x + 3) * (D * vh) := by grind
      _ ≤ (qq + 5) * (H * β) * (D * vh) := Nat.mul_le_mul_right _ (Nat.le_of_lt l2)
      _ = (qq + 5) * vh * S * (H * H) := by grind
  have l4 := Nat.lt_of_mul_lt_mul_right l3
  have l5 : (qq + 5) * vh * S ≤ (qq + 5) * v := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hvh1
  grind

/--
Barrett's estimate `⌊⌊blk / 2^(64 (n - 1))⌋ x / 2^(64 (h + 1))⌋` of `⌊blk / v⌋`, with `x` within `2`
of `2^(128 h) / vh` for the top `h` digits `vh` of `v`, is within `10` of it.
-/
public theorem barrett_bound (blk v x n h : Nat) (hh : 1 ≤ h) (hhn : h ≤ n)
    (hvlo : 2 ^ (64 * n - 1) ≤ v) (hvhi : v < 2 ^ (64 * n))
    (hx1 : x * (v / 2 ^ (64 * (n - h))) ≤ 2 ^ (128 * h) + 2 * (v / 2 ^ (64 * (n - h))))
    (hx2 : 2 ^ (128 * h) < (x + 3) * (v / 2 ^ (64 * (n - h))))
    (hblk : blk < v * 2 ^ (64 * h)) :
    (blk / 2 ^ (64 * (n - 1)) * x / 2 ^ (64 * (h + 1))) * v ≤ blk + 10 * v ∧
      blk < (blk / 2 ^ (64 * (n - 1)) * x / 2 ^ (64 * (h + 1))) * v + 10 * v := by
  have eN : 2 ^ (64 * n) = 2 ^ (64 * (n - h)) * 2 ^ (64 * h) := by
    rw [← Nat.pow_add]; congr 1; lia
  have eN1 : 2 ^ (64 * n) = 2 ^ (64 * (n - 1)) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; lia
  have eN2 : 2 ^ (64 * n) = 2 * 2 ^ (64 * n - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia
  have eH : 2 ^ (64 * h) = 2 * 2 ^ (64 * h - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia
  have e2h : 2 ^ (128 * h) = 2 ^ (64 * h) * 2 ^ (64 * h) := by
    rw [← Nat.pow_add]; congr 1; lia
  have eh1 : 2 ^ (64 * (h + 1)) = 2 ^ (64 * h) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1
  have hS := Nat.two_pow_pos (64 * (n - h))
  have hD := Nat.two_pow_pos (64 * (n - 1))
  have hH' := Nat.two_pow_pos (64 * h - 1)
  have hH2 : 2 ^ 1 ≤ 2 ^ (64 * h - 1) := Nat.pow_le_pow_right (by decide) (by lia)
  have hHβ := Nat.two_pow_pos (64 * h + 64)
  rw [e2h] at hx1 hx2
  rw [eh1]
  generalize hS' : 2 ^ (64 * (n - h)) = S at *
  generalize hD' : 2 ^ (64 * (n - 1)) = D at *
  generalize hH'' : 2 ^ (64 * h - 1) = H' at *
  generalize 2 ^ (64 * h) = H at *
  subst eH
  have hb : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hb] at eN1 ⊢
  have hvh1 : v / S * S ≤ v := Nat.div_mul_le_self v S
  have hvh2 : v < (v / S + 1) * S := by
    have := Nat.div_add_mod v S
    have := Nat.mod_lt v hS
    grind
  have hvhH : 2 * H' ≤ 2 * (v / S) := by
    have : H' ≤ v / S := (Nat.le_div_iff_mul_le hS).mpr (by grind)
    lia
  have hrt1 : blk / D * D ≤ blk := Nat.div_mul_le_self blk D
  have hrt2 : blk < (blk / D + 1) * D := by
    have := Nat.div_add_mod blk D
    have := Nat.mod_lt blk hD
    grind
  have hP : 0 < 2 * H' * 18446744073709551616 := by lia
  have hq1 : blk / D * x / (2 * H' * 18446744073709551616) * (2 * H' * 18446744073709551616) ≤
      blk / D * x := Nat.div_mul_le_self _ _
  have hq2 : blk / D * x < (blk / D * x / (2 * H' * 18446744073709551616) + 1) *
      (2 * H' * 18446744073709551616) := by
    have := Nat.div_add_mod (blk / D * x) (2 * H' * 18446744073709551616)
    have := Nat.mod_lt (blk / D * x) hP
    grind
  exact barrett_abs blk v x (v / S) S (2 * H') D 18446744073709551616 (blk / D) _ (by lia)
    (by lia) (by grind) (by grind) (by grind) hvh1 hvh2 hvhH hx1 hx2 hblk hrt1 hrt2 hq1 hq2


/-! ## Newton's step of `muRecip`

`muRecip` computes `x ≈ 2^(128 n) / v` from `xh ≈ 2^(128 h) / vh` for the top `h` digits `vh` of `v`
as `xh 2^(64 (n - h)) ± ⌊xh ⌊s / D1⌋ / D2⌋` for `s = |2^(64 (n + h)) - v xh|`. With
`β = 2^(128 n)`, `H2 = 2^(128 h)`, `B = 2^(64 (n + h))`, `S = 2^(64 (n - h))` and `D1 D2 = H2`, an
approximation within `2` from below and `3` from above, `x v ≤ β + 2 v` and `β < (x + 3) v`,
gives one again.
-/

public theorem newton_core (H2 D1 D2 xh s e c : Nat)
    (hD : D1 * D2 = H2) (he1 : e * D1 ≤ s) (he2 : s < (e + 1) * D1)
    (hc1 : c * D2 ≤ xh * e) (hc2 : xh * e < (c + 1) * D2) :
    c * H2 ≤ xh * s ∧ xh * s < (c + 1) * H2 + xh * D1 := by
  subst hD
  constructor
  · calc c * (D1 * D2) = (c * D2) * D1 := by ac_rfl
      _ ≤ (xh * e) * D1 := Nat.mul_le_mul_right _ hc1
      _ = xh * (e * D1) := by ac_rfl
      _ ≤ xh * s := Nat.mul_le_mul_left _ he1
  · have hs : s + 1 ≤ e * D1 + D1 := by rw [Nat.add_mul, Nat.one_mul] at he2; lia
    have h1 : xh * e + 1 ≤ c * D2 + D2 := by rw [Nat.add_mul, Nat.one_mul] at hc2; lia
    have a1 : xh * (s + 1) ≤ xh * (e * D1 + D1) := Nat.mul_le_mul_left _ hs
    have a2 : (xh * e + 1) * D1 ≤ (c * D2 + D2) * D1 := Nat.mul_le_mul_right _ h1
    rcases Nat.eq_zero_or_pos D1 with h0 | h0
    · subst h0; simp at he2
    · have q1 : xh * (s + 1) = xh * s + xh := by rw [Nat.mul_add, Nat.mul_one]
      have q2 : xh * (e * D1 + D1) = (xh * e) * D1 + xh * D1 := by
        rw [Nat.mul_add, Nat.mul_assoc]
      have q3 : (xh * e + 1) * D1 = (xh * e) * D1 + D1 := by rw [Nat.add_mul, Nat.one_mul]
      have q4 : (c * D2 + D2) * D1 = (c + 1) * (D1 * D2) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl
      rw [q1, q2] at a1; rw [q3, q4] at a2
      have : 0 < D1 := h0
      lia

public theorem newton_pos (β H2 B S D1 v xh P s c : Nat)
    (hB : B * B = β * H2) (hSH : S * H2 = B) (hP : P = v * xh) (hs : B = P + s)
    (k1 : c * H2 ≤ xh * s) (k2 : xh * s < (c + 1) * H2 + xh * D1)
    (hss : s * s ≤ v * H2) (hxD : xh * D1 ≤ H2) (hH2 : 0 < H2) (hv : 0 < v) :
    (xh * S + c) * v ≤ β + 2 * v ∧ β < (xh * S + c + 3) * v := by
  have m1 : (xh * S + c) * v * H2 = P * B + c * v * H2 := by subst hP; rw [← hSH]; grind
  have m2 : c * v * H2 ≤ P * s := by
    have := Nat.mul_le_mul_left v k1
    have e1 : v * (c * H2) = c * v * H2 := by grind
    have e2 : v * (xh * s) = P * s := by subst hP; grind
    lia
  have m3 : P * s + v ≤ (c + 1) * v * H2 + v * (xh * D1) := by
    have := Nat.mul_le_mul_left v (show xh * s + 1 ≤ (c + 1) * H2 + xh * D1 by lia)
    have e1 : v * (xh * s + 1) = P * s + v := by subst hP; grind
    have e2 : v * ((c + 1) * H2 + xh * D1) = (c + 1) * v * H2 + v * (xh * D1) := by grind
    lia
  have m4 : v * (xh * D1) ≤ v * H2 := Nat.mul_le_mul_left _ hxD
  have eB : B * B = P * B + P * s + s * s := by rw [hs]; grind
  constructor
  · have : (xh * S + c) * v * H2 ≤ β * H2 := by
      rw [m1, ← hB, eB]; lia
    have := Nat.le_of_mul_le_mul_right this hH2
    lia
  · have e3 : (xh * S + c + 3) * v * H2 = P * B + c * v * H2 + 3 * (v * H2) := by
      subst hP; rw [← hSH]; grind
    have e4 : (c + 1) * v * H2 = c * v * H2 + v * H2 := by grind
    have : β * H2 < (xh * S + c + 3) * v * H2 := by
      rw [e3, ← hB, eB]; lia
    exact Nat.lt_of_mul_lt_mul_right this

public theorem newton_neg (β H2 B S D1 v xh P s c : Nat)
    (hB : B * B = β * H2) (hSH : S * H2 = B) (hP : P = v * xh) (hs : P = B + s)
    (k1 : c * H2 ≤ xh * s) (k2 : xh * s < (c + 1) * H2 + xh * D1)
    (hss : s * s ≤ v * H2) (hxD : xh * D1 ≤ H2) (hH2 : 0 < H2) (hv : 0 < v)
    (hc : c + 1 ≤ xh * S) :
    (xh * S - (c + 1)) * v ≤ β + 2 * v ∧ β < (xh * S - (c + 1) + 3) * v := by
  obtain ⟨x, hx⟩ : ∃ x, xh * S = x + (c + 1) := ⟨xh * S - (c + 1), by lia⟩
  rw [hx, Nat.add_sub_cancel]
  have m1 : x * v * H2 + (c + 1) * v * H2 = P * B := by
    subst hP; rw [← hSH]; have : (x + (c + 1)) * v * H2 = xh * S * v * H2 := by rw [hx]
    grind
  have m2 : c * v * H2 ≤ P * s := by
    have := Nat.mul_le_mul_left v k1
    have e1 : v * (c * H2) = c * v * H2 := by grind
    have e2 : v * (xh * s) = P * s := by subst hP; grind
    lia
  have m3 : P * s + v ≤ (c + 1) * v * H2 + v * (xh * D1) := by
    have := Nat.mul_le_mul_left v (show xh * s + 1 ≤ (c + 1) * H2 + xh * D1 by lia)
    have e1 : v * (xh * s + 1) = P * s + v := by subst hP; grind
    have e2 : v * ((c + 1) * H2 + xh * D1) = (c + 1) * v * H2 + v * (xh * D1) := by grind
    lia
  have m4 : v * (xh * D1) ≤ v * H2 := Nat.mul_le_mul_left _ hxD
  have eB : P * B = B * B + B * s := by rw [hs]; grind
  have eP : P * s = B * s + s * s := by rw [hs]; grind
  have e4 : (c + 1) * v * H2 = c * v * H2 + v * H2 := by grind
  constructor
  · have : x * v * H2 ≤ β * H2 + 2 * v * H2 := by
      rw [← hB]; lia
    have e5 : β * H2 + 2 * v * H2 = (β + 2 * v) * H2 := by grind
    rw [e5] at this
    exact Nat.le_of_mul_le_mul_right this hH2
  · have e3 : (x + 3) * v * H2 = x * v * H2 + 3 * (v * H2) := by grind
    have : β * H2 < (x + 3) * v * H2 := by
      rw [e3, ← hB]
      have : 0 < v * H2 := Nat.mul_pos hv hH2
      lia
    exact Nat.lt_of_mul_lt_mul_right this

public theorem newton_bounds (Hh S v vh vl xh : Nat) (hv : v = vh * S + vl) (hvl : vl < S)
    (hvh1 : Hh ≤ 2 * vh) (hvh2 : vh < Hh) (h128 : 128 * S ≤ Hh)
    (ih1 : xh * vh ≤ Hh * Hh + 2 * vh) (ih2 : Hh * Hh < (xh + 3) * vh) :
    xh ≤ 2 * Hh + 2 ∧ Hh ≤ xh + 2 ∧ v * xh < Hh * Hh * S + 5 * (Hh * S) ∧
      Hh * Hh * S < v * xh + 5 * (Hh * S) := by
  have hvh0 : 0 < vh := by
    rcases Nat.eq_zero_or_pos vh with h | h
    · subst h; simp at ih2
    · exact h
  have hS : 0 < S := by lia
  have a1 : xh ≤ 2 * Hh + 2 := by
    refine Nat.le_of_not_lt fun hc => ?_
    have := Nat.mul_le_mul_right vh (show 2 * Hh + 3 ≤ xh by lia)
    have := Nat.mul_le_mul_left Hh hvh1
    have e : (2 * Hh + 3) * vh = 2 * (Hh * vh) + 3 * vh := by grind
    have e2 : Hh * (2 * vh) = 2 * (Hh * vh) := by grind
    lia
  have a2 : Hh ≤ xh + 2 := by
    refine Nat.le_of_not_lt fun hc => ?_
    have := Nat.mul_le_mul_left Hh (Nat.le_of_lt hvh2)
    have := Nat.mul_le_mul_right vh (show xh + 3 ≤ Hh by lia)
    have e : vh * Hh = Hh * vh := Nat.mul_comm _ _
    lia
  -- the two parts of `v * xh`
  have p1 : v * xh = vh * xh * S + vl * xh := by rw [hv]; grind
  have p2 : vl * xh ≤ S * (2 * Hh + 2) := by
    have := Nat.mul_le_mul (Nat.le_of_lt hvl) a1
    exact this
  have p3 : vh * xh * S ≤ Hh * Hh * S + 2 * vh * S := by
    have := Nat.mul_le_mul_right S ih1
    have e : (Hh * Hh + 2 * vh) * S = Hh * Hh * S + 2 * vh * S := by grind
    have e2 : xh * vh * S = vh * xh * S := by grind
    lia
  have p4 : Hh * Hh * S + S ≤ (xh + 3) * vh * S := Nat.le_trans
    (by have e : (Hh * Hh + 1) * S = Hh * Hh * S + S := by grind
        rw [← e]; exact Nat.le_refl _) (Nat.mul_le_mul_right S ih2)
  have p5 : (xh + 3) * vh * S = vh * xh * S + 3 * (vh * S) := by grind
  have p6 : 2 * vh * S = 2 * (vh * S) := by grind
  have p7 : vh * S < Hh * S := Nat.mul_lt_mul_of_pos_right hvh2 hS
  have p8 : S * (2 * Hh + 2) = 2 * (Hh * S) + 2 * S := by grind
  have p9 : S ≤ Hh * S := Nat.le_mul_of_pos_left _ (by lia)
  have p10 : 2 * S ≤ Hh * S := Nat.mul_le_mul_right _ (by lia)
  refine ⟨a1, a2, by lia, by lia⟩

public theorem newton_sq (Hh S v vh vl s : Nat) (hv : v = vh * S + vl) (hvh1 : Hh ≤ 2 * vh)
    (h128 : 128 * S ≤ Hh) (hs : s < 5 * (Hh * S)) : s * s ≤ v * (Hh * Hh) := by
  have a1 : s * s ≤ (5 * (Hh * S)) * (5 * (Hh * S)) := Nat.mul_le_mul (by lia) (by lia)
  have a2 : (5 * (Hh * S)) * (5 * (Hh * S)) = 25 * S * (Hh * Hh * S) := by grind
  have a3 : 25 * S * (Hh * Hh * S) ≤ (Hh / 2) * (Hh * Hh * S) :=
    Nat.mul_le_mul_right _ (by lia)
  have a4 : (Hh / 2) * (Hh * Hh * S) ≤ (vh * S) * (Hh * Hh) := by
    have := Nat.mul_le_mul_right (Hh * Hh * S) (show Hh / 2 ≤ vh by lia)
    have e : vh * (Hh * Hh * S) = (vh * S) * (Hh * Hh) := by grind
    lia
  have a5 : (vh * S) * (Hh * Hh) ≤ v * (Hh * Hh) := Nat.mul_le_mul_right _ (by rw [hv]; lia)
  lia

public theorem newton_c (Hh S xh s c : Nat) (h128 : 128 * S ≤ Hh) (hS : 0 < S) (hx : Hh ≤ xh + 2)
    (hs : s < 5 * (Hh * S)) (k1 : c * (Hh * Hh) ≤ xh * s) : c + 1 ≤ xh * S := by
  refine Nat.le_of_not_lt fun hc => ?_
  have hx0 : 0 < xh := by lia
  have a1 : xh * s ≤ xh * (5 * (Hh * S)) := Nat.mul_le_mul_left _ (by lia)
  have a2 : xh * S * (Hh * Hh) ≤ c * (Hh * Hh) := Nat.mul_le_mul_right _ (by lia)
  -- `xh S Hh^2 ≤ 5 xh S Hh`, against `128 ≤ Hh`
  have e : xh * (5 * (Hh * S)) = 5 * Hh * (xh * S) := by grind
  have e2 : xh * S * (Hh * Hh) = Hh * Hh * (xh * S) := by grind
  have h0 : 0 < xh * S := Nat.mul_pos hx0 hS
  have : Hh * Hh ≤ 5 * Hh := Nat.le_of_mul_le_mul_right (show Hh * Hh * (xh * S) ≤ 5 * Hh * (xh * S) by lia) h0
  have : Hh ≤ 5 := Nat.le_of_mul_le_mul_right (show Hh * Hh ≤ 5 * Hh by lia) (by lia)
  lia

public theorem approx_lt (G v x : Nat) (hG : 2 ≤ G) (hv1 : G ≤ 2 * v) (hv2 : v < G) (hx : x * v ≤ G * G + 2 * v) :
    x < 4 * G := by
  refine Nat.lt_of_not_le fun hc => ?_
  have := Nat.mul_le_mul_right v hc
  have : 4 * G * v = 2 * G * (2 * v) := by grind
  have := Nat.mul_le_mul_left (2 * G) hv1
  have : 2 * G * G = G * G + G * G := by grind
  have : 2 * G ≤ G * G := Nat.mul_le_mul_right _ hG
  lia

end Lean.Runtime.Big
