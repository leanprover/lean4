module

public import Verif.Init.Data.Nat.Big.Ntt.Arith

/-! The algebra of the transforms, on functions `Nat → Fin p`: the levels of butterflies, the
evaluations that the forward transform computes, and the inverse levels that undo them. -/

namespace Lean.Runtime.Big

section
variable {p : Nat} [NeZero p]

public theorem fpow_add (c : Fin p) (a b : Nat) : c ^ (a + b) = c ^ a * c ^ b :=
  Lean.Grind.Semiring.pow_add c a b

public theorem fpow_succ (c : Fin p) (a : Nat) : c ^ (a + 1) = c ^ a * c :=
  Lean.Grind.Semiring.pow_succ c a

public theorem fpow_zero (c : Fin p) : c ^ 0 = 1 := Lean.Grind.Semiring.pow_zero c

public theorem fpow_one (c : Fin p) : c ^ 1 = c := Lean.Grind.Semiring.pow_one c

public theorem fpow_mul (c : Fin p) (a b : Nat) : c ^ (a * b) = (c ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, fpow_zero, fpow_zero]
  | succ b ih => rw [Nat.mul_succ, fpow_add, ih, fpow_succ]

/-! ## Evaluation -/

/-- `Σ_{t < n} f (o + t) c^t`. -/
@[expose] public def ev (f : Nat → Fin p) (o : Nat) (c : Fin p) : Nat → Fin p
  | 0 => 0
  | n + 1 => ev f o c n + f (o + n) * c ^ n

public theorem ev_add (f : Nat → Fin p) (o : Nat) (c : Fin p) (a b : Nat) :
    ev f o c (a + b) = ev f o c a + c ^ a * ev f (o + a) c b := by
  induction b with
  | zero => simp only [ev, Nat.add_zero]; grind
  | succ b ih =>
    rw [← Nat.add_assoc, ev, ih, ev, fpow_add, show o + (a + b) = o + a + b by lia]
    grind

public theorem ev_congr {f g : Nat → Fin p} {o o' : Nat} (c : Fin p) (n : Nat)
    (h : ∀ t, t < n → f (o + t) = g (o' + t)) : ev f o c n = ev g o' c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev, ev, ih (fun t ht => h t (by lia)), h n (by lia)]

public theorem ev_comb (f g h : Nat → Fin p) (o o' o'' : Nat) (z c : Fin p) (n : Nat)
    (hfg : ∀ t, t < n → f (o + t) = g (o' + t) + z * h (o'' + t)) :
    ev f o c n = ev g o' c n + z * ev h o'' c n := by
  induction n with
  | zero => simp only [ev]; grind
  | succ n ih => rw [ev, ev, ev, ih (fun t ht => hfg t (by lia)), hfg n (by lia)]; grind

public theorem ev_comb_sub (f g h : Nat → Fin p) (o o' o'' : Nat) (z c : Fin p) (n : Nat)
    (hfg : ∀ t, t < n → f (o + t) = g (o' + t) - z * h (o'' + t)) :
    ev f o c n = ev g o' c n - z * ev h o'' c n := by
  induction n with
  | zero => simp only [ev]; grind
  | succ n ih => rw [ev, ev, ev, ih (fun t ht => hfg t (by lia)), hfg n (by lia)]; grind

public theorem ev_one (f : Nat → Fin p) (o : Nat) (c : Fin p) : ev f o c 1 = f o := by
  simp only [ev, Nat.add_zero, fpow_zero]; grind

/-! ## Twiddles -/

/-- The constant of leaf `l`: `ζ (l / 2)` or `-ζ (l / 2)`. -/
@[expose] public def kap (z : Nat → Fin p) (l : Nat) : Fin p := if l % 2 = 0 then z (l / 2) else -z (l / 2)

/-- A twiddle table for blocks `j < half`: `ζ 0 = 1` and `ζ j ^ 2 = kap ζ j`. -/
@[expose] public def TwOK (z : Nat → Fin p) (half : Nat) : Prop :=
  z 0 = 1 ∧ ∀ j, j < half → z j ^ 2 = kap z j

public theorem kap_sq (z : Nat → Fin p) (half : Nat) (hz : TwOK z half) (l : Nat) (hl : l < 2 * half) :
    kap z l ^ 2 = kap z (l / 2) := by
  have := hz.2 (l / 2) (by lia)
  simp only [kap] at this ⊢
  split <;> grind

public theorem kap_pow (z : Nat → Fin p) (half : Nat) (hz : TwOK z half) (e l : Nat) (hl : l < 2 * half) :
    kap z l ^ (2 ^ e) = kap z (l / 2 ^ e) := by
  induction e with
  | zero => simp only [Nat.pow_zero, fpow_one, Nat.div_one]
  | succ e ih =>
    rw [Nat.pow_succ, fpow_mul, ih, kap_sq z half hz _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl),
      Nat.div_div_eq_div_mul]

/-! ## Levels -/

/-- The butterflies on the blocks of length `B = 2m`, block `j` with `ζ j`. -/
@[expose] public def lvlF (z : Nat → Fin p) (B : Nat) (f : Nat → Fin p) (x : Nat) : Fin p :=
  if x % B < B / 2 then f x + z (x / B) * f (x + B / 2) else f (x - B / 2) - z (x / B) * f x

/-- The inverse butterflies on the blocks of length `B = 2m`. -/
@[expose] public def ilvlF (zi : Nat → Fin p) (B : Nat) (g : Nat → Fin p) (x : Nat) : Fin p :=
  if x % B < B / 2 then g x + g (x + B / 2) else (g (x - B / 2) - g x) * zi (x / B)

public theorem block_hi (x m : Nat) (hm : 0 < m) (h : x % (2 * m) < m) :
    (x + m) / (2 * m) = x / (2 * m) ∧ (x + m) % (2 * m) = x % (2 * m) + m := by
  have := Nat.div_add_mod x (2 * m)
  have hlt := Nat.mod_lt x (show 0 < 2 * m by lia)
  constructor
  · apply Nat.div_eq_of_lt_le <;> lia
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (show m < 2 * m by lia), Nat.mod_eq_of_lt (by lia)]

public theorem block_lo (x m : Nat) (hm : 0 < m) (h : m ≤ x % (2 * m)) :
    (x - m) / (2 * m) = x / (2 * m) ∧ (x - m) % (2 * m) = x % (2 * m) - m ∧ m ≤ x := by
  have := Nat.div_add_mod x (2 * m)
  have hlt := Nat.mod_lt x (show 0 < 2 * m by lia)
  have hx : m ≤ x := Nat.le_trans h (Nat.mod_le _ _)
  refine ⟨?_, ?_, hx⟩
  · apply Nat.div_eq_of_lt_le <;> lia
  · have e : x - m = (x % (2 * m) - m) + 2 * m * (x / (2 * m)) := by lia
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]

/-- An inverse level undoes a level, up to a factor `2`. -/
public theorem ilvlF_lvlF (z zi : Nat → Fin p) (m : Nat) (hm : 0 < m) (hz : ∀ j, z j * zi j = 1)
    (f : Nat → Fin p) (x : Nat) : ilvlF zi (2 * m) (lvlF z (2 * m) f) x = 2 * f x := by
  have h2 : 2 * m / 2 = m := by lia
  simp only [ilvlF, lvlF, h2]
  by_cases h : x % (2 * m) < m
  · obtain ⟨e1, e2⟩ := block_hi x m hm h
    simp only [h, ite_true, e1, e2, show ¬ x % (2 * m) + m < m by lia, ite_false,
      Nat.add_sub_cancel]
    grind
  · obtain ⟨e1, e2, e3⟩ := block_lo x m hm (by lia)
    have := Nat.mod_lt x (show 0 < 2 * m by lia)
    simp only [h, ite_false, e1, e2, show x % (2 * m) - m < m by lia, ite_true,
      Nat.sub_add_cancel e3]
    have := hz (x / (2 * m))
    grind

public theorem ilvlF_smul (zi : Nat → Fin p) (B : Nat) (c : Fin p) (g : Nat → Fin p) (x : Nat) :
    ilvlF zi B (fun y => c * g y) x = c * ilvlF zi B g x := by
  simp only [ilvlF]; split <;> grind

/-- The forward levels `2^e, …, 2`. -/
@[expose] public def fwdF (z : Nat → Fin p) : Nat → (Nat → Fin p) → (Nat → Fin p)
  | 0, f => f
  | e + 1, f => fwdF z e (lvlF z (2 ^ (e + 1)) f)

/-- The inverse levels `2, …, 2^e`. -/
@[expose] public def invF (zi : Nat → Fin p) : Nat → (Nat → Fin p) → (Nat → Fin p)
  | 0, g => g
  | e + 1, g => ilvlF zi (2 ^ (e + 1)) (invF zi e g)

public theorem invF_smul (zi : Nat → Fin p) (e : Nat) (c : Fin p) (g : Nat → Fin p) (x : Nat) :
    invF zi e (fun y => c * g y) x = c * invF zi e g x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    simp only [invF]
    rw [show invF zi e (fun y => c * g y) = fun y => c * invF zi e g y from funext ih, ilvlF_smul]

omit [NeZero p] in
public theorem invF_congr (zi : Nat → Fin p) (e : Nat) {g g' : Nat → Fin p} (h : ∀ y, g y = g' y) (x : Nat) :
    invF zi e g x = invF zi e g' x := by
  rw [show g = g' from funext h]

/-- The inverse transform undoes the forward transform, up to the factor `2^e`. -/
public theorem invF_fwdF (z zi : Nat → Fin p) (hz : ∀ j, z j * zi j = 1) (e : Nat) (f : Nat → Fin p)
    (x : Nat) : invF zi e (fwdF z e f) x = 2 ^ e * f x := by
  induction e generalizing f x with
  | zero => simp only [invF, fwdF]; grind
  | succ e ih =>
    simp only [invF, fwdF]
    rw [show invF zi e (fwdF z e (lvlF z (2 ^ (e + 1)) f)) = fun y => 2 ^ e * lvlF z (2 ^ (e + 1)) f y
      from funext (ih _), ilvlF_smul, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2,
      ilvlF_lvlF z zi (2 ^ e) (Nat.two_pow_pos e) hz]
    grind

/-! ## Evaluations -/

/-- After the levels down to blocks of length `sz`, the blocks evaluate as the input at the leaves. -/
@[expose] public def EvInv (z : Nat → Fin p) (L : Nat) (A f : Nat → Fin p) (sz : Nat) : Prop :=
  ∀ l, l < L → ev f (l / sz * sz) (kap z l) sz = ev A 0 (kap z l) L

public theorem evInv_lvlF (z : Nat → Fin p) (half : Nat) (hz : TwOK z half) (A f : Nat → Fin p)
    (e : Nat) (h : EvInv z (2 * half) A f (2 ^ (e + 1))) :
    EvInv z (2 * half) A (lvlF z (2 ^ (e + 1)) f) (2 ^ e) := by
  intro l hl
  have hm := Nat.two_pow_pos e
  generalize hM : 2 ^ e = m at *
  have hB : 2 ^ (e + 1) = 2 * m := by rw [Nat.pow_succ, hM]; lia
  rw [hB] at h ⊢
  have hc : kap z l ^ m = kap z (l / m) := by rw [← hM, kap_pow z half hz e l hl]
  have hh := h l hl
  rw [← hh]
  have hj : l / m / 2 = l / (2 * m) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hsplit := ev_add f (l / (2 * m) * (2 * m)) (kap z l) m m
  rw [show m + m = 2 * m by lia] at hsplit
  rw [hsplit]
  have h2 : 2 * m / 2 = m := by lia
  rcases Nat.mod_two_eq_zero_or_one (l / m) with hp | hp
  · -- the first half of the block
    have hbase : l / m * m = l / (2 * m) * (2 * m) := by
      have h1 := Nat.div_add_mod (l / m) 2; rw [hp, hj] at h1
      rw [← h1]; grind
    have hk : kap z (l / m) = z (l / (2 * m)) := by simp [kap, hp, hj]
    rw [hbase]
    rw [ev_comb (lvlF z (2 * m) f) f f _ _ (l / (2 * m) * (2 * m) + m) (z (l / (2 * m))) _ m (by
      intro t ht
      simp only [lvlF, h2]
      have e1 : (l / (2 * m) * (2 * m) + t) % (2 * m) = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by lia)]
      have e2 : (l / (2 * m) * (2 * m) + t) / (2 * m) = l / (2 * m) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt (by lia)]; simp
      simp only [e1, e2, ht, ite_true]
      rw [show l / (2 * m) * (2 * m) + t + m = l / (2 * m) * (2 * m) + m + t by lia])]
    rw [← hk, ← hc]
  · -- the second half
    have hbase : l / m * m = l / (2 * m) * (2 * m) + m := by
      have h1 := Nat.div_add_mod (l / m) 2; rw [hp, hj] at h1
      rw [← h1]; grind
    have hk : kap z (l / m) = -z (l / (2 * m)) := by simp [kap, hp, hj]
    rw [hbase]
    rw [ev_comb_sub (lvlF z (2 * m) f) f f _ (l / (2 * m) * (2 * m)) (l / (2 * m) * (2 * m) + m)
      (z (l / (2 * m))) _ m (by
      intro t ht
      simp only [lvlF, h2]
      have e1 : (l / (2 * m) * (2 * m) + m + t) % (2 * m) = m + t := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by lia)]
      have e2 : (l / (2 * m) * (2 * m) + m + t) / (2 * m) = l / (2 * m) := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by lia),
          Nat.div_eq_of_lt (by lia)]; simp
      simp only [e1, e2, show ¬ m + t < m by lia, ite_false]
      rw [show l / (2 * m) * (2 * m) + m + t - m = l / (2 * m) * (2 * m) + t by lia])]
    rw [hk] at hc
    rw [hc]; grind

/-- The forward transform evaluates its input at the leaves. -/
public theorem fwdF_ev (z : Nat → Fin p) (half : Nat) (hz : TwOK z half) (A : Nat → Fin p) (e : Nat)
    (f : Nat → Fin p) (h : EvInv z (2 * half) A f (2 ^ e)) (l : Nat) (hl : l < 2 * half) :
    fwdF z e f l = ev A 0 (kap z l) (2 * half) := by
  induction e generalizing f with
  | zero =>
    have := h l hl
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one, ev_one] at this
    exact this
  | succ e ih => exact ih _ (evInv_lvlF z half hz A f e h)

public theorem evInv_top (z : Nat → Fin p) (L : Nat) (A : Nat → Fin p) : EvInv z L A A L := by
  intro l hl
  rw [Nat.div_eq_of_lt hl, Nat.zero_mul]

end

end Lean.Runtime.Big
