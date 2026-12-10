/-!
# Portable `UInt64.mulHi` and `UInt64.divWide`

Models of the portable fallbacks of `lean_uint64_mul_hi` and `lean_uint64_div_wide` in `lean.h`,
which C compilers without `__uint128_t` use, following the C code statement by statement, and
proofs that they compute `UInt64.mulHi` and `UInt64.divWide`.
-/

namespace UInt64.Portable

/-- `lean_uint64_mul_hi` without `__uint128_t`: the high word from four 32-bit partial products. -/
def mulHi (a b : UInt64) : UInt64 :=
  let a0 := a.toUInt32.toUInt64
  let a1 := a >>> 32
  let b0 := b.toUInt32.toUInt64
  let b1 := b >>> 32
  let p01 := a0 * b1
  let p10 := a1 * b0
  let mid := ((a0 * b0) >>> 32) + p01.toUInt32.toUInt64 + p10.toUInt32.toUInt64
  a1 * b1 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

theorem toNat_split (a : UInt64) :
    a.toNat = (a >>> 32).toNat * 2 ^ 32 + a.toUInt32.toUInt64.toNat ∧
      (a >>> 32).toNat < 2 ^ 32 ∧ a.toUInt32.toUInt64.toNat < 2 ^ 32 := by
  have := a.toNat_lt
  simp only [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_mul_of_lt {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by omega)) (by decide))

theorem mulHi_eq (a b : UInt64) : mulHi a b = a.mulHi b := by
  apply UInt64.toNat_inj.mp
  obtain ⟨ha, ha1, ha0⟩ := toNat_split a
  obtain ⟨hb, hb1, hb0⟩ := toNat_split b
  simp only [mulHi, UInt64.toNat_mulHi]
  generalize a >>> 32 = a1 at *
  generalize a.toUInt32.toUInt64 = a0 at *
  generalize b >>> 32 = b1 at *
  generalize b.toUInt32.toUInt64 = b0 at *
  rw [ha, hb]
  have h00 := toNat_mul_of_lt ha0 hb0
  have h01 := toNat_mul_of_lt ha0 hb1
  have h10 := toNat_mul_of_lt ha1 hb0
  have h11 := toNat_mul_of_lt ha1 hb1
  have l00 : a0.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l01 : a0.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l10 : a1.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l11 : a1.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : (a1.toNat * 2 ^ 32 + a0.toNat) * (b1.toNat * 2 ^ 32 + b0.toNat) =
      a1.toNat * b1.toNat * 2 ^ 64 + (a0.toNat * b1.toNat + a1.toNat * b0.toNat) * 2 ^ 32 +
        a0.toNat * b0.toNat := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rfl]
    simp only [Nat.add_mul, Nat.mul_add]
    grind
  rw [hprod]
  simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
    h00, h01, h10, h11]
  generalize a0.toNat * b0.toNat = P00 at *
  generalize a0.toNat * b1.toNat = P01 at *
  generalize a1.toNat * b0.toNat = P10 at *
  generalize a1.toNat * b1.toNat = P11 at *
  simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
    show (2 : Nat) ^ 32 = 4294967296 from rfl] at *
  omega

/--
One iteration of the loop in `lean_uint64_div_wide`: shifts the top bit of `lo` into `hi` and, if
the 65-bit remainder `top * 2^64 + hi` reaches `d`, subtracts `d` and sets the new quotient bit.
-/
def step (d hi lo : UInt64) : UInt64 × UInt64 :=
  let top := hi >>> 63
  let hi := (hi <<< 1) ||| (lo >>> 63)
  let lo := lo <<< 1
  if top != 0 || hi ≥ d then (hi - d, lo ||| 1) else (hi, lo)

/-- The loop of `lean_uint64_div_wide`, running `step` `n` times on `(hi, lo)`. -/
def loop (d : UInt64) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, hi, lo => (hi, lo)
  | n + 1, hi, lo =>
    let (hi, lo) := step d hi lo
    loop d n hi lo

/--
`lean_uint64_div_wide` without `__uint128_t`: binary long division of `hi * 2^64 + lo` by `d`, after
reducing `hi` modulo `d`.
-/
def divWide (hi lo d : UInt64) : UInt64 :=
  if d = 0 then 0 else (loop d 64 (hi % d) lo).2

theorem toNat_shiftLeft_one_or {x b : UInt64} (hb : b.toNat < 2) :
    (x <<< 1 ||| b).toNat = 2 * x.toNat % 2 ^ 64 + b.toNat := by
  have h : (x <<< 1).toNat = 2 ^ 1 * (x.toNat % 2 ^ 63) := by
    simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [UInt64.toNat_or, h, ← Nat.two_pow_add_eq_or_of_lt hb]
  omega

/-- `step` on a remainder `hi < d` performs one step of long division. -/
theorem step_spec {d hi : UInt64} (lo : UInt64) (h : hi.toNat < d.toNat) :
    (step d hi lo).1.toNat = (2 * hi.toNat + lo.toNat / 2 ^ 63) % d.toNat ∧
      (step d hi lo).2.toNat =
        2 * lo.toNat % 2 ^ 64 + (2 * hi.toNat + lo.toNat / 2 ^ 63) / d.toNat := by
  have hlo := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 64 := hi.toNat_lt
  have hd : d.toNat < 2 ^ 64 := d.toNat_lt
  have e2 : (hi >>> 63).toNat = hi.toNat / 2 ^ 63 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have e1 : (hi <<< 1 ||| lo >>> 63).toNat = 2 * hi.toNat % 2 ^ 64 + lo.toNat / 2 ^ 63 := by
    rw [toNat_shiftLeft_one_or
      (by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega)]
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have e3 : (lo <<< 1).toNat = 2 * lo.toNat % 2 ^ 64 := by
    simpa using toNat_shiftLeft_one_or (x := lo) (b := 0) (by decide)
  have e4 : (lo <<< 1 ||| 1).toNat = 2 * lo.toNat % 2 ^ 64 + 1 :=
    toNat_shiftLeft_one_or (by decide)
  generalize hX : 2 * hi.toNat + lo.toNat / 2 ^ 63 = X
  have hX2 : X < 2 * d.toNat := by omega
  simp only [step]
  split
  · next hc =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj, e1, e2] at hc
    have hc : d.toNat ≤ X := by simp at hc; omega
    rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega),
      show X / d.toNat = 1 from (Nat.div_eq_iff (by omega)).mpr (by omega), UInt64.toNat_sub,
      e1, e4]
    omega
  · next hc =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj, e1, e2] at hc
    have hc : X < d.toNat := by simp at hc; omega
    rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, e1, e3]
    omega

theorem loop_succ (d : UInt64) (n : Nat) (hi lo : UInt64) :
    loop d (n + 1) hi lo = loop d n (step d hi lo).1 (step d hi lo).2 := rfl

/--
After `n` steps, the dividend bits `a` from the top of `lo` have been divided into `hi`, leaving the
remaining bits `b` above the quotient in `lo`.
-/
theorem loop_spec {d : UInt64} (n : Nat) (hn : n ≤ 64) (hi lo : UInt64) (a b : Nat)
    (hhi : hi.toNat < d.toNat) (ha : a < 2 ^ n) (hb : b < 2 ^ (64 - n))
    (hlo : lo.toNat = a * 2 ^ (64 - n) + b) :
    (loop d n hi lo).1.toNat = (hi.toNat * 2 ^ n + a) % d.toNat ∧
      (loop d n hi lo).2.toNat = b * 2 ^ n + (hi.toNat * 2 ^ n + a) / d.toNat := by
  induction n generalizing hi lo a b with
  | zero =>
    simp at ha
    subst ha
    simp [loop, Nat.mod_eq_of_lt hhi, Nat.div_eq_of_lt hhi]
    simpa using hlo
  | succ n ih =>
    have hK : 2 ^ (64 - n) = 2 * 2 ^ (64 - (n + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hMK : 2 ^ n * 2 ^ (64 - (n + 1)) = 2 ^ 63 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hM2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ _ _
    rw [hK] at ih
    rw [hM2] at ha ⊢
    generalize 2 ^ n = M at *
    generalize 2 ^ (64 - (n + 1)) = K at *
    have hM : 0 < M := by omega
    have hd : 0 < d.toNat := by omega
    obtain ⟨t, a', rfl, ht, ha'⟩ : ∃ t a', a = t * M + a' ∧ t < 2 ∧ a' < M :=
      ⟨a / M, a % M, (Nat.div_add_mod' a M).symm,
        (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mul_comm M 2 ▸ ha), Nat.mod_lt _ hM⟩
    have hrest : a' * K + b < M * K :=
      Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right K ha')
    have hlo' : lo.toNat = t * 2 ^ 63 + (a' * K + b) := by
      rw [hlo, ← hMK]; simp only [Nat.add_mul, Nat.mul_assoc]; omega
    have htop : lo.toNat / 2 ^ 63 = t := by
      rw [hlo', Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; rfl
    have hlo2 : 2 * lo.toNat % 2 ^ 64 = a' * (2 * K) + 2 * b := by
      rw [hlo', Nat.mul_left_comm]
      omega
    obtain ⟨s1, s2⟩ := step_spec lo hhi
    rw [htop] at s1 s2
    rw [loop_succ]
    generalize hX : 2 * hi.toNat + t = X at *
    have hc : X / d.toNat < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    obtain ⟨r1, r2⟩ := ih (by omega) (step d hi lo).1 (step d hi lo).2 a' (2 * b + X / d.toNat)
      (by rw [s1]; exact Nat.mod_lt _ hd) ha' (by omega) (by rw [s2, hlo2]; omega)
    rw [r1, r2, s1]
    have hXd := Nat.div_add_mod X d.toNat
    have e : hi.toNat * (M * 2) + (t * M + a') =
        (X % d.toNat * M + a') + d.toNat * (X / d.toNat * M) := by
      grind
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd]
    refine ⟨rfl, ?_⟩
    grind

theorem divWide_eq (hi lo d : UInt64) : divWide hi lo d = hi.divWide lo d := by
  unfold divWide
  split
  · next h => subst h; simp [UInt64.divWide]
  · next h =>
    have hd : 0 < d.toNat := by
      have : d.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
      omega
    have hr : (hi % d).toNat < d.toNat := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hd
    obtain ⟨-, hq⟩ := loop_spec 64 (Nat.le_refl _) (hi % d) lo lo.toNat 0 hr lo.toNat_lt
      (by decide) (by simp)
    apply UInt64.toNat_inj.mp
    rw [hq, UInt64.divWide, UInt64.toNat_ofNat', UInt64.toNat_mod]
    have hsplit : hi.toNat * 2 ^ 64 + lo.toNat =
        (hi.toNat % d.toNat * 2 ^ 64 + lo.toNat) + d.toNat * (hi.toNat / d.toNat * 2 ^ 64) := by
      have := Nat.div_add_mod hi.toNat d.toNat
      grind
    have hlt : (hi.toNat % d.toNat * 2 ^ 64 + lo.toNat) / d.toNat < 2 ^ 64 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by
        have := lo.toNat_lt
        have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul, UInt64.toNat_mod] at this
        rw [Nat.mul_comm]; omega)
    rw [hsplit, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    simp

end UInt64.Portable
