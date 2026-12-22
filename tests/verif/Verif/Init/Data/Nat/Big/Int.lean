module

public import Verif.Init.Data.Nat.Big.Bits
public import Verif.Init.Data.Nat.Big.Div.Barrett

/-! Correctness of the sign-magnitude integer operations of `Init.Data.Nat.Big.Int`. -/

namespace Lean.Runtime.Big

/-- The integer that a `BigInt` represents. -/
@[expose] public def BigInt.val (a : BigInt) : Int :=
  if a.isNeg then -(a.mag.val : Int) else a.mag.val

namespace BigInt

public theorem usize_beq_zero_iff (m : BigNat) (h : m.IsNorm) : (m.usize == 0) = true ↔ m.val = 0 := by
  have hn : (m.usize == 0) = true ↔ m.n = 0 := by
    rw [beq_iff_eq, ← USize.toNat_inj, m.usize_toNat]; simp
  rw [hn]
  constructor
  · intro h0; rw [BigNat.val, h0]; rfl
  · intro hv
    rcases Nat.eq_zero_or_pos m.n with h0 | h0
    · exact h0
    · have := m.pow_le_val h h0
      have := Nat.two_pow_pos (64 * (m.n - 1))
      lia

public theorem neg_spec (a : BigInt) : (neg a).val = -a.val := by
  obtain ⟨n, m⟩ := a
  cases n <;> simp [neg, val]

/-- `add` computes the sum unless it runs out of memory. -/
public theorem add_spec (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm) (hok : (add a b).ok) :
    (add a b).get.val = a.val + b.val ∧ (add a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb
  have hs1 := Lean.Runtime.Big.sub_spec ma mb ha hb
  have hs2 := Lean.Runtime.Big.sub_spec mb ma hb ha
  have hc := cmp_spec ma mb ha hb
  revert hok
  simp only [add]
  split
  · next heq =>
    simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
    intro ⟨hok, _⟩
    have hadd := Lean.Runtime.Big.add_spec ma mb hok
    have : na = nb := by simpa using heq
    subst this
    cases na <;> simp [val, hadd] <;> lia
  · next hne =>
    rw [hc]
    split
    · next hlt =>
      intro _
      simp only [Res.pure_get]
      have : ma.val < mb.val := by simpa [Nat.compare_eq_lt] using hlt
      cases na <;> cases nb <;> simp_all [val] <;> lia
    · next hge =>
      intro _
      simp only [Res.pure_get]
      have : mb.val ≤ ma.val := by
        have : ¬ ma.val < mb.val := by simpa [Nat.compare_eq_lt] using hge
        lia
      cases na <;> cases nb <;> simp_all [val] <;> lia

/-- `add` does not run out of memory if the sum of the magnitudes fits into `maxBytes`. -/
public theorem add_ok (a b : BigInt) (h : (max a.mag.n b.mag.n + 1) * 8 ≤ maxBytes) :
    (add a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [add]
  split
  · simp only [Res.bind_ok, Res.pure_ok, and_true]
    exact Lean.Runtime.Big.add_ok ma mb h
  · split <;> trivial

/-- `sub` computes the difference unless it runs out of memory. -/
public theorem sub_spec (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm) (hok : (sub a b).ok) :
    (sub a b).get.val = a.val - b.val ∧ (sub a b).get.mag.IsNorm := by
  obtain ⟨nb, mb⟩ := b
  have := add_spec a (neg ⟨nb, mb⟩) ha hb hok
  rw [neg_spec] at this
  exact ⟨by rw [sub, this.1]; lia, this.2⟩

/-- `sub` does not run out of memory if the sum of the magnitudes fits into `maxBytes`. -/
public theorem sub_ok (a b : BigInt) (h : (max a.mag.n b.mag.n + 1) * 8 ≤ maxBytes) :
    (sub a b).ok :=
  add_ok a (neg b) h

/-- `mul` computes the product unless it runs out of memory. -/
public theorem mul_spec (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.val = a.val * b.val ∧ (mul a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [mul, Res.bind_get, Res.bind_ok, Res.pure_get] at hok ⊢
  have hm := Lean.Runtime.Big.mul_spec ma mb ha hb hok.1
  refine ⟨?_, hm.2⟩
  cases na <;> cases nb <;> simp [val, hm.1, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

/-- `mul` does not run out of memory if the product of the magnitudes fits into `maxBytes`. -/
public theorem mul_ok (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (h : (a.mag.n + b.mag.n + 1) * 8 ≤ maxBytes) : (mul a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [mul, Res.bind_ok, Res.pure_ok, and_true]
  exact Lean.Runtime.Big.mul_ok ma mb ha hb h

/-- `tdiv` computes `Int.tdiv` unless it runs out of memory. -/
public theorem val_tdiv (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hok : (tdiv a b).ok) :
    (tdiv a b).get.val = a.val.tdiv b.val ∧ (tdiv a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [tdiv, Res.bind_get, Res.bind_ok, Res.pure_get] at hok ⊢
  have hd := divMod_spec ma mb ha hb hok.1
  refine ⟨?_, hd.2.2.1⟩
  cases na <;> cases nb <;> simp [val, hd.1]

/-- `tmod` computes `Int.tmod` unless it runs out of memory. -/
public theorem val_tmod (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hok : (tmod a b).ok) :
    (tmod a b).get.val = a.val.tmod b.val ∧ (tmod a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [tmod, Res.bind_get, Res.bind_ok, Res.pure_get] at hok ⊢
  have hd := divMod_spec ma mb ha hb hok.1
  refine ⟨?_, hd.2.2.2⟩
  cases na <;> cases nb <;> simp [val, hd.2.1] <;>
    exact (Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)).symm

/-- Euclidean division of a negated natural number by a positive one. -/
public theorem neg_ediv_emod (x y : Nat) (hy : 0 < y) :
    (-(x : Int)) / y = (if x % y = 0 then -((x / y : Nat) : Int) else -((x / y : Nat) : Int) - 1) ∧
    (-(x : Int)) % y = (if x % y = 0 then 0 else (y : Int) - (x % y : Nat)) := by
  have hdm : (y : Int) * ((x / y : Nat) : Int) + ((x % y : Nat) : Int) = x := by
    exact_mod_cast Nat.div_add_mod x y
  have hlt := Nat.mod_lt x hy
  split
  · next h0 =>
    apply (Int.ediv_emod_unique (by lia)).mpr
    rw [Int.mul_neg]
    refine ⟨by lia, by lia, by lia⟩
  · next h0 =>
    apply (Int.ediv_emod_unique (by lia)).mpr
    rw [Int.mul_sub, Int.mul_neg]
    refine ⟨by lia, by lia, by lia⟩

/-- `ediv` computes Euclidean division unless it runs out of memory. -/
public theorem val_ediv (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hok : (ediv a b).ok) :
    (ediv a b).get.val = a.val / b.val ∧ (ediv a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb
  have hz := usize_beq_zero_iff mb hb
  revert hok
  simp only [ediv]
  split
  · next h0 =>
    intro _
    simp only [Res.pure_get]
    have : mb.val = 0 := hz.mp h0
    refine ⟨?_, hb⟩
    cases na <;> cases nb <;> simp [val, this]
  · next h0 =>
    simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, hok2⟩
    have hd := divMod_spec ma mb ha hb hok1
    have hpos : 0 < mb.val := by have := mt hz.mpr h0; lia
    have hr := usize_beq_zero_iff (divMod ma mb).get.2 hd.2.2.2
    rw [hd.2.1] at hr
    have hneg := neg_ediv_emod ma.val mb.val hpos
    revert hok2
    split
    · next hc =>
      simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
      intro ⟨hok2, _⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      have hr0 : ma.val % mb.val ≠ 0 := fun h => hc.2 (by simpa using hr.mpr h)
      have hone := val_one
      have hadd := Lean.Runtime.Big.add_spec (divMod ma mb).get.1 (ofUInt64 1) hok2
      refine ⟨?_, hadd.2⟩
      rw [hc.1]
      cases nb <;> simp [val, hadd.1, hone.1, hd.1, hneg.1, hr0] <;> lia
    · next hc =>
      intro _
      simp only [Res.pure_get]
      refine ⟨?_, hd.2.2.1⟩
      cases na
      · cases nb <;> simp [val, hd.1]
      · have hr0 : ma.val % mb.val = 0 := by
          apply hr.mp
          simpa using hc
        cases nb <;> simp [val, hd.1, hneg.1, hr0]

/-- `emod` computes the remainder of Euclidean division unless it runs out of memory. -/
public theorem val_emod (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hok : (emod a b).ok) :
    (emod a b).get.val = a.val % b.val ∧ (emod a b).get.mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb
  have hz := usize_beq_zero_iff mb hb
  revert hok
  simp only [emod]
  split
  · next h0 =>
    intro _
    simp only [Res.pure_get]
    have : mb.val = 0 := hz.mp h0
    refine ⟨?_, ha⟩
    cases nb <;> simp [val, this]
  · next h0 =>
    simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, _⟩
    have hd := divMod_spec ma mb ha hb hok1
    have hpos : 0 < mb.val := by have := mt hz.mpr h0; lia
    have hr := usize_beq_zero_iff (divMod ma mb).get.2 hd.2.2.2
    rw [hd.2.1] at hr
    have hneg := neg_ediv_emod ma.val mb.val hpos
    have hlt := Nat.mod_lt ma.val hpos
    split
    · next hc =>
      simp only [Res.pure_get]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      have hr0 : ma.val % mb.val ≠ 0 := fun h => hc.2 (by simpa using hr.mpr h)
      have hsub := Lean.Runtime.Big.sub_spec mb (divMod ma mb).get.2 hb hd.2.2.2
      refine ⟨?_, hsub.2⟩
      rw [hc.1]
      cases nb <;> simp [val, hsub.1, hd.2.1, hneg.2, hr0] <;> lia
    · next hc =>
      simp only [Res.pure_get]
      refine ⟨?_, hd.2.2.2⟩
      cases na
      · cases nb <;> simp [val, hd.2.1]
      · have hr0 : ma.val % mb.val = 0 := by
          apply hr.mp
          simpa using hc
        cases nb <;> simp [val, hd.2.1, hneg.2, hr0]

/-- `tdiv` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem tdiv_ok (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (2 * a.mag.n + 8) * 8 ≤ maxBytes) : (tdiv a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [tdiv, Res.bind_ok, Res.pure_ok, and_true]
  exact divMod_ok ma mb ha hb hfit

/-- `tmod` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem tmod_ok (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (2 * a.mag.n + 8) * 8 ≤ maxBytes) : (tmod a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [tmod, Res.bind_ok, Res.pure_ok, and_true]
  exact divMod_ok ma mb ha hb hfit

/-- `ediv` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem ediv_ok (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (2 * a.mag.n + 8) * 8 ≤ maxBytes) : (ediv a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb hfit
  simp only [ediv]
  split
  · trivial
  · simp only [Res.bind_ok]
    have hok1 := divMod_ok ma mb ha hb hfit
    obtain ⟨hq, -, nq, -⟩ := divMod_spec ma mb ha hb hok1
    refine ⟨hok1, ?_⟩
    split
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      have hone := val_one
      have sq : (divMod ma mb).get.1.n ≤ ma.n :=
        BigNat.n_le_of_val_le ma _ nq (by rw [hq]; exact Nat.div_le_self _ _)
      have h1 : (ofUInt64 1).n ≤ 1 := BigNat.n_le_of_val_lt _ hone.2 1 (by rw [hone.1]; decide)
      exact Lean.Runtime.Big.add_ok _ _ (by lia)
    · trivial

/-- `emod` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem emod_ok (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (2 * a.mag.n + 8) * 8 ≤ maxBytes) : (emod a b).ok := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only [emod]
  split
  · trivial
  · simp only [Res.bind_ok]
    refine ⟨divMod_ok ma mb ha hb hfit, ?_⟩
    split <;> trivial

public theorem cmp_spec (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm) :
    cmp a b = compare a.val b.val := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb
  have hza := usize_beq_zero_iff ma ha
  have hzb := usize_beq_zero_iff mb hb
  cases na <;> cases nb <;>
    simp [cmp, Lean.Runtime.Big.cmp_spec ma mb ha hb, Lean.Runtime.Big.cmp_spec mb ma hb ha, val, hza, hzb,
      Int.compare_eq_ite_lt, Nat.compare_eq_ite_lt] <;>
    (repeat' split) <;> first | rfl | lia

public theorem low64_spec (a : BigInt) : ((low64 a).toNat : Int) = a.val % 2 ^ 64 := by
  obtain ⟨n, m⟩ := a
  have hl := Lean.Runtime.Big.low64_spec m
  have h64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have h64' : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64'] at hl
  rw [h64]
  cases n
  · simp only [BigInt.low64, val, Bool.false_eq_true, reduceIte, hl]; lia
  · simp only [BigInt.low64, val, reduceIte, UInt64.toNat_sub, UInt64.toNat_zero, hl]; lia

end BigInt

end Lean.Runtime.Big
