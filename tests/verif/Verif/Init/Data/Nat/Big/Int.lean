module

public import Verif.Init.Data.Nat.Big.Bits

/-! Correctness of the sign-magnitude integer operations of `Init.Data.Nat.Big.Int`. -/

namespace Nat.Big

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
      omega

public theorem val_neg (a : BigInt) : (neg a).val = -a.val := by
  obtain ⟨n, m⟩ := a
  cases n <;> simp [neg, val]

public theorem val_add (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (h : (max a.mag.n b.mag.n + 1) * 8 ≤ maxBytes) :
    (add a b).val = a.val + b.val ∧ (add a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb h
  have hadd := Nat.Big.val_add ma mb h
  have hs1 := Nat.Big.val_sub ma mb ha hb
  have hs2 := Nat.Big.val_sub mb ma hb ha
  have hc := cmp_spec ma mb ha hb
  simp only [add]
  split
  · next heq =>
    have : na = nb := by simpa using heq
    subst this
    cases na <;> simp [val, hadd] <;> omega
  · next hne =>
    rw [hc]
    split
    · next hlt =>
      have : ma.val < mb.val := by simpa [Nat.compare_eq_lt] using hlt
      cases na <;> cases nb <;> simp_all [val] <;> omega
    · next hge =>
      have : mb.val ≤ ma.val := by
        have : ¬ ma.val < mb.val := by simpa [Nat.compare_eq_lt] using hge
        omega
      cases na <;> cases nb <;> simp_all [val] <;> omega

public theorem val_sub (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (h : (max a.mag.n b.mag.n + 1) * 8 ≤ maxBytes) :
    (sub a b).val = a.val - b.val ∧ (sub a b).mag.IsNorm := by
  obtain ⟨nb, mb⟩ := b
  have := val_add a (neg ⟨nb, mb⟩) ha hb h
  rw [val_neg] at this
  exact ⟨by rw [sub, this.1]; omega, this.2⟩

public theorem val_mul (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (h : (a.mag.n + b.mag.n + 1) * 8 ≤ maxBytes) :
    (mul a b).val = a.val * b.val ∧ (mul a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  have hm := Nat.Big.val_mul ma mb ha hb h
  refine ⟨?_, hm.2⟩
  cases na <;> cases nb <;> simp [mul, val, hm.1, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

public theorem val_tdiv (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (a.mag.n + 3) * 8 ≤ maxBytes) :
    (tdiv a b).val = a.val.tdiv b.val ∧ (tdiv a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  have hd := divMod_spec ma mb ha hb hfit
  refine ⟨?_, hd.2.2.1⟩
  cases na <;> cases nb <;> simp [tdiv, val, hd.1]

public theorem val_tmod (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (a.mag.n + 3) * 8 ≤ maxBytes) :
    (tmod a b).val = a.val.tmod b.val ∧ (tmod a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  have hd := divMod_spec ma mb ha hb hfit
  refine ⟨?_, hd.2.2.2⟩
  cases na <;> cases nb <;> simp [tmod, val, hd.2.1] <;>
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
    apply (Int.ediv_emod_unique (by omega)).mpr
    rw [Int.mul_neg]
    refine ⟨by omega, by omega, by omega⟩
  · next h0 =>
    apply (Int.ediv_emod_unique (by omega)).mpr
    rw [Int.mul_sub, Int.mul_neg]
    refine ⟨by omega, by omega, by omega⟩

public theorem val_ediv (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (a.mag.n + 3) * 8 ≤ maxBytes) :
    (ediv a b).val = a.val / b.val ∧ (ediv a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb hfit
  have hd := divMod_spec ma mb ha hb hfit
  have hz := usize_beq_zero_iff mb hb
  simp only [ediv]
  split
  · next h0 =>
    have : mb.val = 0 := hz.mp h0
    refine ⟨?_, hb⟩
    cases na <;> cases nb <;> simp [val, this]
  · next h0 =>
    have hpos : 0 < mb.val := by have := mt hz.mpr h0; omega
    have hr := usize_beq_zero_iff (divMod ma mb).2 hd.2.2.2
    rw [hd.2.1] at hr
    have hneg := neg_ediv_emod ma.val mb.val hpos
    split
    · next hc =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      have hr0 : ma.val % mb.val ≠ 0 := fun h => hc.2 (by simpa using hr.mpr h)
      have hone := val_one
      have hq : (divMod ma mb).1.n ≤ ma.n :=
        BigNat.n_le_of_val_le ma _ hd.2.2.1 (by rw [hd.1]; exact Nat.div_le_self _ _)
      have h1 : (ofUInt64 1).n ≤ 1 := BigNat.n_le_of_val_lt _ hone.2 1 (by rw [hone.1]; decide)
      have hadd := Nat.Big.val_add (divMod ma mb).1 (ofUInt64 1) (by omega)
      refine ⟨?_, hadd.2⟩
      rw [hc.1]
      cases nb <;> simp [val, hadd.1, hone.1, hd.1, hneg.1, hr0] <;> omega
    · next hc =>
      refine ⟨?_, hd.2.2.1⟩
      cases na
      · cases nb <;> simp [val, hd.1]
      · have hr0 : ma.val % mb.val = 0 := by
          apply hr.mp
          simpa using hc
        cases nb <;> simp [val, hd.1, hneg.1, hr0]

public theorem val_emod (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm)
    (hfit : (a.mag.n + 3) * 8 ≤ maxBytes) :
    (emod a b).val = a.val % b.val ∧ (emod a b).mag.IsNorm := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb hfit
  have hd := divMod_spec ma mb ha hb hfit
  have hz := usize_beq_zero_iff mb hb
  simp only [emod]
  split
  · next h0 =>
    have : mb.val = 0 := hz.mp h0
    refine ⟨?_, ha⟩
    cases nb <;> simp [val, this]
  · next h0 =>
    have hpos : 0 < mb.val := by have := mt hz.mpr h0; omega
    have hr := usize_beq_zero_iff (divMod ma mb).2 hd.2.2.2
    rw [hd.2.1] at hr
    have hneg := neg_ediv_emod ma.val mb.val hpos
    have hlt := Nat.mod_lt ma.val hpos
    split
    · next hc =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      have hr0 : ma.val % mb.val ≠ 0 := fun h => hc.2 (by simpa using hr.mpr h)
      have hsub := Nat.Big.val_sub mb (divMod ma mb).2 hb hd.2.2.2
      refine ⟨?_, hsub.2⟩
      rw [hc.1]
      cases nb <;> simp [val, hsub.1, hd.2.1, hneg.2, hr0] <;> omega
    · next hc =>
      refine ⟨?_, hd.2.2.2⟩
      cases na
      · cases nb <;> simp [val, hd.2.1]
      · have hr0 : ma.val % mb.val = 0 := by
          apply hr.mp
          simpa using hc
        cases nb <;> simp [val, hd.2.1, hneg.2, hr0]

public theorem cmp_spec (a b : BigInt) (ha : a.mag.IsNorm) (hb : b.mag.IsNorm) :
    cmp a b = compare a.val b.val := by
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb
  have hza := usize_beq_zero_iff ma ha
  have hzb := usize_beq_zero_iff mb hb
  cases na <;> cases nb <;>
    simp [cmp, Nat.Big.cmp_spec ma mb ha hb, Nat.Big.cmp_spec mb ma hb ha, val, hza, hzb,
      Int.compare_eq_ite_lt, Nat.compare_eq_ite_lt] <;>
    (repeat' split) <;> first | rfl | omega

public theorem low64_spec (a : BigInt) : ((low64 a).toNat : Int) = a.val % 2 ^ 64 := by
  obtain ⟨n, m⟩ := a
  have hl := Nat.Big.low64_spec m
  have h64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have h64' : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64'] at hl
  rw [h64]
  cases n
  · simp only [BigInt.low64, val, Bool.false_eq_true, reduceIte, hl]; omega
  · simp only [BigInt.low64, val, reduceIte, UInt64.toNat_sub, UInt64.toNat_zero, hl]; omega

end BigInt

end Nat.Big
