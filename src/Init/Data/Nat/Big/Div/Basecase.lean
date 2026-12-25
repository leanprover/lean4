/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Kernel
public import Init.Data.Nat.Big.Tuning
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: long division

Knuth's algorithm D, estimating quotient digits with Möller and Granlund's reciprocal method
(`Init.Data.Nat.Big.Word`), two per pass for long divisors.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Long division -/

/--
Knuth's algorithm D on the normalized `u` and `v` (`n ≥ 2` digits), where `dinv` is the reciprocal
of the top two digits `vtop` and `vsec` of `v`: the quotient digits below `j1` down to `lo`.
-/
@[expose] public def divNLoop (v : BigNat) (n : USize) (hn2 : 2 ≤ n.toNat) (hnv : n.toNat ≤ v.n)
    (vtop vsec dinv : UInt64) (lo j1 : USize) (q u : BigNat) (hq : j1.toNat ≤ q.n)
    (hu : j1.toNat + n.toNat ≤ u.n) : BigNat × BigNat :=
  if h : j1 ≤ lo then (q, u) else
    have hj1 : 0 < j1.toNat := by
      have : ¬ j1.toNat ≤ lo.toNat := fun h' => h (USize.le_iff_toNat_le.mpr h')
      omega
    let j := j1 - 1
    have hj : j.toNat = j1.toNat - 1 := toNat_pred hj1
    have hjn : (j + n).toNat = j.toNat + n.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    have hjn1 : (j + n - 1).toNat = j.toNat + n.toNat - 1 := by rw [toNat_pred (by omega), hjn]
    have hjn2 : (j + n - 2).toNat = j.toNat + n.toNat - 2 := by rw [toNat_sub_two (by omega), hjn]
    let qh := estimate dinv (u.get (j + n) (by omega)) (u.get (j + n - 1) (by omega))
      (u.get (j + n - 2) (by omega)) vtop vsec
    let u1 := submul1Loop qh v n hnv j 0 0 u (by omega) (by simp)
    have hu1 : j1.toNat + n.toNat ≤ u1.n := by simp [u1]; omega
    have hn1 : (n + 1).toNat = n.toNat + 1 := toNat_succ_of_lt_size (by have := u.n_lt_size; omega)
    if u1.get (j + n) (by omega) != 0 then
      divNLoop v n hn2 hnv vtop vsec dinv lo j (q.set j (by omega) (qh - 1))
        (addInPlace v (n + 1) j 0 0 u1 (by rw [hn1]; omega) (by simp)) (by simp; omega)
        (by simp; omega)
    else
      divNLoop v n hn2 hnv vtop vsec dinv lo j (q.set j (by omega) qh) u1 (by simp; omega) (by omega)
termination_by j1.toNat
decreasing_by all_goals (rw [toNat_pred hj1]; omega)

@[simp] public theorem n_divNLoop_fst (v n hn2 hnv vtop vsec dinv lo j1 q u hq hu) :
    (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).1.n = q.n := by
  fun_induction divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu <;> simp_all +zetaDelta

@[simp] public theorem n_divNLoop_snd (v n hn2 hnv vtop vsec dinv lo j1 q u hq hu) :
    (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).2.n = u.n := by
  fun_induction divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu <;> simp_all +zetaDelta

/--
Adds `v` back to the window `u[j..j+n+2)` and decrements the two-digit quotient `q0 + q1 * 2^64`
until the top two digits of the window are zero, at most `fuel` times.
-/
@[expose] public def fixup2 (v : BigNat) (n j : USize) (q0 q1 : UInt64) (u : BigNat)
    (hu : j.toNat + n.toNat + 1 < u.n) : (fuel : Nat) → BigNat × UInt64 × UInt64
  | 0 => (u, q0, q1)
  | fuel + 1 =>
    have hjn : (j + n).toNat = j.toNat + n.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    have hjn1 : (j + n + 1).toNat = j.toNat + n.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := u.n_lt_size; omega), hjn]
    if u.get (j + n) (by omega) == 0 && u.get (j + n + 1) (by omega) == 0 then (u, q0, q1)
    else
      have hn2 : (n + 2).toNat = n.toNat + 2 := by
        rw [USize.toNat_add, two_usize_toNat, ← USize.size_eq_two_pow,
          Nat.mod_eq_of_lt (by have := u.n_lt_size; omega)]
      fixup2 v n j (q0 - 1) (if q0 == 0 then q1 - 1 else q1)
        (addInPlace v (n + 2) j 0 0 u (by rw [hn2]; omega) (by simp)) (by simp; omega) fuel

@[simp] public theorem n_fixup2 (v n j q0 q1 u hu fuel) : (fixup2 v n j q0 q1 u hu fuel).1.n = u.n := by
  induction fuel generalizing q0 q1 u with
  | zero => rfl
  | succ k ih => simp only [fixup2]; split <;> simp [ih]

/-- Writes the digits `a` and `b` to `q[j]` and `q[j+1]`. -/
@[inline, expose] public def set2 (q : BigNat) (j : USize) (hq : j.toNat + 1 < q.n) (a b : UInt64) :
    BigNat :=
  have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := q.n_lt_size; omega)
  (q.set j (by omega) a).set (j + 1) (by rw [n_set]; omega) b

@[simp] public theorem n_set2 (q j hq a b) : (set2 q j hq a b).n = q.n := by simp [set2]

/--
The slow path of `divNLoop2`: corrects the two quotient digits `q0 + q1 * 2^64` by `fixup2` and
writes them to `q[j]` and `q[j+1]`. The estimate of `estimate2` is at most two above the quotient,
for a normalized divisor, so two corrections suffice.
-/
@[expose] public def fixStep (v : BigNat) (n j : USize) (q0 q1 : UInt64) (q u : BigNat)
    (hq : j.toNat + 1 < q.n) (hu : j.toNat + n.toNat + 1 < u.n) : BigNat × BigNat :=
  let f := fixup2 v n j q0 q1 u hu 2
  (set2 q j hq f.2.1 f.2.2, f.1)

@[simp] public theorem n_fixStep_fst (v n j q0 q1 q u hq hu) :
    (fixStep v n j q0 q1 q u hq hu).1.n = q.n := by simp only [fixStep, n_set2]

@[simp] public theorem n_fixStep_snd (v n j q0 q1 q u hq hu) :
    (fixStep v n j q0 q1 q u hq hu).2.n = u.n := by simp only [fixStep, n_fixup2]

/--
Knuth's algorithm D taking two quotient digits per pass while at least two remain, as
`divNLoop`, for `n ≥ 3`. When the estimate does not check, which happens when the top two digits of
the window are those of `v`, `divNLoop` takes the two digits of that pass one at a time.
-/
@[expose] public def divNLoop2 (v : BigNat) (n : USize) (hn3 : 3 ≤ n.toNat) (hnv : n.toNat ≤ v.n)
    (vtop vsec vthd dinv : UInt64) (j1 : USize) (q u : BigNat) (hq : j1.toNat ≤ q.n)
    (hu : j1.toNat + n.toNat ≤ u.n) : BigNat × BigNat :=
  if h : 2 ≤ j1.toNat then
    let j := j1 - 2
    have hj : j.toNat = j1.toNat - 2 := toNat_sub_two h
    have hjn : (j + n).toNat = j.toNat + n.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    have hjn1 : (j + n + 1).toNat = j.toNat + n.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := u.n_lt_size; omega), hjn]
    have hjnm1 : (j + n - 1).toNat = j.toNat + n.toNat - 1 := by rw [toNat_pred (by omega), hjn]
    have hjnm2 : (j + n - 2).toNat = j.toNat + n.toNat - 2 := by rw [toNat_sub_two (by omega), hjn]
    have hjnm3 : (j + n - 3).toNat = j.toNat + n.toNat - 3 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
        rw [hjn]; rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e] <;> omega)),
        hjn]
      rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := q.n_lt_size; omega)
    let e := estimate2 dinv (u.get (j + n + 1) (by omega)) (u.get (j + n) (by omega))
      (u.get (j + n - 1) (by omega)) (u.get (j + n - 2) (by omega)) (u.get (j + n - 3) (by omega))
      vtop vsec vthd
    if e.2.2 then
      let u1 := submul2Loop e.2.1 e.1 v n hnv j 0 0 0 u (by omega) (by simp)
      have hu1 : u1.n = u.n := n_submul2Loop ..
      if u1.get (j + n) (by rw [hu1]; omega) == 0 && u1.get (j + n + 1) (by rw [hu1]; omega) == 0
      then
        divNLoop2 v n hn3 hnv vtop vsec vthd dinv j (set2 q j (by omega) e.2.1 e.1) u1
          (by rw [n_set2]; omega) (by rw [hu1]; omega)
      else
        let r := fixStep v n j e.2.1 e.1 q u1 (by omega) (by rw [hu1]; omega)
        have hr1 : r.1.n = q.n := n_fixStep_fst ..
        have hr2 : r.2.n = u.n := (n_fixStep_snd ..).trans hu1
        divNLoop2 v n hn3 hnv vtop vsec vthd dinv j r.1 r.2 (by rw [hr1]; omega) (by rw [hr2]; omega)
    else
      let r := divNLoop v n (by omega) hnv vtop vsec dinv j j1 q u hq hu
      have hr1 : r.1.n = q.n := n_divNLoop_fst ..
      have hr2 : r.2.n = u.n := n_divNLoop_snd ..
      divNLoop2 v n hn3 hnv vtop vsec vthd dinv j r.1 r.2 (by rw [hr1]; omega) (by rw [hr2]; omega)
  else divNLoop v n (by omega) hnv vtop vsec dinv 0 j1 q u hq hu
termination_by j1.toNat
decreasing_by all_goals (rw [toNat_sub_two h]; omega)

@[simp] public theorem n_divNLoop2_snd (v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu) :
    (divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu).2.n = u.n := by
  fun_induction divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu <;> simp_all +zetaDelta

/-- The divisor shifted left by `s < 64`. -/
@[inline, expose] public def shiftDivisor (b : BigNat) (lb : USize) (hlb : lb.toNat = b.n) (s : UInt64)
    (h : (lb.toNat + 1) * 8 ≤ maxBytes) : {v : BigNat // lb.toNat ≤ v.n} :=
  have hlb1 : (lb + 1).toNat = lb.toNat + 1 := toNat_succ_of_lt_size (by have := maxBytes_lt; omega)
  if s == 0 then ⟨b, by omega⟩
  else ⟨shlLoop b lb 0 s 0 hlb 0 (zeros (lb + 1) (by omega))
      (by simp only [n_zeros, USize.toNat_zero, Nat.zero_add]; omega) (by simp),
    by simp only [n_zeros, n_shlLoop]; omega⟩

/-- The dividend shifted left by `s < 64`, with one more digit. -/
@[inline, expose] public def shiftDividend (a : BigNat) (la : USize) (hla : la.toNat = a.n) (s : UInt64)
    (h : (la.toNat + 1) * 8 ≤ maxBytes) : {u : BigNat // u.n = la.toNat + 1} :=
  have hla1 : (la + 1).toNat = la.toNat + 1 := toNat_succ_of_lt_size (by have := maxBytes_lt; omega)
  if s == 0 then
    ⟨copyLoop a la 0 0 hla (zeros (la + 1) (by omega))
      (by simp only [n_zeros, USize.toNat_zero, Nat.zero_add]; omega) (by simp),
      by simp only [n_zeros, n_copyLoop]; omega⟩
  else
    ⟨shlLoop a la 0 s 0 hla 0 (zeros (la + 1) (by omega))
      (by simp only [n_zeros, USize.toNat_zero, Nat.zero_add]; omega) (by simp),
      by simp only [n_zeros, n_shlLoop]; omega⟩

/-- The low `lb` digits of `u`, shifted right by `s < 64`. -/
@[inline, expose] public def knuthRem (u : BigNat) (lb : USize) (hlb : lb.toNat ≤ u.n) (s : UInt64)
    (h : lb.toNat * 8 ≤ maxBytes) : BigNat :=
  if s == 0 then u.take lb hlb
  else shrLoop (u.take lb hlb) 0 lb s (by simp) 0 (zeros lb h) (by simp) (by simp)

/--
Knuth's algorithm D on the normalized `u` and `v` (`n ≥ 2` digits), two quotient digits per pass
when `v` has at least `div2Digits` digits.
-/
@[inline, expose] public def knuthLoop (v : BigNat) (n : USize) (hn2 : 2 ≤ n.toNat) (hnv : n.toNat ≤ v.n)
    (j1 : USize) (q u : BigNat) (hq : j1.toNat ≤ q.n) (hu : j1.toNat + n.toNat ≤ u.n) : BigNat × BigNat :=
  have hn1 : (n - 1).toNat = n.toNat - 1 := toNat_pred (by omega)
  have hn2' : (n - 2).toNat = n.toNat - 2 := toNat_sub_two (by omega)
  let vtop := v.get (n - 1) (by omega)
  let vsec := v.get (n - 2) (by omega)
  if h3 : div2Digits ≤ n.toNat ∧ 3 ≤ n.toNat then
    have hn3 : (n - 3).toNat = n.toNat - 3 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
        rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e] <;> omega))]
      rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
    divNLoop2 v n h3.2 hnv vtop vsec (v.get (n - 3) (by omega)) (recip32 vtop vsec) j1 q u hq hu
  else divNLoop v n hn2 hnv vtop vsec (recip32 vtop vsec) 0 j1 q u hq hu

@[simp] public theorem n_knuthLoop_snd (v n hn2 hnv j1 q u hq hu) :
    (knuthLoop v n hn2 hnv j1 q u hq hu).2.n = u.n := by
  unfold knuthLoop; split <;> simp

/-- Algorithm D on the operands `v` and `u`, already shifted left by `s`. -/
@[inline, expose] public def knuthCore (a b : BigNat) (h : 2 ≤ b.n ∧ b.n ≤ a.n ∧ (a.n + 1) * 8 ≤ maxBytes) (s : UInt64)
    (v : {v : BigNat // b.usize.toNat ≤ v.n}) (u : {u : BigNat // u.n = a.usize.toNat + 1}) : BigNat × BigNat :=
  have hla : a.usize.toNat = a.n := a.usize_toNat
  have hlb : b.usize.toNat = b.n := b.usize_toNat
  have hb2 := h.1
  have hba := h.2.1
  have hfit := h.2.2
  have hm : (a.usize - b.usize).toNat = a.usize.toNat - b.usize.toNat :=
    USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
  have hm1 : (a.usize - b.usize + 1).toNat = a.usize.toNat - b.usize.toNat + 1 := by
    rw [toNat_succ_of_lt_size (by have := maxBytes_lt; omega), hm]
  let p := knuthLoop v.1 b.usize (by omega) v.2 (a.usize - b.usize + 1)
    (zeros (a.usize - b.usize + 1) (by omega)) u.1 (by simp) (by have := u.2; omega)
  have hp : b.usize.toNat ≤ p.2.n := by simp only [p, n_knuthLoop_snd]; have := u.2; omega
  (p.1.normalize, (knuthRem p.2 b.usize hp s (by omega)).normalize)

/-- Knuth's algorithm D for `2 ≤ b.n ≤ a.n`. -/
@[expose] public def knuth (a b : BigNat) (h : 2 ≤ b.n ∧ b.n ≤ a.n ∧ (a.n + 1) * 8 ≤ maxBytes) : BigNat × BigNat :=
  have hlb : b.usize.toNat = b.n := b.usize_toNat
  have hla : a.usize.toNat = a.n := a.usize_toNat
  have hlb1 : (b.usize - 1).toNat = b.usize.toNat - 1 := toNat_pred (by omega)
  -- normalize so that the top digit of the divisor has its high bit set
  let s := 63 - (b.get (b.usize - 1) (by omega)).log2
  knuthCore a b h s (shiftDivisor b b.usize hlb s (by omega)) (shiftDividend a a.usize hla s (by omega))

/-- Quotient and remainder by long division; `b = 0` gives `(0, a)`. -/
@[expose] public def divModBasecase (a b : BigNat) : Res (BigNat × BigNat) :=
  if cmp a b == .lt then pure (empty, a)
  else if h1 : b.usize = 1 then
    let p := divModSmall a (b.get 0 (by have := b.usize_toNat; rw [h1] at this; simp at this ⊢; omega))
    pure (p.1, ofUInt64 p.2)
  else if h : 2 ≤ b.n ∧ b.n ≤ a.n then
    if h' : (a.n + 1) * 8 ≤ maxBytes then pure (knuth a b ⟨h.1, h.2, h'⟩)
    else (fun o => (o, o)) <$> Res.oom ()
  else pure (empty, a)

end Lean.Runtime.Big
