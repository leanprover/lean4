/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Mul

/-!
# Big natural numbers: division

Long division (Knuth's algorithm D), Newton division, `divMod`, `gcd` and modular powers of
`BigNat`s.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Long division -/

/--
Knuth's correction of the estimated quotient digit `qh` with remainder `rh`: decrements `qh` while
`qh * vsec > rh * 2^64 + unext`, adding `vtop` to `rh`, until `rh` no longer fits in a digit.
-/
@[expose] public def recheck (qh rh vtop vsec unext : UInt64) : UInt64 :=
  let p := mulAdd qh vsec 0 0
  if qh != 0 && (rh < p.2 || (rh == p.2 && unext < p.1)) then
    let r := addc rh vtop 0
    if r.2 == 0 then recheck (qh - 1) r.1 vtop vsec unext else qh - 1
  else qh
termination_by qh.toNat
decreasing_by
  rename_i h _
  have hq : qh ≠ 0 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1
  have h1 : qh.toNat ≠ 0 := fun h0 => hq (UInt64.toNat_inj.mp (by rw [h0]; rfl))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp; omega

/--
The quotient digit of `uh * 2^128 + ul * 2^64 + u2` by `vtop * 2^64 + vsec`, for `uh ≤ vtop`, estimated
from the leading digits and corrected by `recheck`.
-/
@[inline, expose] public def trial (uh ul u2 vtop vsec : UInt64) : UInt64 :=
  if uh < vtop then
    let p := divStep uh ul vtop
    recheck p.1 p.2 vtop vsec u2
  else
    -- `uh = vtop`, where the estimate `2^64 - 1` leaves the remainder `ul + vtop`
    let r := addc ul vtop 0
    if r.2 == 0 then recheck 0xFFFFFFFFFFFFFFFF r.1 vtop vsec u2 else 0xFFFFFFFFFFFFFFFF


/-- `ms[0..n] := q * v[0..n)`. -/
@[expose] public def mul1Loop (q : UInt64) (v : BigNat) (n : USize) (hn : n.toNat ≤ v.n) (i : USize) (k : UInt64)
    (ms : BigNat) (hms : n.toNat < ms.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := mulAdd q (v.get i (by omega)) 0 k
    mul1Loop q v n hn (i+1) p.2 (ms.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else ms.set n hms k
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_mul1Loop (q v n hn i k ms hms hi) : (mul1Loop q v n hn i k ms hms hi).n = ms.n := by
  fun_induction mul1Loop q v n hn i k ms hms hi <;> simp_all

/-- `u[off..off+len) -= b[0..len)`, dropping the final borrow. -/
@[expose] public def subInPlace (b : BigNat) (len off : USize) (hb : len.toNat ≤ b.n) (i : USize) (k : UInt64) (u : BigNat)
    (hu : off.toNat + len.toNat ≤ u.n) (_hi : i.toNat ≤ len.toNat) : BigNat :=
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hoi : (off + i).toNat = off.toNat + i.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    let p := subb (u.get (off + i) (by omega)) (b.get i (by omega)) k
    subInPlace b len off hb (i+1) p.2 (u.set (off + i) (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else u
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_subInPlace (b len off hb i k u hu hi) :
    (subInPlace b len off hb i k u hu hi).n = u.n := by
  fun_induction subInPlace b len off hb i k u hu hi <;> simp_all

/-- `u[off..off+len) += v[0..len)` (reading digits of `v` past its end as `0`), dropping the final
carry. -/
@[expose] public def addInPlace (v : BigNat) (len off : USize) (i : USize) (k : UInt64) (u : BigNat)
    (hu : off.toNat + len.toNat ≤ u.n) (_hi : i.toNat ≤ len.toNat) : BigNat :=
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hoi : (off + i).toNat = off.toNat + i.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    let p := addc (getOr0 v i) (u.get (off + i) (by omega)) k
    addInPlace v len off (i+1) p.2 (u.set (off + i) (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else u
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_addInPlace (v len off i k u hu hi) : (addInPlace v len off i k u hu hi).n = u.n := by
  fun_induction addInPlace v len off i k u hu hi <;> simp_all

/-- Knuth's algorithm D on the normalized `u` and `v` (`n ≥ 2` digits). -/
@[expose] public def divNLoop (v : BigNat) (n : USize) (hn2 : 2 ≤ n.toNat) (hnv : n.toNat ≤ v.n) (vtop vsec : UInt64)
    (j1 : USize) (q u ms : BigNat) (hq : j1.toNat ≤ q.n) (hu : j1.toNat + n.toNat ≤ u.n)
    (hms : n.toNat < ms.n) : BigNat × BigNat :=
  if h : j1 = 0 then (q, u) else
    have hj1 : 0 < j1.toNat := by
      have : j1.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      omega
    let j := j1 - 1
    have hj : j.toNat = j1.toNat - 1 := toNat_pred hj1
    have hjn : (j + n).toNat = j.toNat + n.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    have hjn1 : (j + n - 1).toNat = j.toNat + n.toNat - 1 := by rw [toNat_pred (by omega), hjn]
    have hjn2 : (j + n - 2).toNat = j.toNat + n.toNat - 2 := by rw [toNat_sub_two (by omega), hjn]
    let qh := trial (u.get (j + n) (by omega)) (u.get (j + n - 1) (by omega)) (u.get (j + n - 2) (by omega))
      vtop vsec
    let ms1 := mul1Loop qh v n hnv 0 0 ms hms (by simp)
    have hms1 : n.toNat < ms1.n := by simp [ms1]; omega
    have hn1 : (n + 1).toNat = n.toNat + 1 := toNat_succ_of_lt_size (by have := ms.n_lt_size; omega)
    let u1 := subInPlace ms1 (n + 1) j (by rw [hn1]; omega) 0 0 u (by rw [hn1]; omega) (by simp)
    have hu1 : j1.toNat + n.toNat ≤ u1.n := by simp [u1]; omega
    if u1.get (j + n) (by omega) != 0 then
      divNLoop v n hn2 hnv vtop vsec j (q.set j (by omega) (qh - 1))
        (addInPlace v (n + 1) j 0 0 u1 (by rw [hn1]; omega) (by simp)) ms1 (by simp; omega)
        (by simp; omega) hms1
    else
      divNLoop v n hn2 hnv vtop vsec j (q.set j (by omega) qh) u1 ms1 (by simp; omega)
        (by omega) hms1
termination_by j1.toNat
decreasing_by all_goals (rw [toNat_pred hj1]; omega)

@[simp] public theorem n_divNLoop_snd (v n hn2 hnv vtop vsec j1 q u ms hq hu hms) :
    (divNLoop v n hn2 hnv vtop vsec j1 q u ms hq hu hms).2.n = u.n := by
  fun_induction divNLoop v n hn2 hnv vtop vsec j1 q u ms hq hu hms <;> simp_all +zetaDelta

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

/-- Algorithm D on the operands `v` and `u`, already shifted left by `s`. -/
@[inline, expose] public def knuthCore (a b : BigNat) (h : 2 ≤ b.n ∧ b.n ≤ a.n ∧ (a.n + 1) * 8 ≤ maxBytes) (s : UInt64)
    (v : {v : BigNat // b.usize.toNat ≤ v.n}) (u : {u : BigNat // u.n = a.usize.toNat + 1}) : BigNat × BigNat :=
  have hla : a.usize.toNat = a.n := a.usize_toNat
  have hlb : b.usize.toNat = b.n := b.usize_toNat
  have hb2 := h.1
  have hba := h.2.1
  have hfit := h.2.2
  have hlb1 : (b.usize - 1).toNat = b.usize.toNat - 1 := toNat_pred (by omega)
  have hlb2 : (b.usize - 2).toNat = b.usize.toNat - 2 := toNat_sub_two (by omega)
  have hlb1' : (b.usize + 1).toNat = b.usize.toNat + 1 := by rw [hlb]; exact b.usize_succ_toNat
  have hm : (a.usize - b.usize).toNat = a.usize.toNat - b.usize.toNat :=
    USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
  have hm1 : (a.usize - b.usize + 1).toNat = a.usize.toNat - b.usize.toNat + 1 := by
    rw [toNat_succ_of_lt_size (by have := maxBytes_lt; omega), hm]
  let p := divNLoop v.1 b.usize (by omega) v.2 (v.1.get (b.usize - 1) (by have := v.2; omega))
    (v.1.get (b.usize - 2) (by have := v.2; omega)) (a.usize - b.usize + 1)
    (zeros (a.usize - b.usize + 1) (by omega)) u.1 (zeros (b.usize + 1) (by omega)) (by simp)
    (by have := u.2; omega) (by simp only [n_zeros]; omega)
  have hp : b.usize.toNat ≤ p.2.n := by simp only [p, n_divNLoop_snd]; have := u.2; omega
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


/-! ## Newton division -/

@[inline, expose] public def bitLen (a : BigNat) : USize :=
  let n := a.usize
  if h : n = 0 then 0
  else
    have hn : 0 < n.toNat := by
      have : n.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      omega
    ((n - 1) <<< 6) + (a.get (n - 1) (by rw [toNat_pred hn, a.usize_toNat] at *; omega)).log2.toUSize + 1

@[inline, expose] public def pow2 (k : USize) : Res BigNat := shiftLeft (ofUInt64 1) k

/--
Approximates `2^(m + L) / b`, where `m` is the bit length of `b`, by Newton iteration, using only the
top `L + 64` bits of `b`. Division only relies on the result through checked corrections.
-/
@[expose] public def recip (b : BigNat) (L : USize) : Res BigNat :=
  let m := bitLen b
  let b := if m > L + 64 then shiftRight b (m - (L + 64)) else b
  let m := bitLen b
  if _hL : L < 2048 then do return (← divModBasecase (← pow2 (m + L)) b).1
  else do
    let h := (L >>> 1) + 1
    -- `y ≈ 2^(m + h) / b`
    let y ← recip b h
    -- one Newton step: `x = y 2^(L-h) + y (2^(m+h) - b y) / 2^(m + 2h - L)`
    let t ← pow2 (m + h)
    let p ← mul b y
    let sh := m + 2 * h - L
    let base ← shiftLeft y (L - h)
    if cmp p t != .gt then add base (shiftRight (← mul y (sub t p)) sh)
    else
      let d := shiftRight (← mul y (sub p t)) sh
      return if cmp d base == .gt then empty else sub base d
termination_by L.toNat
decreasing_by
  have hL' := not_lt_toNat _hL
  have e : (2048 : USize).toNat = 2048 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hs : (L >>> 1).toNat = L.toNat / 2 := by
    rw [USize.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow]
  have := L.toNat_lt_size
  rw [toNat_succ_of_lt_size (by omega), hs]
  omega

/-- Steps the quotient estimate `q` (with `qb = q * b`) down until `qb ≤ a`. -/
@[expose] public def newtonDown (a b : BigNat) (q qb : BigNat) : BigNat × BigNat := Id.run do
  let mut q := q
  let mut qb := qb
  while cmp qb a == .gt do
    q := sub q (ofUInt64 1)
    qb := sub qb b
  return (q, sub a qb)

/-- Steps the quotient estimate `q` (with `q * b + r = a`) up until `r < b`. -/
@[expose] public def newtonUp (b q r : BigNat) : Res (BigNat × BigNat) := do
  let mut q := q
  let mut r := r
  while cmp r b != .lt do
    q ← add q (ofUInt64 1)
    r := sub r b
  return (q, r)

/--
Corrects the quotient estimate `q` to the exact quotient and remainder. The size check, which a
good estimate always passes, keeps `mul q b` from overflowing.
-/
@[inline, expose] public def newtonFinish (a b q : BigNat) : Res (BigNat × BigNat) :=
  if q.n + b.n ≤ a.n + 2 then do
    let qb ← mul q b
    if cmp qb a == .gt then return newtonDown a b q qb else newtonUp b q (sub a qb)
  else divModBasecase a b

/-- Quotient and remainder by `b ≠ 0` via a Newton reciprocal, for `b ≤ a`. -/
@[expose] public def divModNewton (a b : BigNat) : Res (BigNat × BigNat) := do
  let m := bitLen b
  let n := bitLen a
  let L := n - m + 1
  let x ← recip b L
  -- only the top `L + 64` bits of `a` affect the quotient beyond the final correction
  let s := if n > L + 64 then n - (L + 64) else 0
  newtonFinish a b (shiftRight (← mul (shiftRight a s) x) (m + L - s))

/--
Quotient and remainder. Uses Newton division if both `b` and the quotient have at least 24576 bits
(above the measured break-even point), and long division otherwise.
-/
@[expose] public def divMod (a b : BigNat) : Res (BigNat × BigNat) :=
  let m := bitLen b
  let n := bitLen a
  if m ≥ 24576 && n ≥ m + 24576 then divModNewton a b else divModBasecase a b


/-! ## Greatest common divisor -/

/-- Euclid's algorithm. -/
@[expose] public def gcd (a b : BigNat) : Res BigNat := do
  let mut a := a
  let mut b := b
  while b.usize != 0 do
    (a, b) := (b, (← divMod a b).2)
  return a

/-! ## Modular powers -/

@[expose] public def powModLoop (e m : BigNat) (nbits i : USize) (base acc : BigNat) :
    Res BigNat :=
  if _h : i < nbits then do
    let bit := (getOr0 e (i >>> 6) >>> (i &&& 63).toUInt64) &&& 1
    -- parenthesized so that `do` does not move the continuations into the branches
    let acc ← (if bit == 1 then do return (← divMod (← mul acc base) m).2 else pure acc)
    let base ← (if i + 1 < nbits then do return (← divMod (← mul base base) m).2 else pure base)
    powModLoop e m nbits (i + 1) base acc
  else pure acc
termination_by nbits.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp _h
  rw [toNat_succ_of_lt_size (by have := nbits.toNat_lt_size; omega)]; omega

/-- `a ^ e % m` for `m > 1`. -/
@[expose] public def powMod (a e m : BigNat) : Res BigNat :=
  if e.usize == 0 then pure (ofUInt64 1)
  else do powModLoop e m (log2 e + 1) 0 (← divMod a m).2 (ofUInt64 1)

/-! ## Printing -/

/-- Below this many digits, `chunksRec` converts by repeated division by `10^18`. -/
@[expose] public def decimalBasecaseDigits : Nat := 64

/-- Below this many digits, `toDecimal` converts by repeated division by `10^18` alone. -/
@[expose] public def decimalSplitDigits : Nat := 160

/-- Extends `acc`, which ends in a power of `10^9`, by squares that have at most `n` digits. -/
@[expose] public def decimalPows (n : Nat) : Nat → Array BigNat → Res (Array BigNat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    let p := acc.back!
    if 2 * p.n ≤ n && (2 * p.n + 1) * 8 ≤ maxBytes then do decimalPows n fuel (acc.push (← mul p p))
    else pure acc

/-- Pushes the base-`10^9` chunks of `a` to `acc`, padded with zeros to at least `len` chunks. -/
@[expose] public def chunksPadded (a : BigNat) (len : Nat) (acc : Array UInt32) : Array UInt32 :=
  let target := acc.size + len
  let acc := chunksLoop a acc
  acc ++ Array.replicate (target - acc.size) 0

/--
Pushes the base-`10^9` chunks of `a` to `acc`, padded with zero chunks to at least `len` chunks. At
level `i + 1`, splits `a` by `pows[i]`, which is `10^(9 * 2^i)`, and converts both halves at level
`i`, the low one padded to `2^i` chunks unless the high one is zero.
-/
@[expose] public def chunksRec (pows : Array BigNat) :
    Nat → BigNat → Nat → Array UInt32 → Res (Array UInt32)
  | 0, a, len, acc => pure (chunksPadded a len acc)
  | i + 1, a, len, acc =>
    if h : i < pows.size ∧ decimalBasecaseDigits ≤ a.n ∧ (a.n + 3) * 8 ≤ maxBytes then do
      let p ← divMod a pows[i]
      if p.1.usize == 0 then chunksRec pows i p.2 len acc
      else chunksRec pows i p.1 (len - 2 ^ i) (← chunksRec pows i p.2 (2 ^ i) acc)
    else pure (chunksPadded a len acc)

/-- The decimal representation of `a`. -/
@[expose] public def toDecimal (a : BigNat) : Res String :=
  if a.n < decimalSplitDigits then pure (renderDecimal (chunksLoop a #[])) else do
    let pows ← decimalPows a.n 64 #[ofUInt64 1000000000]
    return renderDecimal (← chunksRec pows pows.size a 0 #[])

/-! ## Parsing -/

/-- Below this many digits, `ofDigitsRec` parses by the chunk loop `ofDigits`. -/
@[expose] public def parseBasecaseDigits : Nat := 1024

/--
Extends `acc`, which ends in `10^(9 * 2^(acc.size - 1))`, by squares until `9 * 2^acc.size` is at
least `len`.
-/
@[expose] public def parsePows (len : Nat) : Nat → Array BigNat → Res (Array BigNat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    let p := acc.back!
    if 9 <<< acc.size < len && (2 * p.n + 1) * 8 ≤ maxBytes then do
      parsePows len fuel (acc.push (← mul p p))
    else pure acc

/--
The value of the decimal digits `b[lo, lo + len)`. At level `i + 1`, splits off the low
`9 * 2^i` digits, parses both parts at level `i` and combines them with `pows[i]`, which is
`10^(9 * 2^i)`.
-/
@[expose] public def ofDigitsRec (pows : Array BigNat) (b : ByteArray) :
    Nat → Nat → Nat → Res BigNat
  | 0, lo, len => ofDigits b lo len
  | i + 1, lo, len =>
    if h : i < pows.size ∧ parseBasecaseDigits < len then
      let l := 9 <<< i
      if l < len then do
        let hi ← ofDigitsRec pows b i lo (len - l)
        let lw ← ofDigitsRec pows b i (lo + (len - l)) l
        if (hi.n + pows[i].n + lw.n + 2) * 8 ≤ maxBytes then add (← mul hi pows[i]) lw
        else ofDigits b lo len
      else ofDigitsRec pows b i lo len
    else ofDigits b lo len

/-- The value of the decimal digits `b[lo, lo + len)`, which must all be digits. -/
@[expose] public def ofDigitsDC (b : ByteArray) (lo len : Nat) : Res BigNat :=
  if len ≤ parseBasecaseDigits then ofDigits b lo len else do
    let pows ← parsePows len 64 #[ofUInt64 1000000000]
    ofDigitsRec pows b pows.size lo len

end Lean.Runtime.Big
