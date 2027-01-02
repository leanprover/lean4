/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Sqrt.Fixed
public import Init.Data.Nat.Big.Div
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: square roots

Zimmermann's Karatsuba square root, as in GMP's `mpn_sqrtrem`: the root of the top half of the
digits and its remainder, recursively, give the root of the whole number with one division by
the root of the top half and one square. The square roots of a few words
(`Init.Data.Nat.Big.Sqrt.Fixed`) are its base cases.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Zimmermann's square root -/

/--
Quotient and remainder by the root `t` of a level, which has its top bit set: by long division,
or `divMod` (for divide-and-conquer division) from `dcDigits` digits on if its scratch space fits
into `maxBytes`.
-/
@[inline, expose] public def sqrtDivMod (x t : BigNat) : Res (BigNat × BigNat) :=
  if t.n < dcDigits ∨ maxBytes < (2 * x.n + 8) * 8 then
    if h : 2 ≤ t.n ∧ t.n ≤ x.n ∧ (x.n + 1) * 8 ≤ maxBytes then pure (knuth x t h)
    else divModBasecase x t
  else divMod x t

/--
One step of Zimmermann's square root: for the root `t` and remainder `r` of `N / 2^(128 l)`,
`(s, q, u)` with the quotient `q` and the remainder `u` of `r * 2^(64 l) + (N / 2^(64 l)) % 2^(64 l)`
by `2 t`, and `s = t * 2^(64 l) + q`. The quotient by `2 t` is half the quotient by `t`.
-/
@[inline, expose] public def sqrtStep (N t r : BigNat) (l : USize) :
    Res (BigNat × BigNat × BigNat) := do
  let x ← joinDigits r (slice N l (l <<< 1)) l
  let d ← sqrtDivMod x t
  let q := shiftRight d.1 1
  let u ← if low64 d.1 &&& 1 == 1 then add d.2 t else pure d.2
  let s ← if q.usize ≤ l then joinDigits t q l else do add (← shiftDigits t l) q
  return (s, q, u)

public theorem sqrtRemRec_dec {n : USize} (h : ¬ n ≤ 2) : (n - (n >>> 1)).toNat < n.toNat := by
  have h2 : 2 < n.toNat := by
    have := not_le_toNat h; rw [two_usize_toNat] at this; exact this
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hs : (n >>> 1).toNat = n.toNat / 2 := by
    rw [USize.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [hs]; omega)), hs]
  omega

/--
`(⌊√N⌋, N - ⌊√N⌋²)` for `N < 2^(128 n)` with `2^(128 n) ≤ 4 N`: the root `t` and remainder of the
top `2 (n - l)` digits, for `l = ⌊n / 2⌋`, by recursion, then `sqrtStep`, and the correction of
`s` by one if `q² > u * 2^(64 l) + N % 2^(64 l)`.
-/
@[expose] public def sqrtRemRec (N : BigNat) (n : USize) : Res (BigNat × BigNat) :=
  if n ≤ 1 then
    let p := sqrtRem2 (getOr0 N 1) (getOr0 N 0)
    pure (ofUInt64 p.1, ofWords2 p.2.1 p.2.2)
  else if _h : n ≤ 2 then
    let p := sqrtRem4 (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
    pure (ofWords2 p.s0 p.s1, ofWords3 p.r0 p.r1 p.r2)
  else match sqrtRemFast N n with
  | some r => pure r
  | none => do
    let l := n >>> 1
    let p ← sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)
    let st ← sqrtStep N p.1 p.2 l
    let U ← joinDigits st.2.2 N l
    let q2 ← mul st.2.1 st.2.1
    if cmp q2 U != .gt then return (st.1, sub U q2)
    else
      let one := ofUInt64 1
      return (sub st.1 one, sub (← add U (sub (← add st.1 st.1) one)) q2)
termination_by n.toNat
decreasing_by exact sqrtRemRec_dec _h

/--
`⌊√N⌋` for `N < 2^(128 n)` with `2^(128 n) ≤ 4 N`, as `sqrtRemRec` without the remainder. The top
level splits off `l = ⌊(n - 1) / 2⌋ < n - l` digits, so that usually `2^(64 l) ≤ u` and the
correction needs no square.
-/
@[expose] public def sqrtTop (N : BigNat) (n : USize) : Res BigNat :=
  if n ≤ 1 then pure (ofUInt64 (sqrtRem2 (getOr0 N 1) (getOr0 N 0)).1)
  else if n ≤ 2 then
    let p := sqrtRem4 (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
    pure (ofWords2 p.s0 p.s1)
  else match sqrtTopFast N n with
  | some r => pure r
  | none => do
    let l := (n - 1) >>> 1
    let p ← sqrtRemRec (slice N (l <<< 1) (n <<< 1)) (n - l)
    let st ← sqrtStep N p.1 p.2 l
    if l < st.2.2.usize then return st.1
    let U ← joinDigits st.2.2 N l
    let q2 ← mul st.2.1 st.2.1
    return if cmp q2 U != .gt then st.1 else sub st.1 (ofUInt64 1)

/--
`⌊√a⌋`: by `isqrtWord` and `sqrtWords2` up to two digits, and otherwise by `sqrtTop` on `a * 4^c`
for the `c` that gives it an even number `2 n` of digits with one of the top two bits set, shifted
back by `c` bits.
-/
@[expose] public def sqrtBig (a : BigNat) : Res BigNat :=
  if a.usize ≤ 1 then pure (ofUInt64 (isqrtWord (low64 a)))
  else if a.usize ≤ 2 then pure (ofUInt64 (sqrtWords2 (getOr0 a 1) (getOr0 a 0)))
  else do
    let bits := bitLen a
    let n := (bits + 127) >>> 7
    let c := ((n <<< 7) - bits) >>> 1
    return shiftRight (← sqrtTop (← shiftLeftIn a (c <<< 1) (n <<< 1)) n) c

end Lean.Runtime.Big
