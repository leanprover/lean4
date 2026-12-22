/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: digit operations

The operations on 64-bit digits that the loops of the other modules are built from: addition with
carry, subtraction with borrow, multiply-add and division of two digits by one; Möller and
Granlund's division of three digits by two with a reciprocal, its exact check, and the quotient
digit estimates of long division; and the binary gcd of digits. None of them allocates.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Digit arithmetic

The digit loops use only these operations, each of which returns a low and a high digit.
-/

/-- `a + b + k = lo + hi * 2^64`; for a carry `k ≤ 1`, `hi` is again a carry. -/
@[inline, expose] public def addc (a b k : UInt64) : UInt64 × UInt64 :=
  let s := a + b
  let t := s + k
  (t, (if s < a then 1 else 0) + (if t < s then 1 else 0))

/-- `a - b - k = lo - hi * 2^64`; for a borrow `k ≤ 1`, `hi` is again a borrow. -/
@[inline, expose] public def subb (a b k : UInt64) : UInt64 × UInt64 :=
  let d := a - b
  (d - k, (if a < b then 1 else 0) + (if d < k then 1 else 0))

/-- `a * b + c + k = lo + hi * 2^64`. -/
@[inline, expose] public def mulAdd (a b c k : UInt64) : UInt64 × UInt64 :=
  let lo := a * b
  let hi := a.mulHi b
  let l1 := lo + c
  let h1 := hi + (if l1 < lo then 1 else 0)
  let l2 := l1 + k
  (l2, h1 + (if l2 < l1 then 1 else 0))

/-- The quotient and remainder of `r * 2^64 + a` by `d`, for `r < d`. -/
@[inline, expose] public def divStep (r a d : UInt64) : UInt64 × UInt64 :=
  let q := UInt64.divWide r a d
  (q, a - q * d)

/-! ## Word division -/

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

/--
The reciprocal `⌊(2^192 - 1) / (d1 * 2^64 + d0)⌋ - 2^64` of a divisor with `2^63 ≤ d1`, as computed
by GMP's `invert_pi1`. `estimate` checks every quotient digit it computes with it, so nothing relies
on this value being right.
-/
@[expose] public def recip32 (d1 d0 : UInt64) : UInt64 :=
  -- `⌊(2^128 - 1) / d1⌋ - 2^64`
  let v := UInt64.divWide (~~~d1) 0xFFFFFFFFFFFFFFFF d1
  let p := d1 * v + d0
  let ov := p < d0
  let ge := p ≥ d1
  let v := if ov then (if ge then v - 2 else v - 1) else v
  let p := if ov then (if ge then p - d1 - d1 else p - d1) else p
  let t1 := UInt64.mulHi d0 v
  let t0 := d0 * v
  let p := p + t1
  if p < t1 then
    if p > d1 || (p == d1 && t0 ≥ d0) then v - 2 else v - 1
  else v

/--
Möller and Granlund's division of `n2 * 2^128 + n1 * 2^64 + n0` by `d1 * 2^64 + d0` with the
reciprocal `dinv` (`recip32`), as GMP's `udiv_qr_3by2`: the quotient digit and the two digits of the
remainder, correct if `dinv` is and `n2 * 2^64 + n1 < d1 * 2^64 + d0`.
-/
@[inline, expose] public def div32 (dinv n2 n1 n0 d1 d0 : UInt64) : UInt64 × UInt64 × UInt64 :=
  let lo := n2 * dinv
  let q0 := lo + n1
  let q := UInt64.mulHi n2 dinv + n2 + (if q0 < lo then 1 else 0)
  -- `(r1, r0) := (n1 - d1 q, n0) - (d1, d0) - d0 q`, modulo `2^128`
  let r1 := n1 - d1 * q
  let t1 := UInt64.mulHi d0 q
  let t0 := d0 * q
  let r0 := n0 - d0
  let r1 := r1 - d1 - (if n0 < d0 then 1 else 0)
  let r1 := r1 - t1 - (if r0 < t0 then 1 else 0)
  let r0 := r0 - t0
  -- the candidate `q + 1` is one too big exactly if `r1 ≥ q0`
  let m : UInt64 := 0 - (if r1 ≥ q0 then 1 else 0)
  let q := q + 1 + m
  let r0 := r0 + (m &&& d0)
  let r1 := r1 + (m &&& d1) + (if r0 < (m &&& d0) then 1 else 0)
  -- a rare final correction, when the remainder is still at least the divisor
  let f : UInt64 := if r1 > d1 || (r1 == d1 && r0 ≥ d0) then 1 else 0
  let m : UInt64 := 0 - f
  (q + f, r1 - (m &&& d1) - (if r0 < (m &&& d0) then 1 else 0), r0 - (m &&& d0))

/-- Whether `q * (d1 * 2^64 + d0) + r1 * 2^64 + r0 = n2 * 2^128 + n1 * 2^64 + n0` with
`r1 * 2^64 + r0 < d1 * 2^64 + d0`, exactly. -/
@[inline, expose] public def div32Ok (n2 n1 n0 d1 d0 q r1 r0 : UInt64) : Bool :=
  let l0 := q * d0
  let h0 := UInt64.mulHi q d0
  let l1 := q * d1
  let h1 := UInt64.mulHi q d1
  let s0 := l0 + r0
  let u := h0 + l1
  let u2 := u + r1
  let s1 := u2 + (if s0 < l0 then 1 else 0)
  let s2 := h1 + (if u < h0 then 1 else 0) + (if u2 < u then 1 else 0) + (if s1 < u2 then 1 else 0)
  s0 == n0 && s1 == n1 && s2 == n2 && (r1 < d1 || (r1 == d1 && r0 < d0))

/--
The quotient digit of `uh * 2^128 + ul * 2^64 + u2` by `vtop * 2^64 + vsec`, by `div32` with the
reciprocal `dinv` if its result checks, and by `trial` otherwise.
-/
@[inline, expose] public def estimate (dinv uh ul u2 vtop vsec : UInt64) : UInt64 :=
  let t := div32 dinv uh ul u2 vtop vsec
  if div32Ok uh ul u2 vtop vsec t.1 t.2.1 t.2.2 then t.1 else trial uh ul u2 vtop vsec

/--
Knuth's test of the two-digit estimate `q0 + q1 * 2^64` with remainder `r0 + r1 * 2^64` by the
third divisor digit `v3` and the next dividend digit `w`: whether `(q0 + q1 * 2^64) * v3` exceeds
`(r0 + r1 * 2^64) * 2^64 + w`.
-/
@[inline, expose] public def test2 (q0 q1 r0 r1 v3 w : UInt64) : Bool :=
  let l0 := q0 * v3
  let h0 := q0.mulHi v3
  let l1 := q1 * v3
  let p1 := h0 + l1
  let p2 := q1.mulHi v3 + (if p1 < h0 then 1 else 0)
  r1 < p2 || (r1 == p2 && (r0 < p1 || (r0 == p1 && w < l0)))

/--
The two quotient digits of the window `u[j..j+n+2)` by `v` from its top five digits by two
`div32` steps and up to two corrections by `test2`, if the steps check, so that they are never
too small.
-/
@[inline, expose] public def estimate2 (dinv w4 w3 w2 w1 w0 v1 v2 v3 : UInt64) : UInt64 × UInt64 × Bool :=
  let a := div32 dinv w4 w3 w2 v1 v2
  let b := div32 dinv a.2.1 a.2.2 w1 v1 v2
  let ok := div32Ok w4 w3 w2 v1 v2 a.1 a.2.1 a.2.2 && div32Ok a.2.1 a.2.2 w1 v1 v2 b.1 b.2.1 b.2.2
  -- `(q0, q1)`, `(r0, r1)`: the quotient and remainder of the top four digits by `v1 v2`
  if test2 b.1 a.1 b.2.2 b.2.1 v3 w0 then
    let q1 := if b.1 == 0 then a.1 - 1 else a.1
    let q0 := b.1 - 1
    let r0 := b.2.2 + v2
    let r1 := b.2.1 + v1 + (if r0 < v2 then 1 else 0)
    let c := (b.2.1 + v1 < v1) || (r1 < b.2.1 + v1)
    if !c && test2 q0 q1 r0 r1 v3 w0 then
      (if q0 == 0 then q1 - 1 else q1, q0 - 1, ok)
    else (q1, q0, ok)
  else (a.1, b.1, ok)

/-! ## Word gcd -/

/-- `x` without its trailing zero bits, for `x ≠ 0`. -/
@[inline, expose] public def oddPart (x : UInt64) : UInt64 := x >>> (x &&& (0 - x)).log2

public theorem oddPart_le (x : UInt64) : (oddPart x).toNat ≤ x.toNat := by
  rw [oddPart, UInt64.toNat_shiftRight]; exact Nat.shiftRight_le _ _

/--
The greatest common divisor of `a` and `b`, each odd or `0`, by Stein's algorithm: the difference
of two odd numbers is even, and dropping its trailing zero bits keeps the divisors in common with
an odd number.
-/
@[expose] public def gcdOdd (a b : UInt64) : UInt64 :=
  if _h : a = 0 then b
  else if _h' : b = 0 ∨ a = b then a
  else if _h'' : a < b then gcdOdd a (oddPart (b - a))
  else gcdOdd (oddPart (a - b)) b
termination_by a.toNat + b.toNat
decreasing_by
  · have h1 := oddPart_le (b - a)
    have h2 : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt _h'')
    have h3 : a.toNat ≠ 0 := fun h => _h (UInt64.toNat_inj.mp (by simpa using h))
    have h4 := UInt64.lt_iff_toNat_lt.mp _h''
    omega
  · have h1 := oddPart_le (a - b)
    have h5 : b ≤ a := UInt64.not_lt.mp _h''
    have h2 : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ h5
    have h3 : b.toNat ≠ 0 := fun h => _h' (Or.inl (UInt64.toNat_inj.mp (by simpa using h)))
    have h6 : a.toNat ≠ b.toNat := fun h => _h' (Or.inr (UInt64.toNat_inj.mp h))
    have h4 := UInt64.le_iff_toNat_le.mp h5
    omega

/-- Euclid's algorithm on digits. -/
@[expose] public def gcdDigit (a b : UInt64) : UInt64 :=
  if _h : b = 0 then a else gcdDigit b (a % b)
termination_by b.toNat
decreasing_by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h' => _h (UInt64.toNat_inj.mp h'))

/--
The greatest common divisor of two digits by Stein's binary algorithm (`gcdOdd` on their odd
parts), which is faster than `gcdDigit` on full digits.
-/
@[expose] public def gcdWord (a b : UInt64) : UInt64 :=
  if a = 0 then b else if b = 0 then a else
  let za := (a &&& (0 - a)).log2
  let zb := (b &&& (0 - b)).log2
  gcdOdd (a >>> za) (b >>> zb) <<< (if za < zb then za else zb)

/-- The number of leading zero bits of `x`, and `63` for `x = 0`. -/
@[inline, expose] public def clz64 (x : UInt64) : UInt64 :=
  let n0 : UInt64 := if x >>> 32 == 0 then 32 else 0
  let x := x <<< n0
  let n1 : UInt64 := if x >>> 48 == 0 then 16 else 0
  let x := x <<< n1
  let n2 : UInt64 := if x >>> 56 == 0 then 8 else 0
  let x := x <<< n2
  let n3 : UInt64 := if x >>> 60 == 0 then 4 else 0
  let x := x <<< n3
  let n4 : UInt64 := if x >>> 62 == 0 then 2 else 0
  let x := x <<< n4
  let n5 : UInt64 := if x >>> 63 == 0 then 1 else 0
  n0 + n1 + n2 + n3 + n4 + n5

/-- The high digit of `(hi * 2^64 + lo) * 2^s`, for `s < 64`. -/
@[inline, expose] public def topWord (hi lo s : UInt64) : UInt64 :=
  (hi <<< s) ||| ((lo >>> 1) >>> (63 - s))

/-! ## Two-word arithmetic -/

/-- `(hi * 2^64 + lo) % d` for `d ≠ 0`. -/
@[inline, expose] public def rem21 (hi lo d : UInt64) : UInt64 :=
  lo - UInt64.divWide (hi % d) lo d * d

/-- Whether `ah * 2^64 + al < bh * 2^64 + bl`. -/
@[inline, expose] public def lt21 (ah al bh bl : UInt64) : Bool := ah < bh || (ah == bh && al < bl)

/-- A lower bound `q ≥ 1` of the quotient of `ah * 2^64 + al ≥ bh * 2^64 + bl` with `bh ≠ 0`. -/
@[inline, expose] public def quot21 (ah bh : UInt64) : UInt64 :=
  let q := ah / (bh + 1)
  if q == 0 then 1 else q

end Lean.Runtime.Big
