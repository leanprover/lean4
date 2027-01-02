/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Linear
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: square roots of a few words

The square roots, with their remainders, of one, two, four, six, eight and ten words: the base
cases and fast paths of `Init.Data.Nat.Big.Sqrt`.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Words -/

public theorem isqrtLoop_dec {n x : UInt64} (h : ¬(x.mulHi x == 0 && x * x ≤ n) = true) :
    ((x + n / x) >>> 1).toNat < x.toNat := by
  have hlt : n.toNat < x.toNat * x.toNat := by
    have hm := UInt64.toNat_mulHi_mul_add x x
    have hn := n.toNat_lt
    by_cases h0 : x.mulHi x = 0
    · have h1 : ¬ x * x ≤ n := by simpa [h0] using h
      have h2 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h1)
      rw [h0] at hm
      simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at hm
      omega
    · have : 0 < (x.mulHi x).toNat := by
        have : (x.mulHi x).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
        omega
      have : 2 ^ 64 ≤ (x.mulHi x).toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ this
      have : n.toNat < 2 ^ 64 := hn
      omega
  have hx : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with e | e
    · rw [e] at hlt; omega
    · exact e
  have hq : n.toNat / x.toNat < x.toNat := (Nat.div_lt_iff_lt_mul hx).mpr hlt
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_div, h1, Nat.shiftRight_eq_div_pow,
    Nat.pow_one]
  have := x.toNat_lt
  generalize n.toNat / x.toNat = d at hq
  generalize x.toNat = c at *
  by_cases ho : c + d < 2 ^ 64
  · rw [Nat.mod_eq_of_lt ho]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Newton's iteration for `⌊√n⌋` from `x`, until `x * x ≤ n`; exact if `⌊√n⌋ ≤ x < 2^62`. -/
@[expose] public def isqrtLoop (n x : UInt64) : UInt64 :=
  if _h : x.mulHi x == 0 && x * x ≤ n then x
  else isqrtLoop n ((x + n / x) >>> 1)
termination_by x.toNat
decreasing_by exact isqrtLoop_dec _h

/--
`⌊√n⌋`, by Newton's iteration from the Newton step `(2^m + n / 2^m) / 2` from `2^m`, for
`m = ⌊(log₂ n + 1) / 2⌋`, which is at most 6% above the root.
-/
@[inline, expose] public def isqrtWord (n : UInt64) : UInt64 :=
  if n ≤ 1 then n
  else
    let m := (n.log2 + 1) >>> 1
    isqrtLoop n ((((1 : UInt64) <<< m) + (n >>> m)) >>> 1)

/--
`(s, rlo, rhi)` with `s = ⌊√N⌋` and `N - s² = rhi * 2^64 + rlo` for `N = hi * 2^64 + lo` with
`2^62 ≤ hi`: the root of `hi` by `isqrtLoop`, then one step of Zimmermann's square root with
half-words as digits.
-/
@[inline, expose] public def sqrtRem2 (hi lo : UInt64) : UInt64 × UInt64 × UInt64 :=
  let t := isqrtLoop hi
    (if hi ≥ 0x8000000000000000 then (0x80000000 : UInt64) + (hi >>> 33) else (0x40000000 : UInt64) + (hi >>> 32))
  let r := hi - t * t
  let d := t <<< 1
  let xl := (r <<< 32) ||| (lo >>> 32)
  let q := UInt64.divWide (r >>> 32) xl d
  let s :=
    -- a quotient of `2^32` overestimates by one
    if q == 0x100000000 then (t <<< 32) + 0xFFFFFFFF
    else
      let u := xl - q * d
      if u >>> 32 != 0 || q * q ≤ (u <<< 32) ||| (lo &&& 0xFFFFFFFF) then (t <<< 32) + q
      else (t <<< 32) + q - 1
  let p := s * s
  (s, lo - p, hi - s.mulHi s - (if lo < p then 1 else 0))

/--
`(s1, s0)` with `s1 * 2^64 + s0 = ⌊√N⌋` for `N = (t² + r) * 2^128 + n1 * 2^64 + n0`, where `t` is the
root and `r = rhi * 2^64 + rlo` the remainder of the top two words: the step of Zimmermann's square
root, with the quotient and remainder by `2 t` from those by `t`.
-/
@[inline, expose] public def sqrtRem4Root (t rlo rhi n1 n0 : UInt64) : UInt64 × UInt64 :=
  -- the quotient `Q = q1 * 2^64 + q0` and remainder `R` of `(rhi * 2^64 + rlo) * 2^64 + n1` by `t`
  let q1 := UInt64.divWide rhi rlo t
  let r1 := rlo - q1 * t
  let q0 := UInt64.divWide r1 n1 t
  let R := n1 - q0 * t
  -- `Q / 2 = 2^64` overestimates by one
  if q1 == 2 then (t, 0xFFFFFFFFFFFFFFFF)
  else
    let q := (q1 <<< 63) ||| (q0 >>> 1)
    -- `u = uhi * 2^64 + ulo` is the remainder by `2 t`
    let odd := q0 &&& 1 == 1
    let ulo := if odd then R + t else R
    let uhi : UInt64 := if odd && ulo < t then 1 else 0
    let qh := q.mulHi q
    if uhi != 0 || qh < ulo || (qh == ulo && q * q ≤ n0) then (t, q)
    else (if q == 0 then t - 1 else t, q - 1)

/-- `(r2, r1, r0)`, the low three words of `N - s²` for `s = s1 * 2^64 + s0`. -/
@[inline, expose] public def subSq4 (n2 n1 n0 s1 s0 : UInt64) : UInt64 × UInt64 × UInt64 :=
  let a0 := s0 * s0
  let a1 := s0.mulHi s0
  let m0 := s0 * s1
  let m1 := s0.mulHi s1
  let x1 := a1 + m0
  let y1 := x1 + m0
  let p2 := m1 + m1 + s1 * s1 + (if x1 < a1 then 1 else 0) + (if y1 < x1 then 1 else 0)
  let d1 := n1 - y1
  let b0 : UInt64 := if n0 < a0 then 1 else 0
  let b1 : UInt64 := (if n1 < y1 then 1 else 0) + (if d1 < b0 then 1 else 0)
  (n2 - p2 - b1, d1 - b0, n0 - a0)

/-- A root `s1 * 2^64 + s0` and a remainder `r2 * 2^128 + r1 * 2^64 + r0`. -/
public structure SqrtRem4Result where
  s1 : UInt64
  s0 : UInt64
  r2 : UInt64
  r1 : UInt64
  r0 : UInt64

/--
The root `s1 * 2^64 + s0 = ⌊√N⌋` and the remainder `N - ⌊√N⌋² = r2 * 2^128 + r1 * 2^64 + r0` of
`N = n3 * 2^192 + n2 * 2^128 + n1 * 2^64 + n0` with `2^62 ≤ n3`: one step of Zimmermann's square root
on `sqrtRem2`.
-/
@[inline, expose] public def sqrtRem4 (n3 n2 n1 n0 : UInt64) : SqrtRem4Result :=
  let p := sqrtRem2 n3 n2
  let s := sqrtRem4Root p.1 p.2.1 p.2.2 n1 n0
  let r := subSq4 n2 n1 n0 s.1 s.2
  ⟨s.1, s.2, r.1, r.2.1, r.2.2⟩

/--
`⌊√a⌋` for `a = a1 * 2^64 + a0` with `a1 ≠ 0`: `sqrtRem2` on `a * 4^c` for the `c` that sets one of
the top two bits, and the root shifted back.
-/
@[inline, expose] public def sqrtWords2 (a1 a0 : UInt64) : UInt64 :=
  let sh := (63 - a1.log2) &&& 62
  let hi := (a1 <<< sh) ||| ((a0 >>> 1) >>> (63 - sh))
  (sqrtRem2 hi (a0 <<< sh)).1 >>> (sh >>> 1)

/-! ## Fixed sizes

Zimmermann's square root of six, eight and ten words in local variables, on `sqrtRem4`, with the
root of the top four or six words as the divisor `t` of two or three words. Each returns a flag,
which is `false` in the rare cases that it leaves to the general code: a quotient by `t` of `2`
times the digit base, and, where the remainder is needed, a root that is one too big.
-/

/--
A root `s2 * 2^128 + s1 * 2^64 + s0` and a remainder `r3 * 2^192 + r2 * 2^128 + r1 * 2^64 + r0`,
which are correct if `ok`.
-/
public structure SqrtRem6Result where
  ok : Bool
  s2 : UInt64
  s1 : UInt64
  s0 : UInt64
  r3 : UInt64
  r2 : UInt64
  r1 : UInt64
  r0 : UInt64

/--
The root `⌊√N⌋` and the remainder `N - ⌊√N⌋²` of the six words `N` with `2^62 ≤ n5`, if `ok`: one
step of Zimmermann's square root on `sqrtRem4`, with one-word digits.
-/
@[inline, expose] public def sqrtRem6 (n5 n4 n3 n2 n1 n0 : UInt64) : SqrtRem6Result :=
  let p := sqrtRem4 n5 n4 n3 n2
  let t1 := p.s1; let t0 := p.s0
  let b := reduce2 p.r2 p.r1 p.r0 t1 t0
  let d := div3by2 b.b1 b.b0 n1 t1 t0
  let q := topBit b.ge ||| (d.1 >>> 1)
  -- the remainder by `2 t`
  let odd := d.1 &&& 1 == 1
  let u0' := addc d.2.2 t0 0
  let u1' := addc d.2.1 t1 u0'.2
  let u0 := if odd then u0'.1 else d.2.2
  let u1 := if odd then u1'.1 else d.2.1
  let u2 := if odd then u1'.2 else 0
  -- `u * 2^64 + n0 - q²`, which is negative only if the root is one too big
  let qq := mulAdd q q 0 0
  let e0 := subb n0 qq.1 0
  let e1 := subb u0 qq.2 e0.2
  let e2 := subb u1 0 e1.2
  let e3 := subb u2 0 e2.2
  ⟨!b.bad && e3.2 == 0, t1, t0, q, e3.1, e2.1, e1.1, e0.1⟩

/-- A root `s3 * 2^192 + s2 * 2^128 + s1 * 2^64 + s0`, which is correct if `ok`. -/
public structure Sqrt8Result where
  ok : Bool
  s3 : UInt64
  s2 : UInt64
  s1 : UInt64
  s0 : UInt64

/--
The root `⌊√N⌋` of the eight words `N` with `2^62 ≤ n7`, if `ok`: one step of Zimmermann's square
root on `sqrtRem6`, with one-word digits.
-/
@[inline, expose] public def sqrt8 (n7 n6 n5 n4 n3 n2 n1 n0 : UInt64) : Sqrt8Result :=
  let p := sqrtRem6 n7 n6 n5 n4 n3 n2
  let t2 := p.s2; let t1 := p.s1; let t0 := p.s0
  let b := reduce3 p.r3 p.r2 p.r1 p.r0 t2 t1 t0
  let d := div4by3 b.b2 b.b1 b.b0 n1 t2 t1 t0
  let q := topBit b.ge ||| (d.q >>> 1)
  let odd := d.q &&& 1 == 1
  let c2 := d.r2; let c1 := d.r1; let c0 := d.r0
  let u0' := addc c0 t0 0
  let u1' := addc c1 t1 u0'.2
  let u2' := addc c2 t2 u1'.2
  -- no correction if the remainder `u` by `2 t` is at least `2^64`
  let big := if odd then u2'.2 != 0 || u2'.1 != 0 || u1'.1 != 0 else c2 != 0 || c1 != 0
  let u0 := if odd then u0'.1 else c0
  let qq := mulAdd q q 0 0
  let f0 := subb n0 qq.1 0
  let f1 := subb u0 qq.2 f0.2
  ⟨p.ok && !b.bad, t2, t1, t0, if !big && f1.2 != 0 then q - 1 else q⟩

/-- A root of the five words `s4, …, s0` and a remainder of the six words `r5, …, r0`, which are
correct if `ok`. -/
public structure SqrtRem10Result where
  ok : Bool
  s4 : UInt64
  s3 : UInt64
  s2 : UInt64
  s1 : UInt64
  s0 : UInt64
  r5 : UInt64
  r4 : UInt64
  r3 : UInt64
  r2 : UInt64
  r1 : UInt64
  r0 : UInt64

/--
The root `⌊√N⌋` and the remainder `N - ⌊√N⌋²` of the ten words `N` with `2^62 ≤ n9`, if `ok`: one
step of Zimmermann's square root on `sqrtRem6`, with two-word digits.
-/
@[inline, expose] public def sqrtRem10 (n9 n8 n7 n6 n5 n4 n3 n2 n1 n0 : UInt64) : SqrtRem10Result :=
  let p := sqrtRem6 n9 n8 n7 n6 n5 n4
  let t2 := p.s2; let t1 := p.s1; let t0 := p.s0
  let b := reduce3 p.r3 p.r2 p.r1 p.r0 t2 t1 t0
  let d := div4by3 b.b2 b.b1 b.b0 n3 t2 t1 t0
  let e := div4by3 d.r2 d.r1 d.r0 n2 t2 t1 t0
  let q1 := topBit b.ge ||| (d.q >>> 1)
  let q0 := ((d.q &&& 1) <<< 63) ||| (e.q >>> 1)
  let odd := e.q &&& 1 == 1
  let c2 := e.r2; let c1 := e.r1; let c0 := e.r0
  let u0' := addc c0 t0 0
  let u1' := addc c1 t1 u0'.2
  let u2' := addc c2 t2 u1'.2
  let u0 := if odd then u0'.1 else c0
  let u1 := if odd then u1'.1 else c1
  let u2 := if odd then u2'.1 else c2
  let u3 := if odd then u2'.2 else 0
  -- `q² = w3 * 2^192 + w2 * 2^128 + w1 * 2^64 + w0`
  let a0 := mulAdd q0 q0 0 0
  let m := mulAdd q0 q1 0 0
  let x0 := addc a0.2 m.1 0
  let x1 := addc x0.1 m.1 0
  let a2 := mulAdd q1 q1 m.2 (x0.2 + x1.2)
  let x2 := addc a2.1 m.2 0
  let f0 := subb n0 a0.1 0
  let f1 := subb n1 x1.1 f0.2
  let f2 := subb u0 x2.1 f1.2
  let f3 := subb u1 (a2.2 + x2.2) f2.2
  let f4 := subb u2 0 f3.2
  let f5 := subb u3 0 f4.2
  ⟨p.ok && !b.bad && f5.2 == 0, t2, t1, t0, q1, q0, f5.1, f4.1, f3.1, f2.1, f1.1, f0.1⟩

/-! ## Small constructors -/

/-- The `BigNat` with the digits `d0, d1, d2`. -/
@[inline, expose] public def ofWords3 (d0 d1 d2 : UInt64) : BigNat :=
  ((((zeros 3 (by rw [three_usize_toNat]; have := twentyfour_le_maxBytes; omega)).set 0
    (by simp [three_usize_toNat]) d0).set 1 (by simp [three_usize_toNat]) d1).set 2
    (by simp [three_usize_toNat]) d2).normalize

/-- The `BigNat` with the digits `d0, d1, d2, d3`. -/
@[inline, expose] public def ofWords4 (d0 d1 d2 d3 : UInt64) : BigNat :=
  (((((zeros 4 (by rw [four_usize_toNat]; have := fortyeight_le_maxBytes; omega)).set 0
    (by simp [four_usize_toNat]) d0).set 1 (by simp [four_usize_toNat]) d1).set 2
    (by simp [four_usize_toNat]) d2).set 3 (by simp [four_usize_toNat]) d3).normalize

/-- The `BigNat` with the digits `d0, …, d4`. -/
@[inline, expose] public def ofWords5 (d0 d1 d2 d3 d4 : UInt64) : BigNat :=
  ((((((zeros 5 (by rw [five_usize_toNat]; have := fortyeight_le_maxBytes; omega)).set 0
    (by simp [five_usize_toNat]) d0).set 1 (by simp [five_usize_toNat]) d1).set 2
    (by simp [five_usize_toNat]) d2).set 3 (by simp [five_usize_toNat]) d3).set 4
    (by simp [five_usize_toNat]) d4).normalize

/-- The `BigNat` with the digits `d0, …, d5`. -/
@[inline, expose] public def ofWords6 (d0 d1 d2 d3 d4 d5 : UInt64) : BigNat :=
  (((((((zeros 6 (by rw [six_usize_toNat]; have := fortyeight_le_maxBytes; omega)).set 0
    (by simp [six_usize_toNat]) d0).set 1 (by simp [six_usize_toNat]) d1).set 2
    (by simp [six_usize_toNat]) d2).set 3 (by simp [six_usize_toNat]) d3).set 4
    (by simp [six_usize_toNat]) d4).set 5 (by simp [six_usize_toNat]) d5).normalize

/--
The root and remainder of `N < 2^(128 n)` with `2^(128 n) ≤ 4 N` by `sqrtRem6` for `n = 3` and
`sqrtRem10` for `n = 5`, unless their flag is `false`.
-/
@[inline, expose] public def sqrtRemFast (N : BigNat) (n : USize) : Option (BigNat × BigNat) :=
  if n == 3 then
    let p := sqrtRem6 (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
    if p.ok then some (ofWords3 p.s0 p.s1 p.s2, ofWords4 p.r0 p.r1 p.r2 p.r3) else none
  else if n == 5 then
    let p := sqrtRem10 (getOr0 N 9) (getOr0 N 8) (getOr0 N 7) (getOr0 N 6) (getOr0 N 5)
      (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
    if p.ok then
      some (ofWords5 p.s0 p.s1 p.s2 p.s3 p.s4, ofWords6 p.r0 p.r1 p.r2 p.r3 p.r4 p.r5)
    else none
  else none

/--
The root of `N < 2^(128 n)` with `2^(128 n) ≤ 4 N` by `sqrtRem6` for `n = 3` and `sqrt8` for
`n = 4`, unless their flag is `false`.
-/
@[inline, expose] public def sqrtTopFast (N : BigNat) (n : USize) : Option BigNat :=
  if n == 3 then
    let p := sqrtRem6 (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
    if p.ok then some (ofWords3 p.s0 p.s1 p.s2) else none
  else if n == 4 then
    let p := sqrt8 (getOr0 N 7) (getOr0 N 6) (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2)
      (getOr0 N 1) (getOr0 N 0)
    if p.ok then some (ofWords4 p.s0 p.s1 p.s2 p.s3) else none
  else none

end Lean.Runtime.Big
