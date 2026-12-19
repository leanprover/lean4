/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Div

/-!
# Big natural numbers: greatest common divisor

Lehmer's algorithm. Each step takes the leading 128 bits of both numbers, computes a matrix of
digits `M` of determinant `1` with `(a, b) = M (x, y)` for smaller `x` and `y`, and applies `M⁻¹` to
the full numbers in one pass. The matrix comes from two runs of the single-precision phase of GMP's
`mpn_hgcd2`: one on the leading digits, one on the leading digits of the numbers it reduces them to.
It reduces both numbers by about 62 bits per pass.

Nothing about the matrix needs a proof: a step checks that its entries are below `2^63`, that its
determinant is `1`, that both results are nonnegative and that they are smaller than the numbers,
and takes a step of Euclid's algorithm otherwise. This way of checking unverified cofactors follows
François G. Dorais' lean4-mpn (https://github.com/fgdorais/lean4-mpn).
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Digits -/

/-- Euclid's algorithm on digits. -/
@[expose] public def gcdDigit (a b : UInt64) : UInt64 :=
  if _h : b = 0 then a else gcdDigit b (a % b)
termination_by b.toNat
decreasing_by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h' => _h (UInt64.toNat_inj.mp h'))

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

/-- A `2 × 2` matrix of digits. -/
public structure DigitMat where
  u00 : UInt64
  u01 : UInt64
  u10 : UInt64
  u11 : UInt64

/--
The single-precision phase of GMP's `mpn_hgcd2` on `a ≥ b`, with the matrix `M` so far: alternately
subtracts multiples of `b` from `a` and of `a` from `b`, multiplying `M` by the corresponding
elementary matrices, while both stay at least `2^33`. A quotient of `1`, the most common, costs a
comparison rather than a division.
-/
@[expose] public def hgcdHalf (a b u00 u01 u10 u11 fuel : UInt64) : DigitMat :=
  if _hf : fuel = 0 then ⟨u00, u01, u10, u11⟩ else
  let a := a - b
  if a < 0x200000000 then ⟨u00, u01, u10, u11⟩ else
  let (a, u01, u11, stop) :=
    if a ≤ b then (a, u01 + u00, u11 + u10, false)
    else
      let q := a / b
      let r := a % b
      if r < 0x200000000 then (r, u01 + q * u00, u11 + q * u10, true)
      else (r, u01 + (q + 1) * u00, u11 + (q + 1) * u10, false)
  if stop then ⟨u00, u01, u10, u11⟩ else
  let b := b - a
  if b < 0x200000000 then ⟨u00, u01, u10, u11⟩ else
  if b ≤ a then hgcdHalf a b (u00 + u01) u01 (u10 + u11) u11 (fuel - 1)
  else
    let q := b / a
    let r := b % a
    if r < 0x200000000 then ⟨u00 + q * u01, u01, u10 + q * u11, u11⟩
    else hgcdHalf a r (u00 + (q + 1) * u01) u01 (u10 + (q + 1) * u11) u11 (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have : fuel.toNat ≠ 0 := fun h' => _hf (UInt64.toNat_inj.mp (by simpa using h'))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp; omega

/-- `hgcdHalf` from the identity, on either order of `a` and `b`. -/
@[inline, expose] public def hgcdHalf' (a b : UInt64) : DigitMat :=
  if a ≥ b then hgcdHalf a b 1 0 0 1 64
  else
    let m := hgcdHalf b a 1 0 0 1 64
    ⟨m.u11, m.u10, m.u01, m.u00⟩

/-- The high digit of `u x - v y` modulo `2^128`. -/
@[inline, expose] public def combHi (u v xh xl yh yl : UInt64) : UInt64 :=
  u.mulHi xl + u * xh - v.mulHi yl - v * yh - (if u * xl < v * yl then 1 else 0)

/--
A matrix of determinant `1` for the leading 128 bits `ah * 2^64 + al` and `bh * 2^64 + bl` of two
numbers, the larger with its top bit set: `hgcdHalf'` on the leading digits, then on the leading
digits of the numbers the first matrix reduces the leading 128 bits to, and their product.
-/
@[inline, expose] public def hgcd2 (ah al bh bl : UInt64) : DigitMat :=
  if ah < 0x200000000 || bh < 0x200000000 then ⟨1, 0, 0, 1⟩ else
  let m := hgcdHalf' ah bh
  let xh := combHi m.u11 m.u01 ah al bh bl
  let xl := m.u11 * al - m.u01 * bl
  let yh := combHi m.u00 m.u10 bh bl ah al
  let yl := m.u00 * bl - m.u10 * al
  if xh ||| yh < 0x100000000 then m else
  let s := clz64 (xh ||| yh)
  let x := topWord xh xl s
  let y := topWord yh yl s
  if x < 0x200000000 || y < 0x200000000 then m else
  let m₂ := hgcdHalf' x y
  ⟨m.u00 * m₂.u00 + m.u01 * m₂.u10, m.u00 * m₂.u01 + m.u01 * m₂.u11,
    m.u10 * m₂.u00 + m.u11 * m₂.u10, m.u10 * m₂.u01 + m.u11 * m₂.u11⟩

/-- Whether `u00 u11 = u01 u10 + 1`, for entries below `2^63`. -/
@[inline, expose] public def DigitMat.detOne (m : DigitMat) : Bool :=
  let l := m.u01 * m.u10 + 1
  m.u00.mulHi m.u11 == m.u01.mulHi m.u10 + (if l == 0 then 1 else 0) && m.u00 * m.u11 == l

/-! ## Lehmer's step -/

/--
`c[i] := (u x - v y)[i]` and `d[i] := (w y - z x)[i]` for `i < n`, for `u, v, w, z < 2^63`, with a
carry for each in two's complement. Returns whether both carries end at `0`, that is, whether both
differences are nonnegative and fit into `n` digits.
-/
@[expose] public def lehmerLoop (x y : BigNat) (n : USize) (u v w z : UInt64) (i : USize)
    (k1 k2 : UInt64) (c d : BigNat) (hc : n.toNat ≤ c.n) (hd : n.toNat ≤ d.n)
    (_hi : i.toNat ≤ n.toNat) : BigNat × BigNat × Bool :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let xi := getOr0 x i
    let yi := getOr0 y i
    -- `u xi - v yi + k1` as `sh * 2^64 + sl`
    let dl := u * xi - v * yi
    let dh := u.mulHi xi - v.mulHi yi - (if u * xi < v * yi then 1 else 0)
    let sl := dl + k1
    let sh := dh + (if k1 >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) + (if sl < dl then 1 else 0)
    -- `w yi - z xi + k2` as `fh * 2^64 + fl`
    let el := w * yi - z * xi
    let eh := w.mulHi yi - z.mulHi xi - (if w * yi < z * xi then 1 else 0)
    let fl := el + k2
    let fh := eh + (if k2 >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) + (if fl < el then 1 else 0)
    lehmerLoop x y n u v w z (i + 1) sh fh (c.set i (by omega) sl) (d.set i (by omega) fl)
      (by simp; omega) (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else (c, d, k1 == 0 && k2 == 0)
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- The larger digit count of `a` and `b`. -/
@[inline, expose] public def maxUsize (a b : BigNat) : USize :=
  if a.usize < b.usize then b.usize else a.usize

public theorem maxUsize_toNat (a b : BigNat) : (maxUsize a b).toNat = max a.n b.n := by
  have ha := a.usize_toNat
  have hb := b.usize_toNat
  unfold maxUsize
  rw [Nat.max_def]
  split
  · next h => have := USize.lt_iff_toNat_lt.mp h; split <;> omega
  · next h => have := not_lt_toNat h; split <;> omega

public theorem maxUsize_le (a b : BigNat) : (maxUsize a b).toNat * 8 ≤ maxBytes := by
  rw [maxUsize_toNat]; have := a.n_le; have := b.n_le; omega

/--
One step of Lehmer's algorithm on `a` and `b` with at least two digits: the numbers `M⁻¹ (a, b)`
for the matrix `hgcd2` of their leading 128 bits, if they pass the checks.
-/
@[expose] public def lehmerStep (a b : BigNat) : Option (BigNat × BigNat) :=
  let n := maxUsize a b
  let t := n - 1
  let s := clz64 (getOr0 a t ||| getOr0 b t)
  let m := hgcd2 (topWord (getOr0 a t) (getOr0 a (t - 1)) s)
    (topWord (getOr0 a (t - 1)) (getOr0 a (t - 2)) s) (topWord (getOr0 b t) (getOr0 b (t - 1)) s)
    (topWord (getOr0 b (t - 1)) (getOr0 b (t - 2)) s)
  if (m.u01 != 0 || m.u10 != 0) && (m.u00 ||| m.u01 ||| m.u10 ||| m.u11) >>> 63 == 0 &&
      m.detOne then
    match lehmerLoop a b n m.u11 m.u01 m.u00 m.u10 0 0 0 (zeros n (maxUsize_le a b))
        (zeros n (maxUsize_le a b)) (by simp) (by simp) (by simp) with
    | (c, d, ok) =>
      if ok then
        let x := c.normalize
        let y := d.normalize
        if cmp x a != .gt && cmp y b != .gt && (cmp x a == .lt || cmp y b == .lt) then some (x, y)
        else none
      else none
  else none

/-! ## The algorithm -/

/--
A step of the greatest common divisor of `a` and `b ≠ 0`: the greatest common divisor itself and `0`
if either has at most one digit, Lehmer's step if their digit counts differ by at most one, and a
step of Euclid's algorithm otherwise.
-/
@[expose] public def gcdStep (a b : BigNat) : Res (BigNat × BigNat) :=
  if a.usize ≤ 1 then
    let a0 := low64 a
    if b.usize ≤ 1 then pure (ofUInt64 (gcdDigit a0 (low64 b)), empty)
    else if a0 == 0 then pure (b, empty)
    else pure (ofUInt64 (gcdDigit a0 (divModSmall b a0).2), empty)
  else if b.usize ≤ 1 then
    let b0 := low64 b
    pure (ofUInt64 (gcdDigit b0 (divModSmall a b0).2), empty)
  else
    let p := if b.usize + 1 < a.usize || a.usize + 1 < b.usize then none else lehmerStep a b
    match p with
    | some p => pure p
    | none =>
      if cmp a b == .lt then do return (a, (← divMod b a).2)
      else do return (b, (← divMod a b).2)

/-- The greatest common divisor, by `gcdStep`. -/
@[expose] public def gcd (a b : BigNat) : Res BigNat := do
  let mut a := a
  let mut b := b
  while b.usize != 0 do
    (a, b) ← gcdStep a b
  return a

end Lean.Runtime.Big
