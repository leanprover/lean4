/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Kernel
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: Lehmer's gcd step

Each Lehmer step takes the leading 128 bits of both numbers, computes a matrix of digits `M` of
determinant `1` with `(a, b) = M (x, y)` for smaller `x` and `y`, and applies `M⁻¹` to the full
numbers in one pass. The matrix comes from two runs of the single-precision phase of GMP's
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

/-! ## Digit matrices -/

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

/-- `lehmerLoop` for `x` and `y` of at least `n` digits, which reads them without a bounds check. -/
@[expose] public def lehmerLoopFull (x y : BigNat) (n : USize) (hx : n.toNat ≤ x.n)
    (hy : n.toNat ≤ y.n) (u v w z : UInt64) (i : USize) (k1 k2 : UInt64) (c d : BigNat)
    (hc : n.toNat ≤ c.n) (hd : n.toNat ≤ d.n) (_hi : i.toNat ≤ n.toNat) : BigNat × BigNat × Bool :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let xi := x.get i (by omega)
    let yi := y.get i (by omega)
    let dl := u * xi - v * yi
    let dh := u.mulHi xi - v.mulHi yi - (if u * xi < v * yi then 1 else 0)
    let sl := dl + k1
    let sh := dh + (if k1 >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) + (if sl < dl then 1 else 0)
    let el := w * yi - z * xi
    let eh := w.mulHi yi - z.mulHi xi - (if w * yi < z * xi then 1 else 0)
    let fl := el + k2
    let fh := eh + (if k2 >>> 63 == 1 then 0xFFFFFFFFFFFFFFFF else 0) + (if fl < el then 1 else 0)
    lehmerLoopFull x y n hx hy u v w z (i + 1) sh fh (c.set i (by omega) sl) (d.set i (by omega) fl)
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
`n` digits to overwrite: those of `s`, shrunk in place, if it has at least `n` digits, and fresh
zeros otherwise.
-/
@[inline, expose] public def scratch (s : BigNat) (n : USize) (h : n.toNat * 8 ≤ maxBytes) : BigNat :=
  if hs : n ≤ s.usize then
    s.take n (by have := USize.le_iff_toNat_le.mp hs; rw [usize_toNat] at this; exact this)
  else zeros n h

@[simp] public theorem n_scratch (s : BigNat) (n : USize) (h) : (scratch s n h).n = n.toNat := by
  unfold scratch; split <;> simp

/--
The matrix `S = hgcd2 ah al bh bl` of a window of `a` and `b`, and `S⁻¹ (a, b)`, if `S` passes the
checks of a Lehmer step: entries below `2^63`, determinant `1`, and nonnegative results. The results
are written over the digits of `sa` and `sb`, which callers pass the numbers of the previous step
in, so that a run of steps does not allocate.
-/
@[inline, expose] public def lehmerWin (a b : BigNat) (ah al bh bl : UInt64) (sa sb : BigNat) :
    Option (DigitMat × BigNat × BigNat) :=
  let m := hgcd2 ah al bh bl
  if (m.u01 != 0 || m.u10 != 0) && (m.u00 ||| m.u01 ||| m.u10 ||| m.u11) >>> 63 == 0 &&
      m.detOne then
    let n := maxUsize a b
    let c := scratch sa n (maxUsize_le a b)
    let d := scratch sb n (maxUsize_le a b)
    have hc : c.n = n.toNat := n_scratch ..
    have hd : d.n = n.toNat := n_scratch ..
    let r :=
      if h : n ≤ a.usize ∧ n ≤ b.usize then
        have ha := USize.le_iff_toNat_le.mp h.1
        have hb := USize.le_iff_toNat_le.mp h.2
        lehmerLoopFull a b n (by rw [a.usize_toNat] at ha; exact ha)
          (by rw [b.usize_toNat] at hb; exact hb) m.u11 m.u01 m.u00 m.u10 0 0 0 c d (by omega)
          (by omega) (by simp)
      else lehmerLoop a b n m.u11 m.u01 m.u00 m.u10 0 0 0 c d (by omega) (by omega) (by simp)
    match r with
    | (c, d, ok) => if ok then some (m, c.normalize, d.normalize) else none
  else none

/-- `lehmerWin` on the leading 128 bits of `a` and `b`, of at most `n` digits. -/
@[inline, expose] public def lehmerTop (a b : BigNat) (n : USize) (sa sb : BigNat) :
    Option (DigitMat × BigNat × BigNat) :=
  let t := n - 1
  let s := clz64 (getOr0 a t ||| getOr0 b t)
  lehmerWin a b (topWord (getOr0 a t) (getOr0 a (t - 1)) s)
    (topWord (getOr0 a (t - 1)) (getOr0 a (t - 2)) s) (topWord (getOr0 b t) (getOr0 b (t - 1)) s)
    (topWord (getOr0 b (t - 1)) (getOr0 b (t - 2)) s) sa sb

/--
The numbers `x` and `y` that a step of `gcd` reduces two numbers to, and the numbers `sx` and `sy`
that the next Lehmer step writes its results over.
-/
public structure GcdNext where
  x : BigNat
  y : BigNat
  sx : BigNat
  sy : BigNat

/--
One step of Lehmer's algorithm on `a` and `b` with at least two digits: the numbers `M⁻¹ (a, b)`
for the matrix `hgcd2` of their leading 128 bits, if they pass the checks, written over `sa` and
`sb`; and `a` and `b`, to write the next step over.
-/
@[expose] public def lehmerStep (a b sa sb : BigNat) : Option GcdNext :=
  match lehmerTop a b (maxUsize a b) sa sb with
  | some (_, x, y) =>
    if cmp x a != .gt && cmp y b != .gt && (cmp x a == .lt || cmp y b == .lt) then some ⟨x, y, a, b⟩
    else none
  | none => none

/-! ## Two digits -/

/--
The greatest common divisor of `ah * 2^64 + al` and `bh * 2^64 + bl` by Euclid's algorithm on two
digits, with the lower bound `quot21` of each quotient, until `b` has one digit. It is `0` if `b` is
`0` while `a` has two digits or after `fuel` steps, and otherwise the greatest common divisor.
-/
@[expose] public def gcd21 : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, _ => 0
  | fuel + 1, ah, al, bh, bl =>
    if bh == 0 then
      if bl == 0 then (if ah == 0 then al else 0)
      else gcdDigit bl (rem21 ah al bl)
    else if lt21 ah al bh bl then gcd21 fuel bh bl ah al
    else
      let q := quot21 ah bh
      let pl := q * bl
      let ph := q * bh + UInt64.mulHi q bl
      gcd21 fuel bh bl (ah - ph - (if al < pl then 1 else 0)) (al - pl)

end Lean.Runtime.Big
