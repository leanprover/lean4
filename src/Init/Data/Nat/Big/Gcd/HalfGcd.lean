/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Gcd.Lehmer
public import Init.Data.Nat.Big.Div
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: half-gcd

Half-gcd (Schönhage, Möller) computes the matrix that halves two numbers of `n` digits from the
matrices of their top halves, recursively, and applies matrices with the generic multiplication,
so that a reduction costs `O(M(n) log n)` rather than `O(n²)`. Its matrices are not checked:
`tests/verif` proves that each has determinant `1` and relates the numbers exactly, whatever
the quotients. A matrix that does not reduce enough only costs time, and an operation that would
not fit into `maxBytes` makes the step fall back to Lehmer's.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Half-gcd -/

/--
A `2 × 2` matrix of `BigNat`s. Half-gcd reduces `(a, b)` to `(x, y)` with `(a, b) = M (x, y)`,
that is `a = u00 x + u01 y` and `b = u10 x + u11 y`, for a matrix `M` of determinant `1`.
-/
public structure BigMat where
  u00 : BigNat
  u01 : BigNat
  u10 : BigNat
  u11 : BigNat

/-- The identity matrix, as a function so that it is not a module-level constant. -/
@[inline, expose] public def BigMat.one (_ : Unit) : BigMat :=
  ⟨ofUInt64 1, empty, empty, ofUInt64 1⟩

/-- `a * b`, or `none` if the product might not fit into `maxBytes`. -/
@[inline, expose] public def mulO (a b : BigNat) : Option BigNat :=
  if (a.n + b.n + 1) * 8 ≤ maxBytes then some (mul a b).get else none

/-- `a + b`, or `none` if the sum might not fit into `maxBytes`. -/
@[inline, expose] public def addO (a b : BigNat) : Option BigNat :=
  if (max a.n b.n + 1) * 8 ≤ maxBytes then some (add a b).get else none

/-- `a + q * b`. -/
@[inline, expose] public def addMulO (a q b : BigNat) : Option BigNat := do addO a (← mulO q b)

/-- `a * 2^(64 k)`, or `none` if it might not fit into `maxBytes`. -/
@[inline, expose] public def shiftO (a : BigNat) (k : USize) : Option BigNat :=
  if (a.n + k.toNat) * 8 ≤ maxBytes then some (shiftDigits a k).get else none

/-- Quotient and remainder, or `none` if they might not fit into `maxBytes`. -/
@[inline, expose] public def divModO (a b : BigNat) : Option (BigNat × BigNat) :=
  if (2 * a.n + 8) * 8 ≤ maxBytes then some (divMod a b).get else none

/-- `c[i] := (u x + v y + k)[i]` for `i < n`, with the carry `k`. -/
@[expose] public def mulAdd2Loop (x y : BigNat) (n : USize) (u v : UInt64) (i : USize) (k : UInt64)
    (c : BigNat) (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let xi := getOr0 x i
    let yi := getOr0 y i
    let pl := u * xi
    let l1 := pl + v * yi
    let h1 := u.mulHi xi + v.mulHi yi + (if l1 < pl then 1 else 0)
    let l2 := l1 + k
    mulAdd2Loop x y n u v (i + 1) (h1 + (if l2 < l1 then 1 else 0)) (c.set i (by omega) l2)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `u x + v y` for `u, v < 2^63`. -/
@[expose] public def mulAdd2 (x y : BigNat) (u v : UInt64) : Option BigNat :=
  let m := maxUsize x y + 1
  if h : m.toNat * 8 ≤ maxBytes then
    some (mulAdd2Loop x y m u v 0 0 (zeros m h) (by simp) (by simp)).normalize
  else none

/-- `M S` for a matrix `S` of digits below `2^63`. -/
@[expose] public def BigMat.mulDigit (M : BigMat) (S : DigitMat) : Option BigMat := do
  return ⟨← mulAdd2 M.u00 M.u01 S.u00 S.u10, ← mulAdd2 M.u00 M.u01 S.u01 S.u11,
    ← mulAdd2 M.u10 M.u11 S.u00 S.u10, ← mulAdd2 M.u10 M.u11 S.u01 S.u11⟩

/-- `M N`. -/
@[expose] public def BigMat.mul (M N : BigMat) : Option BigMat := do
  return ⟨← addO (← mulO M.u00 N.u00) (← mulO M.u01 N.u10),
    ← addO (← mulO M.u00 N.u01) (← mulO M.u01 N.u11),
    ← addO (← mulO M.u10 N.u00) (← mulO M.u11 N.u10),
    ← addO (← mulO M.u10 N.u01) (← mulO M.u11 N.u11)⟩

/--
A Lehmer step of half-gcd that keeps both numbers above `2^(64 s)`: on the leading 128 bits, or, if
the larger number has `s + 1` digits, on its top two digits, so that the matrix does not reduce
the numbers past digit `s`. The results are written over `sa` and `sb`.
-/
@[expose] public def hgcdLehmer (s : USize) (a b sa sb : BigNat) :
    Option (DigitMat × BigNat × BigNat) :=
  if b.usize + 1 < a.usize || a.usize + 1 < b.usize then none else
  let n := maxUsize a b
  let t := n - 1
  let w :=
    if n == s + 1 then
      lehmerWin a b (getOr0 a t) (getOr0 a (t - 1)) (getOr0 b t) (getOr0 b (t - 1)) sa sb
    else lehmerTop a b n sa sb
  match w with
  | some (S, x, y) => if s < x.usize && s < y.usize then some (S, x, y) else none
  | none => none

/--
A step of Euclid's algorithm on `(a, b)` with the matrix `M` so far, unless the remainder would have
at most `s` digits: `(true, M', a', b')` with `M (a, b) = M' (a', b')`, or `(false, M, a, b)`.
-/
@[expose] public def euclidStep (s : USize) (a b : BigNat) (M : BigMat) :
    Option (Bool × BigMat × BigNat × BigNat) :=
  if cmp a b == .lt then do
    let (q, r) ← divModO b a
    if r.usize ≤ s then return (false, M, a, b)
    return (true, ⟨← addMulO M.u00 q M.u01, M.u01, ← addMulO M.u10 q M.u11, M.u11⟩, a, r)
  else do
    let (q, r) ← divModO a b
    if r.usize ≤ s then return (false, M, a, b)
    return (true, ⟨M.u00, ← addMulO M.u01 q M.u00, M.u10, ← addMulO M.u11 q M.u10⟩, r, b)

/--
The base case of half-gcd: Lehmer and Euclid steps while both numbers have more than `s` digits,
at most `fuel` of them. Each Lehmer step writes over `sa` and `sb`, the numbers of the previous one.
-/
@[expose] public def hgcdBase (s : USize) : Nat → BigNat → BigNat → BigMat → BigNat → BigNat →
    Option (BigMat × BigNat × BigNat)
  | 0, a, b, M, _, _ => some (M, a, b)
  | fuel + 1, a, b, M, sa, sb =>
    if a.usize ≤ s || b.usize ≤ s then some (M, a, b) else
    match hgcdLehmer s a b sa sb with
    | some (S, x, y) => do hgcdBase s fuel x y (← M.mulDigit S) a b
    | none => do
      let (ok, M', a', b') ← euclidStep s a b M
      if ok then hgcdBase s fuel a' b' M' empty empty else some (M, a, b)

/--
`M⁻¹ (a, b)` from `(α, β) = M⁻¹ (⌊a / 2^(64 p)⌋, ⌊b / 2^(64 p)⌋)`, by products with the low `p`
digits only; `none` if a result would be negative.
-/
@[expose] public def applySplit (M : BigMat) (α β a b : BigNat) (p : USize) :
    Option (BigNat × BigNat) := do
  let al := slice a 0 p
  let bl := slice b 0 p
  let X ← addO (← shiftO α p) (← mulO M.u11 al)
  let X' ← mulO M.u01 bl
  let Y ← addO (← shiftO β p) (← mulO M.u00 bl)
  let Y' ← mulO M.u10 al
  if cmp X X' == .lt || cmp Y Y' == .lt then none else some (sub X X', sub Y Y')

/--
Half-gcd: a matrix `M` of determinant `1` and `(x, y) = M⁻¹ (a, b)` with both of more than `s`
digits for `s = ⌊n / 2⌋ + 1`, where `n` is the larger digit count. Above `hgcdBaseSize` digits,
by half-gcd of the top half, extended to the full numbers by `applySplit`, a step of Euclid's
algorithm, and half-gcd of the top digits of what is left. The recursion depth is bounded by `fuel`.
-/
@[expose] public def hgcd : Nat → BigNat → BigNat → Option (BigMat × BigNat × BigNat)
  | 0, a, b => some (BigMat.one (), a, b)
  | fuel + 1, a, b =>
    let n := maxUsize a b
    let s := (n >>> 1) + 1
    if a.usize ≤ s || b.usize ≤ s then some (BigMat.one (), a, b)
    else if n ≤ hgcdBaseSize then hgcdBase s (64 * n.toNat) a b (BigMat.one ()) a b
    else do
      let (M₁, α, β) ← hgcd fuel (slice a s n) (slice b s n)
      let (a₁, b₁) ← applySplit M₁ α β a b s
      if a₁.usize ≤ s || b₁.usize ≤ s then return (M₁, a₁, b₁)
      let (ok, M₂, a₂, b₂) ← euclidStep s a₁ b₁ M₁
      if !ok then return (M₂, a₂, b₂)
      let m := maxUsize a₂ b₂
      let p := 2 * s - m
      let (M₃, γ, δ) ← hgcd fuel (slice a₂ p m) (slice b₂ p m)
      let (a₃, b₃) ← applySplit M₃ γ δ a₂ b₂ p
      return (← M₂.mul M₃, a₃, b₃)

/--
One reduction of `a` and `b` by half-gcd of their top third, as GMP's `mpn_gcd`: the matrix of the
top digits brings them down by about a sixth of their digits.
-/
@[expose] public def hgcdStep (a b : BigNat) : Option (BigNat × BigNat) := do
  let n := maxUsize a b
  let p := n - n / 3
  let (M, α, β) ← hgcd 64 (slice a p n) (slice b p n)
  let (x, y) ← applySplit M α β a b p
  if cmp x a != .gt && cmp y b != .gt && (cmp x a == .lt || cmp y b == .lt) then some (x, y)
  else none

end Lean.Runtime.Big
