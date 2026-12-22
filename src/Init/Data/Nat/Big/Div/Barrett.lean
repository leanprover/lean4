/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div.DC
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: Barrett's division

Barrett's division by the reciprocal of the top `h` digits of the divisor, `h` quotient digits at a
time, for large divisors and quotients.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Barrett division

Barrett's division by the reciprocal of the top `h` digits of the divisor, `h` quotient digits at a
time, for large divisors and quotients. The reciprocal comes from Newton's iteration, with products
modulo `2^(64 N) - 1` by the cyclic transforms (`nttMulCyc`), and is within `2` of `2^(128 h) / vh`
by the error bound of the iteration, without a check. From it, the estimate of each block of
quotient digits is within a few units, so that the remainder is small and follows from its residue
modulo `2^(64 N) - 1`, again by the cyclic transforms, at about half the cost of the full product.
-/

/-- `x` modulo `2^(64 N) - 1` by at most `fuel` folds of the digits from `N` onto the low ones. -/
@[expose] public def foldW (x : BigNat) (N : Nat) : Nat → Res BigNat
  | 0 => pure x
  | fuel + 1 =>
    if x.n ≤ N then pure x
    else do foldW (← add (digitsBetween x 0 N) (digitsBetween x N x.n)) N fuel

/--
`bits 2^k / 64`, the number of words of a cyclic product, for `bits < 2^7` and `k ≤ 32`: by a shift
of a `UInt64`, so that no big `Nat` arises on 32-bit platforms.
-/
@[inline, expose] public def nttCycWords (bits k : Nat) : Nat :=
  ((bits.toUInt64 <<< k.toUInt64) >>> 6).toNat

/-- `(max N0 (a.n + b.n), a * b)`. -/
@[inline, expose] public def mulWExact (a b : BigNat) (N0 : Nat) : Res (Nat × BigNat) := do
  return (max N0 (a.n + b.n), ← mul a b)

/--
`(N, c)` with `N0 ≤ N`, `c < 2^(64 N)` and `c` congruent to `a * b` modulo `2^(64 N) - 1`: by the
cyclic transforms if they are shorter than the product, else the product itself.
-/
@[expose] public def mulW (a b : BigNat) (N0 : Nat) : Res (Nat × BigNat) :=
  let p := nttCycParams N0
  let N := nttCycWords p.2.2 p.2.1
  if N0 ≤ N ∧ N ≤ 2 * N0 + 64 ∧ N < a.n + b.n then do
    let a' ← foldW a N foldWFuel
    let b' ← foldW b N foldWFuel
    match nttMulCyc a' b' p.1 p.2.1 p.2.2 with
    | some c =>
      let c ← foldW c N foldWFuel
      if c.n ≤ N then pure (N, c) else mulWExact a b N0
    | none => mulWExact a b N0
  else mulWExact a b N0

/--
`(s, d)` with `X - Y = ±d` (`-` if `s`) from `A` and `P` congruent to `X` and `Y` modulo
`2^(64 N) - 1`, for `A, P < 2^(64 N)` and `|X - Y| < 2^(64 (N - 1))`.
-/
@[expose] public def signedDiff (A P : BigNat) (N : Nat) : Res (Bool × BigNat) := do
  let W ← dcOnes N
  let d ← (if cmp A P == .lt then do return sub (← add A W) P else pure (sub A P))
  let T ← shiftLeft (ofUInt64 1) (64 * (N - 1)).toUSize
  return (if cmp d T == .lt then (false, d) else (true, sub W d))

/--
Adds `1` to `q` and subtracts `v` from `r` while `v ≤ r`, at most `fuel` times; `none` if `v ≤ r`
still holds then.
-/
@[expose] public def muFix (v q r : BigNat) : Nat → Res (Option (BigNat × BigNat))
  | 0 => pure (if cmp r v == .lt then some (q, r) else none)
  | fuel + 1 =>
    if cmp r v == .lt then pure (some (q, r))
    else do muFix v (← add q (ofUInt64 1)) (sub r v) fuel

/--
The quotient and remainder of `blk < v 2^(64 h)` by `v` of `n` digits with its top bit set, from
`x = ⌊2^(128 h) / vh⌋` for the top `h` digits `vh` of `v`; `none` if the corrections do not decide.
-/
@[expose] public def muBlock (v x blk : BigNat) (n h : Nat) : Res (Option (BigNat × BigNat)) := do
  let rt := digitsBetween blk (n - 1) blk.n
  let qq := digitsBetween (← mul rt x) (h + 1) (rt.n + x.n)
  let w ← mulW qq v (n + 2)
  let A ← foldW blk w.1 foldWFuel
  if A.n ≤ w.1 then
    let s ← signedDiff A w.2 w.1
    if s.1 then
      -- `blk = qq v - s.2`
      match ← dcFix v s.2 qq empty muFixFuel with
      | some (q, t) => pure (some (q, sub t s.2))
      | none => pure none
    else muFix v qq s.2 muFixFuel
  else pure none

/--
An approximation of `⌊2^(128 n) / v⌋` for `v` of `n` digits with its top bit set, of at most `n + 2`
digits: by Newton's iteration from the reciprocal of the top `n / 2 + 1` digits, with the product
by `v` modulo `2^(64 N) - 1`. It is within `2` of `2^(128 n) / v` (`muRecip_approx` in
`tests/verif`), which is all that `muDivMod` needs.
-/
@[expose] public def muRecip (v : BigNat) (n : Nat) : Res BigNat :=
  if _h : n ≤ muRecipDigits then
    if hv : 0 < v.n then do
      return (← divModDC (← shiftLeft (ofUInt64 1) (128 * n).toUSize) v hv).1
    else pure empty
  else
    let h := n / 2 + 1
    do
    let xh ← muRecip (digitsBetween v (n - h) n) h
    let w ← mulW v xh (n + 2)
    let one ← shiftLeft (ofUInt64 1) (64 * (if w.1 ≤ n + h then n + h - w.1 else n + h)).toUSize
    let s ← signedDiff one w.2 w.1
    let x0 ← shiftDigits xh (n - h).toUSize
    let e := digitsBetween s.2 (h - 2) s.2.n
    let c := digitsBetween (← mul xh e) (h + 2) (xh.n + e.n)
    let x ← (if s.1 then do return sub x0 (← add c (ofUInt64 1)) else add x0 c)
    return (if x.n ≤ n + 2 then x else empty)
termination_by n
decreasing_by
  have := muRecipDigits_le
  omega

/--
Blocks `j - 1, …, 0` of `h` digits of `u` after the quotient `q` and remainder `r` of the digits
above them, by `muBlock`; `none` if a block is not decided.
-/
@[expose] public def muLoop (u v x : BigNat) (n h : Nat) : Nat → BigNat → BigNat →
    Res (Option (BigNat × BigNat))
  | 0, q, r => pure (some (q, r))
  | j + 1, q, r => do
    match ← muBlock v x (← concatDigits (digitsBetween u (j * h) (j * h + h)) h r) n h with
    | some (qq, rr) => muLoop u v x n h j (← concatDigits qq h q) rr
    | none => pure none

/-- The work of a product of `m` by `m` digits by the transforms, as `nttSearch` counts it. -/
@[inline, expose] public def mulWork (m : Nat) : UInt64 :=
  let p := nttParams m m
  nttWork p.1 p.2.1 p.2.2.2

/-- The work of a product modulo `2^(64 N) - 1` by the cyclic transforms. -/
@[inline, expose] public def mulWWork (N : Nat) : UInt64 :=
  let p := nttCycParams N
  nttWork p.1 p.2.1 false

/--
The estimated work of `muDivMod` for `k` quotient digits by `n` divisor digits in `b` blocks of
`⌈k / b⌉` digits, in half products: about three for the reciprocal, and for each block two for the
estimate and two for the wrapped product with the divisor. Each product is below `2^40`, so this
wraps only for more than `2^20` blocks, where it only affects the choice of `muBlockDigits`.
-/
@[inline, expose] public def muWork (n k b : Nat) : UInt64 :=
  (3 + 2 * b).toUInt64 * mulWork ((k + b - 1) / b) + (2 * b).toUInt64 * mulWWork (n + 2)

/--
The number of quotient digits per block of `muDivMod` for `k` quotient digits by `n` divisor
digits: `⌈k / b⌉` for the least number `b ≥ 2` of blocks of at most `n` digits, or for one block
more if `muWork` estimates that as at least 5% less work (when the transform lengths are kinder to
the shorter blocks); at least `1` and at most `n`.
-/
@[inline, expose] public def muBlockDigits (n k : Nat) : Nat :=
  let b := max 2 ((k + n - 1) / n)
  let b := if 20 * muWork n k (b + 1) < 19 * muWork n k b then b + 1 else b
  max 1 (min n ((k + b - 1) / b))

/--
Quotient and remainder of `u` by `v`, for `2^(64 n - 1) ≤ v < 2^(64 n)` and `u < v * 2^(64 k)`,
by Barrett's division; by divide and conquer if the reciprocal or a block is not decided.
-/
@[expose] public def muDivMod (u v : BigNat) (n k : Nat) : Res (BigNat × BigNat) :=
  let h := muBlockDigits n k
  let nb := (k + h - 1) / h
  let vh := digitsBetween v (n - h) n
  do
  let x ← muRecip vh h
  match ← muLoop u v x n h nb empty (digitsBetween u (nb * h) u.n) with
  | some r => pure r
  | none => divDC u v n k

/-- Quotient and remainder by Barrett's division, for `b ≠ 0`, as `divModDC`. -/
@[expose] public def divModMu (a b : BigNat) (hb : 0 < b.n) : Res (BigNat × BigNat) :=
  have : (b.usize - 1).toNat < b.n := by
    rw [toNat_pred (by rw [b.usize_toNat]; omega), b.usize_toNat]; omega
  let sh := (63 - (b.get (b.usize - 1) this).log2).toUSize
  do
  let v ← shiftLeft b sh
  let u ← shiftLeft a sh
  let k := if cmp (digitsBetween u (u.n - v.n) (u.n)) v == .lt then u.n - v.n else u.n - v.n + 1
  let r ← muDivMod u v v.n k
  return (r.1.normalize, shiftRight r.2 sh)

end Lean.Runtime.Big
