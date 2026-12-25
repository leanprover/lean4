/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div.Basecase
public import Init.Data.Nat.Big.Mul
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: divide-and-conquer division

Division in the style of Burnikel and Ziegler: the top half of each block of quotient digits is
estimated by a recursive division of the top digits and corrected with one product by the low
digits of the divisor, falling back to long division if the correction does not finish; and the
quotient alone, which saves the last correction.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Divide-and-conquer division -/

/--
Adds `v` to `t` and decrements `q` while `t < p`, at most `fuel` times; `none` if `t < p` still
holds then.
-/
@[expose] public def dcFix (v p q t : BigNat) : Nat → Res (Option (BigNat × BigNat))
  | 0 => pure (if cmp t p == .lt then none else some (q, t))
  | fuel + 1 =>
    if cmp t p == .lt then do dcFix v p (sub q (ofUInt64 1)) (← add t v) fuel
    else pure (some (q, t))

/-- `2^(64 s) - 1`. -/
@[expose] public def dcOnes (s : Nat) : Res BigNat := do
  return sub (← shiftLeft (ofUInt64 1) (64 * s).toUSize) (ofUInt64 1)

/--
The estimate `(2^(64 s) - 1, wh - (2^(64 s) - 1) * vh)`, for when the top `s` digits of `wh` are at
least `vh`.
-/
@[expose] public def dcEstTop (wh vh : BigNat) (s : Nat) : Res (BigNat × BigNat) := do
  pure (← dcOnes s, ← add (sub wh (← shiftDigits vh s.toUSize)) vh)

/--
Given an estimate `e` of the quotient of `w = ⌊u / 2^(64 j)⌋` by `v` and the remainder `e.2` of the
top digits of `w` by those of `v`, the quotient and remainder of `w` by `v`.
-/
@[expose] public def dcCorrect (u v : BigNat) (n s j : Nat) (e : BigNat × BigNat) :
    Res (BigNat × BigNat) := do
  -- `w - e.1 * v = t - p`
  let p ← mul e.1 (digitsBetween v 0 (n - s))
  let t ← concatDigits (digitsBetween u j (j + n - s)) (n - s) e.2
  match ← dcFix v p e.1 t dcFixFuel with
  | some (q, t) => pure (q, sub t p)
  | none => divModBasecase (digitsBetween u j (u.n)) v

/--
Quotient and remainder of `u` by `v`, for `2^(64 (n - 1)) ≤ v < 2^(64 n)` and `u < v * 2^(64 k)`,
by divide and conquer (Burnikel and Ziegler's method, as GMP's `mpn_dcpi1_div_qr`): the top
`s ≤ n / 2` quotient digits are those of `w = ⌊u / 2^(64 (k - s))⌋` by `v`, which the quotient of
the top `2 s` digits of `w` by the top `s` digits of `v` overestimates; a product with the low
digits of `v` and at most four additions of `v` (two if `v` is normalized) correct the estimate,
and the rest is divided recursively. Long division takes over below `dcBaseDigits` divisor or
`dcQuotDigits` quotient digits, and if the estimate needs more corrections.
-/
@[expose] public def divDC (u v : BigNat) (n k : Nat) : Res (BigNat × BigNat) :=
  if _h : n < dcBaseDigits ∨ k < dcQuotDigits then divModBasecase u v
  else
    let s := if k % (n / 2) = 0 then n / 2 else k % (n / 2)
    let j := k - s
    let wh := digitsBetween u (j + n - s) (u.n)
    let vh := digitsBetween v (n - s) n
    do
    -- `(q, r)` with `q * vh + r = wh` and `w / v ≤ q`
    let e ← (if cmp (digitsBetween wh s (2 * s)) vh != .lt then dcEstTop wh vh s
      else divDC wh vh s s)
    let d ← dcCorrect u v n s j e
    let r ← divDC (← concatDigits u j d.2) v n j
    return (← concatDigits r.1 j d.1, r.2)
termination_by (n, k)
decreasing_by
  all_goals
    have h2 : 2 ≤ dcBaseDigits := dcBaseDigits_le
    have h1 : 1 ≤ dcQuotDigits := dcQuotDigits_le
    have hm : 0 < n / 2 := by omega
    have := Nat.mod_lt k hm
    have := Nat.mod_le k (n / 2)
  · apply Prod.Lex.left
    split <;> omega
  · apply Prod.Lex.right
    split
    · omega
    · rename_i hk
      have : 0 < k % (n / 2) := Nat.pos_of_ne_zero hk
      omega

/-- Quotient and remainder by divide and conquer, for `b ≠ 0`, of the operands shifted to set the top
bit of `b`. -/
@[expose] public def divModDC (a b : BigNat) (hb : 0 < b.n) : Res (BigNat × BigNat) :=
  have : (b.usize - 1).toNat < b.n := by
    rw [toNat_pred (by rw [b.usize_toNat]; omega), b.usize_toNat]; omega
  let sh := (63 - (b.get (b.usize - 1) this).log2).toUSize
  do
  let v ← shiftLeft b sh
  let u ← shiftLeft a sh
  let k := if cmp (digitsBetween u (u.n - v.n) (u.n)) v == .lt then u.n - v.n else u.n - v.n + 1
  let r ← divDC u v v.n k
  return (r.1.normalize, shiftRight r.2 sh)

/-! ## Quotients -/

/--
`dcFix` for when only bounds `L ≤ p ≤ H` of `p` are known: `some q` once `H ≤ t`, after adding `v` to
`t` and decrementing `q` while `t < L`, at most `fuel` times; `none` if the bounds cannot decide.
-/
@[expose] public def dcFixQ (v L H q t : BigNat) : Nat → Res (Option BigNat)
  | 0 => pure (if cmp t H != .lt then some q else none)
  | fuel + 1 =>
    if cmp t H != .lt then pure (some q)
    else if cmp t L == .lt then do dcFixQ v L H (sub q (ofUInt64 1)) (← add t v) fuel
    else pure none

/--
The quotient of `u` by `v` from an estimate `e` as in `dcCorrect` with `j = 0`, without the
remainder: the product of `e.1` with the low digits of `v` is bounded by the product with the top two
of them, which decides the corrections unless the remainder is within `e.1 * 2^(64 m)` of a multiple
of `v`, where `dcCorrect` decides them.
-/
@[expose] public def dcCorrectQ (u v : BigNat) (n s : Nat) (e : BigNat × BigNat) : Res BigNat :=
  if n - s ≤ 2 then (·.1) <$> dcCorrect u v n s 0 e
  else do
    let m := n - s - 2
    let L ← shiftLeft (← mul e.1 (digitsBetween v m (n - s))) (64 * m).toUSize
    let H ← add L (← shiftLeft e.1 (64 * m).toUSize)
    let t ← concatDigits (digitsBetween u 0 (n - s)) (n - s) e.2
    match ← dcFixQ v L H e.1 t dcFixQFuel with
    | some q => pure q
    | none => (·.1) <$> dcCorrect u v n s 0 e

/--
The quotient of `u` by `v` as `(divDC u v n k).1`, with the corrections of the last block of
quotient digits decided by `dcCorrectQ`.
-/
@[expose] public def divQDC (u v : BigNat) (n k : Nat) : Res BigNat :=
  if _h : n < dcBaseDigits ∨ k < dcQuotDigits then (·.1) <$> divModBasecase u v
  else
    let s := if k % (n / 2) = 0 then n / 2 else k % (n / 2)
    let j := k - s
    let wh := digitsBetween u (j + n - s) (u.n)
    let vh := digitsBetween v (n - s) n
    do
    let e ← (if cmp (digitsBetween wh s (2 * s)) vh != .lt then dcEstTop wh vh s
      else divDC wh vh s s)
    if j = 0 then dcCorrectQ u v n s e
    else
      let d ← dcCorrect u v n s j e
      let r ← divQDC (← concatDigits u j d.2) v n j
      concatDigits r j d.1
termination_by k
decreasing_by
  have h2 : 2 ≤ dcBaseDigits := dcBaseDigits_le
  have h1 : 1 ≤ dcQuotDigits := dcQuotDigits_le
  have hm : 0 < n / 2 := by omega
  have := Nat.mod_lt k hm
  have := Nat.mod_le k (n / 2)
  split <;> omega

/-- `divModDC`'s quotient, by `divQDC`. -/
@[expose] public def divQ (a b : BigNat) (hb : 0 < b.n) : Res BigNat :=
  have : (b.usize - 1).toNat < b.n := by
    rw [toNat_pred (by rw [b.usize_toNat]; omega), b.usize_toNat]; omega
  let sh := (63 - (b.get (b.usize - 1) this).log2).toUSize
  do
  let v ← shiftLeft b sh
  let u ← shiftLeft a sh
  let k := if cmp (digitsBetween u (u.n - v.n) (u.n)) v == .lt then u.n - v.n else u.n - v.n + 1
  let r ← divQDC u v v.n k
  return r.normalize

end Lean.Runtime.Big
