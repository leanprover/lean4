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
carry, subtraction with borrow, multiply-add and division of two digits by one. None of them
allocates.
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

end Lean.Runtime.Big
