/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: arithmetic modulo the transform primes

Montgomery multiplication modulo primes `p < 2^62`, and the four primes of
`Init.Data.Nat.Big.Ntt` with their Montgomery constants, roots of unity and Garner weights.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Arithmetic modulo a prime -/

/--
The Montgomery product `a b 2^-64` modulo `p`, in `(0, 2p)`, for `a b < 2^64 p`, where
`p pinv = 1` modulo `2^64`.
-/
@[inline, expose] public def mont (p pinv a b : UInt64) : UInt64 :=
  a.mulHi b - ((a * b) * pinv).mulHi p + p

/-- The Montgomery reduction `(hi 2^64 + lo) 2^-64` modulo `p`, in `(0, 2p)`, for `hi < p`. -/
@[inline, expose] public def redc (p pinv hi lo : UInt64) : UInt64 :=
  hi - (lo * pinv).mulHi p + p

/-- `x - q` if `q ≤ x`, else `x`. -/
@[inline, expose] public def red (q x : UInt64) : UInt64 := if q ≤ x then x - q else x

/-- `x ^ (2^e)` for Montgomery forms, reduced. -/
@[expose] public def sqrN (p pinv x : UInt64) : Nat → UInt64
  | 0 => x
  | e + 1 => sqrN p pinv (red p (mont p pinv x x)) e

/-! ## The primes

Prime `i < 4` is `p_i = c_i 2^32 + 1 < 2^62`, with `pinv_i = p_i⁻¹` modulo `2^64`,
`r2_i = 2^128` modulo `p_i`, and Montgomery forms `w_i`, `wi_i` of a root of unity of order
`2^32` and of its inverse.
-/

/-- The number of primes available. -/
@[inline, expose] public def nttPrimes : Nat := 4

@[inline, expose] public def nttSel (i : Nat) (a b c d : UInt64) : UInt64 :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[inline, expose] public def nttP (i : Nat) : UInt64 :=
  nttSel i 4611685941117976577 4611685692009873409 4611685606110527489 4611685318347718657

@[inline, expose] public def nttPinv (i : Nat) : UInt64 :=
  nttSel i 13835058132591575041 13835058381699678209 13835058467599024129 13835058755361832961

@[inline, expose] public def nttR2 (i : Nat) : UInt64 :=
  nttSel i 1600614052114192 120654358717815824 243181185737883664 1190404268312890832

@[inline, expose] public def nttW (i : Nat) : UInt64 :=
  nttSel i 2792303819690741421 2628389886092687593 1135714406626236147 622496634104913356

@[inline, expose] public def nttWi (i : Nat) : UInt64 :=
  nttSel i 1577290060753370366 1885212413829795336 4124570470714909244 3514557282475776642

/--
The Montgomery form, modulo `p_i`, of `p_0 ⋯ p_(j-1)`, for `j < i`: the Garner weights.
-/
@[inline, expose] public def nttGarnerM (i j : Nat) : UInt64 :=
  match i, j with
  | 1, _ => 1305670057980
  | 2, 0 => 1649267441660
  | 2, _ => 49397518382803968
  | _, 0 => 2800318676988
  | _, 1 => 264739636641413840
  | _, _ => 1302448226945898488

/-- The Montgomery form, modulo `p_i`, of `(p_0 ⋯ p_(i-1))⁻¹`, for `0 < i`. -/
@[inline, expose] public def nttGarnerQ (i : Nat) : UInt64 :=
  nttSel i 0 1908283734698826364 1155877610249497595 1367717814470554323

end Lean.Runtime.Big
