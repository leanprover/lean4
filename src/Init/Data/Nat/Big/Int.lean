/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div

/-!
# Big integers

Arithmetic on integers in sign-magnitude representation, on top of `BigNat`.
-/

set_option compiler.extract_closed false

namespace Nat.Big

/-- An integer as a sign and a magnitude. Zero may have either sign. -/
public structure BigInt where
  isNeg : Bool
  mag : BigNat

namespace BigInt

@[inline, expose] public def neg : BigInt → BigInt
  | ⟨n, m⟩ => ⟨!n, m⟩

@[inline, expose] public def add : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨nb, mb⟩ =>
    if na == nb then ⟨na, Big.add ma mb⟩
    else if Big.cmp ma mb == .lt then ⟨nb, Big.sub mb ma⟩
    else ⟨na, Big.sub ma mb⟩

@[inline, expose] public def sub (a b : BigInt) : BigInt := add a (neg b)

@[inline, expose] public def mul : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨nb, mb⟩ => ⟨na != nb, Big.mul ma mb⟩

/-- Division rounding toward zero; `0` for a zero divisor. -/
@[inline, expose] public def tdiv : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨nb, mb⟩ => ⟨na != nb, (divMod ma mb).1⟩

/-- The remainder of `tdiv`, which has the sign of the dividend. -/
@[inline, expose] public def tmod : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨_, mb⟩ => ⟨na, (divMod ma mb).2⟩

/-- Euclidean division, whose remainder is non-negative; `0` for a zero divisor. -/
@[inline, expose] public def ediv : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨nb, mb⟩ =>
    if mb.usize == 0 then ⟨nb, mb⟩ else
      let p := divMod ma mb
      if na && p.2.usize != 0 then ⟨!nb, Big.add p.1 (ofUInt64 1)⟩ else ⟨na != nb, p.1⟩

/-- The remainder of `ediv`. -/
@[inline, expose] public def emod : BigInt → BigInt → BigInt
  | ⟨na, ma⟩, ⟨_, mb⟩ =>
    if mb.usize == 0 then ⟨na, ma⟩ else
      let r := (divMod ma mb).2
      if na && r.usize != 0 then ⟨false, Big.sub mb r⟩ else ⟨false, r⟩

/-- Compares integers with normalized magnitudes. -/
@[inline, expose] public def cmp : BigInt → BigInt → Ordering
  | ⟨na, ma⟩, ⟨nb, mb⟩ =>
    if na != nb then
      if ma.usize == 0 && mb.usize == 0 then .eq
      else if na then .lt else .gt
    else if na then Big.cmp mb ma
    else Big.cmp ma mb

/-- The two's complement bits modulo `2^64`. -/
@[inline, expose] public def low64 : BigInt → UInt64
  | ⟨n, m⟩ => if n then 0 - Big.low64 m else Big.low64 m

end BigInt

end Nat.Big
