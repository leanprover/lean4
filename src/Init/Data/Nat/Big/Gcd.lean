/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div

/-!
# Big natural numbers: greatest common divisor

Euclid's algorithm.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Greatest common divisor -/

/-- Euclid's algorithm. -/
@[expose] public def gcd (a b : BigNat) : Res BigNat := do
  let mut a := a
  let mut b := b
  while b.usize != 0 do
    (a, b) := (b, (← divMod a b).2)
  return a

end Lean.Runtime.Big
