/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module

prelude
public import Init.Prelude
public import Init.Data.Nat.Log2
public import Init.Data.Nat.Bitwise.Basic
public import Init.WFTactics

public section

namespace Nat

/--
Integer square root function.

This definition, by Newton's method, is the logical model. Compiled code calls the runtime's
`lean_nat_sqrt` on every input, small or big, which uses Zimmermann's Karatsuba square root on big
numbers.
-/
@[expose, extern "lean_nat_sqrt"]
def sqrt (n : @& Nat) : Nat :=
  if n ≤ 1 then n else
  iter n (1 <<< ((n.log2 / 2) + 1))
where
  /-- Auxiliary for `sqrt`. If `guess` is greater than the integer square root of `n`,
  returns the integer square root of `n`. -/
  iter (n guess : Nat) : Nat :=
    let next := (guess + n / guess) / 2
    if _h : next < guess then
      iter n next
    else
      guess
  termination_by guess

end Nat
