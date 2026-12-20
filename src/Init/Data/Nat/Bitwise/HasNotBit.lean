/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Init.Data.Nat.Bitwise.Basic

public section

namespace Lean

/--
Asserts that the `(n+1)`th least significant bit of `m` is not set.

(This definition is used by Lean internally for compact bitmaps.)
-/
@[expose] def HasNotBit (m n : Nat) : Prop :=
  Nat.land 1 (Nat.shiftRight m n) ≠ 1

@[grind =]
theorem hasNotBit_eq (m n : Nat) : HasNotBit m n = (1 &&& (m >>> n) ≠ 1) := rfl

end Lean
