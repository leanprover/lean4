/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Init.System.Platform
public import Init.Data.Int.DivMod
public import Init.Data.Int.Pow
/-! This module contains some of the constants fixed by the Lean runtime. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- `LEAN_MAX_SMALL_NAT`: the largest `Nat` that is represented by `lean_box`. -/
def maxSmallNat : Nat := 2 ^ (System.Platform.numBits - 1) - 1

/-- The payload of `lean_box` for a small `Int`, if it is one (`lean_int_to_int`). -/
def smallIntPayload? (z : Int) : Option Nat :=
  if System.Platform.numBits = 64 then
    if - 2 ^ 31 ≤ z ∧ z < 2 ^ 31 then some (z % 2 ^ 32).toNat else none
  else if - 2 ^ 30 ≤ z ∧ z < 2 ^ 30 then
    some (z % 2 ^ 31).toNat
  else
    none

/-- `LeanMaxCtorTag`. -/
def maxCtorTag : Nat := 243

/-- `LEAN_MAX_CTOR_NUM_OBJS`, the largest number of object fields of a constructor. -/
def maxCtorNumObjs : Nat := 255

/-- `LEAN_CLOSURE_MAX_ARGS`, up to which `lean_apply_n` has a specialized implementation. -/
def closureMaxArgs : Nat := 16

end Lean.Compiler.LCNF.Sem
