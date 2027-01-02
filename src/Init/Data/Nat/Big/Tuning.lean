/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Basic

/-!
# Big natural numbers: tuning constants

The size thresholds that choose between two multiplication algorithms. None of them sizes a
buffer, and none of them affects a result: each only decides which of two correct methods runs.

Each constant that the code needs a bound on comes with a theorem `…_le` stating it (on `toNat` for
the `USize` constants); all are lower bounds. The constants are irreducible
after this module, so the proofs in `tests/verif` can depend on these bounds and on nothing else.
Any value within its bounds, and below `2^32` for the `USize` constants, is correct; retuning a
constant only changes this file.

The thresholds sit near the crossovers measured on x86-64 with random operands, timing both methods
on either side.

All constants are `@[inline]`: module-level closed constants are not available while `Init` is
initialized.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

/-! ## Multiplication -/

/--
Balanced products from this many digits use Karatsuba's method instead of schoolbook
multiplication; operands of different lengths are split into balanced products from here on.
Correct for any value of at least `4`, the least size `karaInto` accepts.
-/
@[inline, expose] public def karatsubaThreshold : USize := 32

/--
Balanced products from this many digits use Toom-3 instead of Karatsuba's method. Correct for any
value of at least `16`, the least size `toom3Into` accepts.
-/
@[inline, expose] public def toom3Threshold : USize := 250

/--
Balanced products from this many digits use Toom-4 instead of Toom-3. Correct for any value of at
least `64`, the least size `toom4Into` accepts.
-/
@[inline, expose] public def toom4Threshold : USize := 600

/--
Balanced products whose shorter operand has this many digits try the number-theoretic transforms
before Toom-4. Correct for any value: the transforms check that they apply, and Toom-4 runs if they
do not.
-/
@[inline, expose] public def nttThreshold : USize := 1150

/--
Squares from this many digits use Karatsuba's method instead of schoolbook squaring. Correct for
any value of at least `4`.
-/
@[inline, expose] public def sqrKaratsubaThreshold : USize := 80

/--
Squares of fewer than `karatsubaThreshold` digits from this many digits use the schoolbook square
kernel instead of the product kernel. Correct for any value.
-/
@[inline, expose] public def sqrBasecaseThreshold : USize := 8

/-- Squares from this many digits use Toom-3. Correct for any value of at least `16`. -/
@[inline, expose] public def sqrToom3Threshold : USize := 450

/-- Squares from this many digits use Toom-4. Correct for any value of at least `64`. -/
@[inline, expose] public def sqrToom4Threshold : USize := 700

/-- Squares from this many digits try the transforms before Toom-4. Correct for any value. -/
@[inline, expose] public def sqrNttThreshold : USize := 1200

/-! ## Lower bounds -/

public theorem karatsubaThreshold_le : 4 ≤ karatsubaThreshold.toNat := by
  have h : karatsubaThreshold.toNat = 32 := usize_lit_toNat 32 (by decide)
  rw [h]; decide

public theorem toom3Threshold_le : 16 ≤ toom3Threshold.toNat := by
  have h : toom3Threshold.toNat = 250 := usize_lit_toNat 250 (by decide)
  rw [h]; decide

public theorem toom4Threshold_le : 64 ≤ toom4Threshold.toNat := by
  have h : toom4Threshold.toNat = 600 := usize_lit_toNat 600 (by decide)
  rw [h]; decide

public theorem sqrKaratsubaThreshold_le : 4 ≤ sqrKaratsubaThreshold.toNat := by
  have h : sqrKaratsubaThreshold.toNat = 80 := usize_lit_toNat 80 (by decide)
  rw [h]; decide

public theorem sqrToom3Threshold_le : 16 ≤ sqrToom3Threshold.toNat := by
  have h : sqrToom3Threshold.toNat = 450 := usize_lit_toNat 450 (by decide)
  rw [h]; decide

public theorem sqrToom4Threshold_le : 64 ≤ sqrToom4Threshold.toNat := by
  have h : sqrToom4Threshold.toNat = 700 := usize_lit_toNat 700 (by decide)
  rw [h]; decide

attribute [irreducible] karatsubaThreshold toom3Threshold toom4Threshold nttThreshold
  sqrBasecaseThreshold sqrKaratsubaThreshold sqrToom3Threshold sqrToom4Threshold sqrNttThreshold

end Lean.Runtime.Big
