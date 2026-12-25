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

Every size threshold that chooses between two algorithms, and every bound on a correction loop, in
one place. None of them sizes a buffer, and none of them affects a result: each only decides which
of two correct methods runs, or how long a loop tries before it falls back to a slower method.

Each constant that the code needs a bound on comes with a theorem `…_le` stating it (on `toNat` for
the `USize` constants); all are lower bounds except for `muFixFuel`. The constants are irreducible
after this module, so the proofs in `tests/verif` can depend on these bounds and on nothing else.
Any value within its bounds, and below `2^32` for the `USize` constants, is correct; retuning a
constant only changes this file.

The thresholds sit near the crossovers measured on x86-64 with random operands, timing both methods
on either side. The fuels bound loops that are expected to stop after a few iterations; one that
runs out falls back to a slower method.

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

/-! ## Division -/

/--
Long division takes two quotient digits per pass from this many divisor digits on (and at least
`3`). Correct for any value.
-/
@[inline, expose] public def div2Digits : Nat := 16

/--
`divMod` divides by divide and conquer from this many divisor digits on, if the quotient has at
least `dcQuotDigits` digits. Correct for any value of at least `1`.
-/
@[inline, expose] public def dcDigits : Nat := 400

/--
Divide and conquer hands divisors of fewer digits than this to long division. Correct for any value
of at least `2`, which the recursion needs to terminate.
-/
@[inline, expose] public def dcBaseDigits : Nat := 128

/--
Divide and conquer hands quotients of fewer digits than this to long division. Correct for any
value of at least `1`.
-/
@[inline, expose] public def dcQuotDigits : Nat := 64

/--
`div` computes the quotient alone by divide and conquer, which saves the last correction, from this
many divisor digits on. Correct for any value of at least `1`.
-/
@[inline, expose] public def divQDigits : Nat := 160

/--
`muRecip` computes the reciprocal of divisors of at most this many digits by one division instead
of Newton's iteration. Correct for any value of at least `14`: the iteration needs at least `2` to
terminate, and its memory bounds need `14`.
-/
@[inline, expose] public def muRecipDigits : Nat := 300

/--
`divMod` uses Barrett's division from this many divisor digits on, if the dividend has at least
`8 / 5` times as many digits; `div` does if it has at least three times as many. Correct for any
value of at least `22`, from which a dividend of `8 / 5` times as many digits is long enough for
Barrett's division.
-/
@[inline, expose] public def muDigits : Nat := 2500

/--
`div` also uses Barrett's division from this many divisor digits on if the dividend has at least
twice as many digits. Correct for any value.
-/
@[inline, expose] public def muQDigits : Nat := 4000

/-! ## Greatest common divisor -/

/--
`gcd` takes steps of half-gcd while the larger operand has at least this many digits, and Lehmer
steps below. Correct for any value.
-/
@[inline, expose] public def hgcdThreshold : USize := 600

/-- Half-gcd takes Lehmer steps on operands of at most this many digits. Correct for any value. -/
@[inline, expose] public def hgcdBaseSize : USize := 128

/-! ## Fuels of correction loops -/

/--
The number of corrections that `divDC` tries on a quotient estimate before it falls back to long
division. Correct for any value.
-/
@[inline, expose] public def dcFixFuel : Nat := 4

/--
The number of corrections that `divQDC` tries on a quotient estimate before it falls back to the
quotient and remainder. Correct for any value.
-/
@[inline, expose] public def dcFixQFuel : Nat := 4

/--
The number of corrections that a block of Barrett's division tries, in either direction, before the
division falls back to divide and conquer. Correct for any value up to `64`: each correction may
add a digit to the quotient, which the scratch space of a block allows for.
-/
@[inline, expose] public def muFixFuel : Nat := 6

/--
The number of folds of the digits above `N` onto the low ones in a reduction modulo `2^(64 N) - 1`
in Barrett's division. Correct for any value.
-/
@[inline, expose] public def foldWFuel : Nat := 3

/--
The number of steps of Euclid's algorithm on two-digit numbers in `gcd`. Correct for any value.
-/
@[inline, expose] public def gcd21Fuel : Nat := 400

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

public theorem dcDigits_le : 1 ≤ dcDigits := by decide

public theorem dcBaseDigits_le : 2 ≤ dcBaseDigits := by decide

public theorem dcQuotDigits_le : 1 ≤ dcQuotDigits := by decide

public theorem divQDigits_le : 1 ≤ divQDigits := by decide

public theorem muRecipDigits_le : 14 ≤ muRecipDigits := by decide

public theorem muDigits_le : 22 ≤ muDigits := by decide

/-- The one upper bound: the corrections of a Barrett block must fit into its scratch space. -/
public theorem muFixFuel_le : muFixFuel ≤ 64 := by decide

attribute [irreducible] karatsubaThreshold toom3Threshold toom4Threshold nttThreshold
  sqrBasecaseThreshold sqrKaratsubaThreshold sqrToom3Threshold sqrToom4Threshold sqrNttThreshold
  div2Digits dcDigits dcBaseDigits dcQuotDigits divQDigits muRecipDigits muDigits muQDigits
  hgcdThreshold hgcdBaseSize dcFixFuel dcFixQFuel muFixFuel foldWFuel gcd21Fuel

end Lean.Runtime.Big
