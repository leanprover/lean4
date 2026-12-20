/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.UInt.Basic
import Init.Data.UInt.Lemmas
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.ByCases

/-!
# Double-word `UInt64` arithmetic

The high word of a 128-bit product and the quotient of a 128-bit dividend, the full product as a
pair of words, and addition and subtraction with carry and borrow, as used by multi-word arithmetic
on 64-bit words.
-/

namespace UInt64

/--
The high 64 bits of the 128-bit product of `a` and `b`.

This function is overridden at runtime with an efficient implementation.
-/
@[extern "lean_uint64_mul_hi", expose]
public def mulHi (a b : UInt64) : UInt64 :=
  .ofNat (a.toNat * b.toNat / 2 ^ 64)

/--
The quotient of the 128-bit number `hi * 2 ^ 64 + lo` by `d`, wrapped to 64 bits, or `0` if `d = 0`.
It is exact if `hi < d` (`toNat_divWide`).

This function is overridden at runtime with an efficient implementation.
-/
@[extern "lean_uint64_div_wide", expose]
public def divWide (hi lo d : UInt64) : UInt64 :=
  .ofNat ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat)

@[simp] public theorem toNat_mulHi (a b : UInt64) : (mulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  rw [mulHi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr this)]

/-- The full product of `a` and `b` as its high and low words. -/
public theorem toNat_mulHi_mul_add (a b : UInt64) :
    (mulHi a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  rw [toNat_mulHi, UInt64.toNat_mul, Nat.mul_comm (_ / _), Nat.div_add_mod]

public theorem toNat_divWide {hi lo d : UInt64} (h : hi.toNat < d.toNat) :
    (divWide hi lo d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
  have hl := lo.toNat_lt
  have hq : (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : (hi.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]
    omega
  rw [divWide, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hq]

/-- The remainder of a `divWide` quotient, computed in 64 bits. -/
public theorem toNat_sub_mul_divWide {hi lo d : UInt64} (h : hi.toNat < d.toNat) :
    (lo - divWide hi lo d * d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat := by
  have hd := Nat.div_add_mod (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat
  have hr := Nat.mod_lt (hi.toNat * 2 ^ 64 + lo.toNat) (show 0 < d.toNat by omega)
  have hdl := d.toNat_lt
  have hll := lo.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_mul, toNat_divWide h]
  generalize (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat = Q at hd ⊢
  generalize (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat = R at hd hr ⊢
  have hX := Nat.div_add_mod (Q * d.toNat) (2 ^ 64)
  have hm := Nat.mod_lt (Q * d.toNat) (show 0 < 2 ^ 64 by decide)
  generalize Q * d.toNat % 2 ^ 64 = m at hX hm ⊢
  generalize Q * d.toNat / 2 ^ 64 = k at hX
  rw [Nat.mul_comm d.toNat Q] at hd
  generalize Q * d.toNat = X at hX hd
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h64] at *
  omega

/--
Returns the 128-bit product of two 64-bit unsigned integers as the pair `(low, high)` of its low and
high 64-bit words, so that `low.toNat + 2 ^ 64 * high.toNat = a.toNat * b.toNat`. The low word is
`a * b` and the high word is `a.mulHi b`.

This function is compiled using `UInt64.mulFullImpl`.
-/
@[expose]
public noncomputable def mulFull (a b : UInt64) : UInt64 × UInt64 :=
  let product := a.toNat * b.toNat
  (.ofNat product, .ofNat (product / 2 ^ 64))

/--
Adds two 64-bit unsigned integers and an incoming carry bit, returning the pair `(sum, carryOut)`
where `sum = a + b + carry.toUInt64` wraps around on overflow and `carryOut` is `true` exactly when
`2 ^ 64 ≤ a.toNat + b.toNat + carry.toNat`, so that
`sum.toNat + 2 ^ 64 * carryOut.toNat = a.toNat + b.toNat + carry.toNat`.

This function is compiled using `UInt64.addCarryImpl`.
-/
@[expose]
public noncomputable def addCarry (a b : UInt64) (carry : Bool) : UInt64 × Bool :=
  let sum := a.toNat + b.toNat + carry.toNat
  (.ofNat sum, decide (2 ^ 64 ≤ sum))

/--
Computes `a - b - borrow` for 64-bit unsigned integers and an incoming borrow bit, returning the pair
`(difference, borrowOut)` where `difference = a - b - borrow.toUInt64` wraps around on underflow and
`borrowOut` is `true` exactly when `a.toNat < b.toNat + borrow.toNat`, so that
`difference.toNat + b.toNat + borrow.toNat = a.toNat + 2 ^ 64 * borrowOut.toNat`.

This function is compiled using `UInt64.subBorrowImpl`.
-/
@[expose]
public noncomputable def subBorrow (a b : UInt64) (borrow : Bool) : UInt64 × Bool :=
  let subtrahend := b.toNat + borrow.toNat
  if subtrahend ≤ a.toNat then
    (.ofNat (a.toNat - subtrahend), false)
  else
    (.ofNat (2 ^ 64 + a.toNat - subtrahend), true)

/-- Implementation of `UInt64.mulFull` using wrapping arithmetic, see `UInt64.mulFull_eq_mulFullImpl`. -/
@[inline] public def mulFullImpl (a b : UInt64) : UInt64 × UInt64 :=
  (a * b, a.mulHi b)

/-- Implementation of `UInt64.addCarry` using wrapping arithmetic, see `UInt64.addCarry_eq_addCarryImpl`. -/
@[inline] public def addCarryImpl (a b : UInt64) (carry : Bool) : UInt64 × Bool :=
  let sum := a + b
  let result := sum + carry.toUInt64
  (result, sum < a || result < sum)

/-- Implementation of `UInt64.subBorrow` using wrapping arithmetic, see `UInt64.subBorrow_eq_subBorrowImpl`. -/
@[inline] public def subBorrowImpl (a b : UInt64) (borrow : Bool) : UInt64 × Bool :=
  let difference := a - b
  let result := difference - borrow.toUInt64
  (result, a < b || difference < borrow.toUInt64)

@[simp] public theorem mulHi_zero (a : UInt64) : a.mulHi 0 = 0 := by
  apply UInt64.toNat.inj; simp

@[simp] public theorem zero_mulHi (a : UInt64) : (0 : UInt64).mulHi a = 0 := by
  apply UInt64.toNat.inj; simp

@[simp] public theorem mulHi_one (a : UInt64) : a.mulHi 1 = 0 := by
  apply UInt64.toNat.inj
  simp [Nat.div_eq_of_lt a.toNat_lt_size]

@[simp] public theorem one_mulHi (a : UInt64) : (1 : UInt64).mulHi a = 0 := by
  apply UInt64.toNat.inj
  simp [Nat.div_eq_of_lt a.toNat_lt_size]

public theorem mulHi_comm (a b : UInt64) : a.mulHi b = b.mulHi a := by
  apply UInt64.toNat.inj; simp [Nat.mul_comm]

@[simp] public theorem mulFull_eq (a b : UInt64) : a.mulFull b = (a * b, a.mulHi b) := by
  simp only [mulFull, mulHi, Prod.mk.injEq, and_true]
  apply UInt64.toNat.inj
  simp

public theorem fst_mulFull (a b : UInt64) : (a.mulFull b).1 = a * b := by simp

public theorem snd_mulFull (a b : UInt64) : (a.mulFull b).2 = a.mulHi b := by simp

public theorem toNat_mulFull (a b : UInt64) :
    (a.mulFull b).1.toNat + 2 ^ 64 * (a.mulFull b).2.toNat = a.toNat * b.toNat := by
  simp only [mulFull_eq, UInt64.toNat_mul, toNat_mulHi]
  omega

@[simp] public theorem fst_addCarry (a b : UInt64) (c : Bool) :
    (a.addCarry b c).1 = a + b + c.toUInt64 := by
  apply UInt64.toNat.inj
  simp only [addCarry, UInt64.toNat_ofNat', UInt64.toNat_add, Bool.toNat_toUInt64]
  omega

@[simp] public theorem snd_addCarry (a b : UInt64) (c : Bool) :
    (a.addCarry b c).2 = decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat) := rfl

public theorem toNat_addCarry (a b : UInt64) (c : Bool) :
    (a.addCarry b c).1.toNat + 2 ^ 64 * (a.addCarry b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hc := c.toNat_le
  simp only [fst_addCarry, snd_addCarry, UInt64.toNat_add, Bool.toNat_toUInt64]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + c.toNat <;> simp [h] <;> omega

@[simp] public theorem fst_subBorrow (a b : UInt64) (c : Bool) :
    (a.subBorrow b c).1 = a - b - c.toUInt64 := by
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hc := c.toNat_le
  apply UInt64.toNat.inj
  simp only [subBorrow, UInt64.toNat_sub, Bool.toNat_toUInt64]
  split <;> simp only [UInt64.toNat_ofNat'] <;> omega

@[simp] public theorem snd_subBorrow (a b : UInt64) (c : Bool) :
    (a.subBorrow b c).2 = decide (a.toNat < b.toNat + c.toNat) := by
  simp only [subBorrow]
  split <;> simp <;> omega

public theorem toNat_subBorrow (a b : UInt64) (c : Bool) :
    (a.subBorrow b c).1.toNat + b.toNat + c.toNat = a.toNat + 2 ^ 64 * (a.subBorrow b c).2.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hc := c.toNat_le
  simp only [fst_subBorrow, snd_subBorrow, UInt64.toNat_sub, Bool.toNat_toUInt64]
  by_cases h : a.toNat < b.toNat + c.toNat <;> simp [h] <;> omega

@[csimp] public theorem mulFull_eq_mulFullImpl : @mulFull = @mulFullImpl := by
  funext a b
  rw [mulFull_eq]
  rfl

@[csimp] public theorem addCarry_eq_addCarryImpl : @addCarry = @addCarryImpl := by
  funext a b c
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hc := c.toNat_le
  simp only [addCarryImpl]
  ext
  · simp
  · rw [snd_addCarry, Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, Bool.or_eq_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
      Bool.toNat_toUInt64]
    omega

@[csimp] public theorem subBorrow_eq_subBorrowImpl : @subBorrow = @subBorrowImpl := by
  funext a b c
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hc := c.toNat_le
  simp only [subBorrowImpl]
  ext
  · simp
  · rw [snd_subBorrow, Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, Bool.or_eq_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
      Bool.toNat_toUInt64]
    omega

end UInt64
