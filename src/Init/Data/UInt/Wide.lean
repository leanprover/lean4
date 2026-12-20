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

/-!
# Double-word `UInt64` arithmetic

The high word of a 128-bit product and the quotient of a 128-bit dividend, as used by multi-word
arithmetic on 64-bit words.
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

end UInt64
