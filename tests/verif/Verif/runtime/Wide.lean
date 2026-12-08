/-!
# Portable `UInt64.mulHi`

A model of the portable fallback of `lean_uint64_mul_hi` in `lean.h`, which C compilers without
`__uint128_t` use, following the C code statement by statement, and a proof that it computes
`UInt64.mulHi`.
-/

namespace UInt64.Portable

/-- `lean_uint64_mul_hi` without `__uint128_t`: the high word from four 32-bit partial products. -/
def mulHi (a b : UInt64) : UInt64 :=
  let a0 := a.toUInt32.toUInt64
  let a1 := a >>> 32
  let b0 := b.toUInt32.toUInt64
  let b1 := b >>> 32
  let p01 := a0 * b1
  let p10 := a1 * b0
  let mid := ((a0 * b0) >>> 32) + p01.toUInt32.toUInt64 + p10.toUInt32.toUInt64
  a1 * b1 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

theorem toNat_split (a : UInt64) :
    a.toNat = (a >>> 32).toNat * 2 ^ 32 + a.toUInt32.toUInt64.toNat ∧
      (a >>> 32).toNat < 2 ^ 32 ∧ a.toUInt32.toUInt64.toNat < 2 ^ 32 := by
  have := a.toNat_lt
  simp only [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_mul_of_lt {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by omega))
    (by decide))

theorem mulHi_eq (a b : UInt64) : mulHi a b = a.mulHi b := by
  apply UInt64.toNat_inj.mp
  obtain ⟨ha, ha1, ha0⟩ := toNat_split a
  obtain ⟨hb, hb1, hb0⟩ := toNat_split b
  simp only [mulHi, UInt64.toNat_mulHi]
  generalize a >>> 32 = a1 at *
  generalize a.toUInt32.toUInt64 = a0 at *
  generalize b >>> 32 = b1 at *
  generalize b.toUInt32.toUInt64 = b0 at *
  rw [ha, hb]
  have h00 := toNat_mul_of_lt ha0 hb0
  have h01 := toNat_mul_of_lt ha0 hb1
  have h10 := toNat_mul_of_lt ha1 hb0
  have h11 := toNat_mul_of_lt ha1 hb1
  have l00 : a0.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l01 : a0.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l10 : a1.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l11 : a1.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : (a1.toNat * 2 ^ 32 + a0.toNat) * (b1.toNat * 2 ^ 32 + b0.toNat) =
      a1.toNat * b1.toNat * 2 ^ 64 + (a0.toNat * b1.toNat + a1.toNat * b0.toNat) * 2 ^ 32 +
        a0.toNat * b0.toNat := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rfl]
    simp only [Nat.add_mul, Nat.mul_add]
    grind
  rw [hprod]
  simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, h00, h01, h10, h11]
  generalize a0.toNat * b0.toNat = P00 at *
  generalize a0.toNat * b1.toNat = P01 at *
  generalize a1.toNat * b0.toNat = P10 at *
  generalize a1.toNat * b1.toNat = P11 at *
  simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
    show (2 : Nat) ^ 32 = 4294967296 from rfl] at *
  omega

end UInt64.Portable
