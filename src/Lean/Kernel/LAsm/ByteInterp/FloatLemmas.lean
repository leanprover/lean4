module

public import LAsm.ByteInterp.Float
import LAsm.ByteInterp.BvBitTactics

public section

namespace LAsm.ByteInterp

private theorem u64OfF32_lt (x : Float32) : (u64OfF32 x).toNat < 2 ^ 32 := by
  dsimp only [u64OfF32]
  rw [UInt32.toNat_toUInt64]
  exact UInt32.toNat_lt _

private theorem floatNeg_lt (a : UInt64) : (floatNeg .Fp32 a).toNat < 2 ^ 32 := by
  dsimp only [floatNeg]
  rw [UInt64.toNat_xor, UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)

private theorem floatAbs_lt (a : UInt64) : (floatAbs .Fp32 a).toNat < 2 ^ 32 := by
  dsimp only [floatAbs]
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem floatFma_lt (a b c : UInt64) : (floatFma .Fp32 a b c).toNat < 2 ^ 32 := u64OfF32_lt _

private theorem floatSqrt_lt (a : UInt64) : (floatSqrt .Fp32 a).toNat < 2 ^ 32 := u64OfF32_lt _

theorem floatCvt_lt (src : FloatFmt) (a : UInt64) : (floatCvt src .Fp32 a).toNat < 2 ^ 32 := by
  cases src <;> exact u64OfF32_lt _

theorem fpToSi_lt (f : FloatFmt) (a : UInt64) : (fpToSi f .W32 a).toNat < 2 ^ 32 := by
  cases f <;> dsimp only [fpToSi, clampFp] <;>
    repeat first | decide | split | (rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _)

theorem fpToUi_lt (f : FloatFmt) (a : UInt64) : (fpToUi f .W32 a).toNat < 2 ^ 32 := by
  cases f <;> dsimp only [fpToUi, clampFp] <;>
    repeat first | decide | split | (rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _)

theorem uiToFp_lt (w : AluWidth) (a : UInt64) : (uiToFp w .Fp32 a).toNat < 2 ^ 32 := by
  cases w <;> exact u64OfF32_lt _

theorem siToFp_lt (w : AluWidth) (a : UInt64) : (siToFp w .Fp32 a).toNat < 2 ^ 32 := by
  cases w <;> exact u64OfF32_lt _

theorem interpFpBin_lt (tag : UInt8) (a b : UInt64) :
    (interpFpBin tag .Fp32 a b).toNat < 2 ^ 32 := by
  unfold interpFpBin
  split <;> first | exact u64OfF32_lt _ | decide

theorem interpFpUn_lt (tag : UInt8) (a : UInt64) : (interpFpUn tag .Fp32 a).toNat < 2 ^ 32 := by
  unfold interpFpUn
  split
  · exact floatSqrt_lt _
  · exact floatNeg_lt _
  · exact floatAbs_lt _
  · decide

theorem floatNeg_fp32_eq (v : BitVec 32) :
    floatNeg .Fp32 ⟨v.zeroExtend 64⟩ = ⟨(v ^^^ BitVec.intMin 32).zeroExtend 64⟩ := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [floatNeg, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    show (0xffffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) by decide,
    show (0x80000000 : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 31) by decide,
    show BitVec.intMin 32 = BitVec.ofNat 32 (2 ^ 31) by decide]
  bv_bit_grind

theorem floatNeg_fp64_eq (v : BitVec 64) :
    floatNeg .Fp64 ⟨v⟩ = ⟨v ^^^ BitVec.intMin 64⟩ := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [floatNeg, UInt64.toBitVec_xor,
    show (0x8000000000000000 : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 63) by decide,
    show BitVec.intMin 64 = BitVec.ofNat 64 (2 ^ 63) by decide]

theorem floatAbs_fp32_eq (v : BitVec 32) :
    floatAbs .Fp32 ⟨v.zeroExtend 64⟩ = ⟨(v &&& ~~~BitVec.intMin 32).zeroExtend 64⟩ := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [floatAbs, UInt64.toBitVec_and,
    show (0x7fffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 31 - 1) by decide,
    show BitVec.intMin 32 = BitVec.ofNat 32 (2 ^ 31) by decide]
  bv_bit_grind

theorem floatAbs_fp64_eq (v : BitVec 64) :
    floatAbs .Fp64 ⟨v⟩ = ⟨v &&& ~~~BitVec.intMin 64⟩ := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [floatAbs, UInt64.toBitVec_and,
    show (0x7fffffffffffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 63 - 1) by decide,
    show BitVec.intMin 64 = BitVec.ofNat 64 (2 ^ 63) by decide]
  bv_bit_grind

end LAsm.ByteInterp
