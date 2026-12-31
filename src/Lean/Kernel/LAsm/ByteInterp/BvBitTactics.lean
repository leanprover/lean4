/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
namespace Lean.Kernel.LAsm.ByteInterp

public section

theorem extractLsb'_zero_eq_setWidth {w : Nat} (n : Nat) (x : BitVec w) :
    x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem bv_getLsbD_ofNat_two_pow {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k)).getLsbD i = (decide (i < w) && decide (i = k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h; simp
  · simp [h, show i ≠ k from fun e => h e.symm]

theorem bv_getLsbD_ofNat_two_pow_sub_one {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k - 1)).getLsbD i = (decide (i < w) && decide (i < k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

scoped macro "bv_bit_norm" : tactic =>
  `(tactic| simp only [
    BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
    Lean.Kernel.LAsm.ByteInterp.extractLsb'_zero_eq_setWidth,
    BitVec.getLsbD_zero, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_cast,
    BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq',
    Lean.Kernel.LAsm.ByteInterp.bv_getLsbD_ofNat_two_pow, Lean.Kernel.LAsm.ByteInterp.bv_getLsbD_ofNat_two_pow_sub_one,
    UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt64, UInt16.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_ofNat, UInt32.toBitVec_toUInt8, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_toUInt16, UInt64.toBitVec_toUInt32])

scoped macro "bv_bit_grind" : tactic =>
  `(tactic| ((try (apply BitVec.eq_of_getLsbD_eq; intro _ _)); (try bv_bit_norm); grind))

end

end Lean.Kernel.LAsm.ByteInterp
