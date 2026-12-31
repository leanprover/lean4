/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Decode
import Lean.Kernel.LAsm.ByteInterp.ByteArrayLemmas
import Lean.Kernel.LAsm.ByteInterp.BvBitTactics

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp

private theorem u32_shl3_toUSize_toNat {idx : UInt32} (h : idx.toNat < Packed.constIndexLimit) :
    (idx.toUSize <<< 3).toNat = idx.toNat * 8 := by
  unfold Packed.constIndexLimit at h
  have := USize.le_size
  rw [usize_shl3_toNat (by rw [UInt32.toNat_toUSize]; omega), UInt32.toNat_toUSize]

private theorem u32_shr3_toNat (x : UInt32) : (x >>> 3).toNat = x.toNat / 8 := by
  rw [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 by decide,
    Nat.shiftRight_eq_div_pow]

theorem u32_aligned_shl3_eq {imm32 : UInt32} (h : (imm32 &&& 7) = 0) :
    (imm32 >>> 3).toUSize <<< 3 = imm32.toUSize := by
  have hmod : imm32.toNat % 8 = 0 := by
    have hn := congrArg UInt32.toNat h
    rw [UInt32.toNat_and, show (7 : UInt32).toNat = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hn
    exact hn
  have hlt32 : imm32.toNat < 2 ^ 32 := imm32.toBitVec.isLt
  have := USize.le_size
  apply USize.toNat.inj
  rw [usize_shl3_toNat (by rw [UInt32.toNat_toUSize, u32_shr3_toNat]; omega),
    UInt32.toNat_toUSize, UInt32.toNat_toUSize, u32_shr3_toNat]
  omega

private theorem ugetUInt64LE_hiU32 (w : ByteArray) (off : USize) (h : off.toNat + 8 ≤ w.size) :
    ((w.ugetUInt64LE off h) >>> 32).toUInt32 = readUInt32LENat w (off.toNat + 4) (by omega) := by
  have hb (k : Fin 8) := ugetUInt64LE_byte w off h k
  unfold readUInt32LENat
  simp only [Nat.add_assoc]
  rw [← hb ⟨4, by decide⟩, ← hb ⟨5, by decide⟩, ← hb ⟨6, by decide⟩, ← hb ⟨7, by decide⟩]
  generalize w.ugetUInt64LE off h = x
  apply UInt32.eq_of_toBitVec_eq
  bv_bit_grind

theorem decodeAluWidth_eq_some_iff (b : UInt8) (w : AluWidth) :
    decodeAluWidth b = some w ↔ b = encodeAluWidth w :=
  ⟨fun h => by unfold decodeAluWidth at h; split at h <;> cases h <;> rfl,
   fun h => by subst h; cases w <;> rfl⟩

theorem decodeLaneWidth_eq_some_iff (b : UInt8) (m : LaneWidth) :
    decodeLaneWidth b = some m ↔ b = encodeLaneWidth m :=
  ⟨fun h => by unfold decodeLaneWidth at h; split at h <;> cases h <;> rfl,
   fun h => by subst h; cases m <;> rfl⟩

theorem decodeBool_eq_some_iff (b : UInt8) (x : Bool) :
    decodeBool b = some x ↔ b = encodeBool x :=
  ⟨fun h => by unfold decodeBool at h; split at h <;> cases h <;> rfl,
   fun h => by subst h; cases x <;> rfl⟩

theorem decodeFloatFmt_eq_some_iff (b : UInt8) (f : FloatFmt) :
    decodeFloatFmt b = some f ↔ b = encodeFloatFmt f :=
  ⟨fun h => by unfold decodeFloatFmt at h; split at h <;> cases h <;> rfl,
   fun h => by subst h; cases f <;> rfl⟩

theorem decodeFCmpOp_eq_some_iff (b : UInt8) (c : FCmpOp) :
    decodeFCmpOp b = some c ↔ b = encodeFCmpOp c :=
  ⟨fun h => by unfold decodeFCmpOp at h; split at h <;> cases h <;> rfl,
   fun h => by subst h; cases c <;> rfl⟩

private theorem decodeWord_eq_ugetUInt64LE {pp : Packed.Prog} {pcByte : USize}
    (hf : pcByte.toNat + 8 ≤ pp.words.size) (hmul : pcByte.toNat = (pcByte >>> 3).toNat * 8) :
    let word := pp.words.ugetUInt64LE pcByte hf
    decodeWord pp (pcByte >>> 3).toNat =
      decodeWordFields pp.consts word.toUInt8 (word >>> 8).toUInt8 (word >>> 16).toUInt8
        (word >>> 24).toUInt8 (word >>> 32).toUInt8 (word >>> 40).toUInt8 (word >>> 48).toUInt8
        (word >>> 32).toUInt32 := by
  dsimp only
  unfold decodeWord
  simp only [show (pcByte >>> 3).toNat * 8 + 8 ≤ pp.words.size by omega, ↓reduceDIte]
  have hb (k : Nat) (hk : k < 8) (s : UInt64) (hs : s = UInt64.ofNat (k * 8)) :
      (pp.words.ugetUInt64LE pcByte hf >>> s).toUInt8 =
        pp.words[pcByte.toNat + k]'(by omega) :=
    hs ▸ ugetUInt64LE_byte pp.words pcByte hf ⟨k, hk⟩
  have h0 : (pp.words.ugetUInt64LE pcByte hf).toUInt8 = pp.words[pcByte.toNat]'(by omega) := by
    simpa using ugetUInt64LE_byte pp.words pcByte hf ⟨0, by decide⟩
  rw [h0, hb 1 (by decide) 8 rfl, hb 2 (by decide) 16 rfl, hb 3 (by decide) 24 rfl,
    hb 4 (by decide) 32 rfl, hb 5 (by decide) 40 rfl, hb 6 (by decide) 48 rfl, ugetUInt64LE_hiU32]
  simp only [← hmul]

theorem decodeWordFields_unused (consts : ByteArray) (op b1 b2 b3 b4 b5 b6 : UInt8)
    (imm32 : UInt32) (hsp : isSpareOp op.toNat) :
    decodeWordFields consts op b1 b2 b3 b4 b5 b6 imm32 = none := by
  unfold decodeWordFields
  dsimp only
  split <;> first | rfl | (exfalso; revert hsp; decide)

private theorem readUInt64LENat_congr (a : ByteArray) {i j : Nat} (hij : i = j)
    (hi : i + 8 ≤ a.size) (hj : j + 8 ≤ a.size) :
    readUInt64LENat a i hi = readUInt64LENat a j hj := by
  subst hij
  rfl

theorem decodeConst_map_eq_some {consts : ByteArray} {idx : UInt32} {f : UInt64 → Instr}
    {ins : Instr} (h : (decodeConst consts idx).map f = some ins) :
    ∃ (h1 : idx.toNat < Packed.constIndexLimit) (h2 : idx.toNat * 8 + 8 ≤ consts.size),
      ins = f (consts.ugetUInt64LE (idx.toUSize <<< 3)
        (by rw [u32_shl3_toUSize_toNat h1]; exact h2)) := by
  unfold decodeConst at h
  split at h
  · split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨‹_›, ‹_›, ?_⟩
      rw [← h]
      congr 1
      exact ((ByteArray.ugetUInt64LE_eq_bytes ..).trans
        (readUInt64LENat_congr consts (u32_shl3_toUSize_toNat ‹_›) _ _)).symm
    · cases h
  · cases h

theorem EncodedValid.decodeFields_of_ugetUInt64LE {P : Boxed.Prog} {pp : Packed.Prog}
    (hv : EncodedValid P pp) {pcByte : USize} (hpc : (pcByte >>> 3).toNat < P.code.size)
    (hmul : pcByte.toNat = (pcByte >>> 3).toNat * 8) (hf : pcByte.toNat + 8 ≤ pp.words.size) :
    let word := pp.words.ugetUInt64LE pcByte hf
    decodeWordFields pp.consts word.toUInt8 (word >>> 8).toUInt8 (word >>> 16).toUInt8
      (word >>> 24).toUInt8 (word >>> 32).toUInt8 (word >>> 40).toUInt8 (word >>> 48).toUInt8
      (word >>> 32).toUInt32 = some (P.code[(pcByte >>> 3).toNat]'hpc) := by
  dsimp only
  rw [← decodeWord_eq_ugetUInt64LE hf hmul]
  exact hv.decodeEq _ hpc

private theorem allIdx_iff (p : Nat → Bool) :
    ∀ (n i : Nat), allIdx p n i = true ↔ ∀ j, i ≤ j → j < i + n → p j = true
  | 0, _ => ⟨fun _ _ _ _ => by omega, fun _ => rfl⟩
  | n + 1, i => by
    unfold allIdx
    split
    · next hp =>
      rw [allIdx_iff p n (i + 1)]
      exact ⟨fun h j hij hjn => if hji : j = i then hji ▸ hp else h j (by omega) (by omega),
        fun h j hij hjn => h j (by omega) (by omega)⟩
    · next hnp =>
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (h i (by omega) (by omega)) hnp⟩

theorem checkEncoded_sound {P : Boxed.Prog} {pp : Packed.Prog} (h : checkEncoded P pp = true) :
    EncodedValid P pp := by
  unfold checkEncoded checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allIdx_iff, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, hw⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_, h5, h6, fun i hi => ?_⟩
  · have := h4 i (Nat.zero_le _) (by omega)
    simpa [hi] using this
  · have := hw i (Nat.zero_le _) (by omega)
    simp only [hi, ↓reduceDIte] at this
    cases hdec : decodeWord pp i with
    | none => simp [hdec] at this
    | some ins => simp [hdec] at this; exact this ▸ rfl

end Lean.Kernel.LAsm.ByteInterp
