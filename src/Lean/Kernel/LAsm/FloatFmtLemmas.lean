/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.BitVec
public import Lean.Kernel.LAsm.FloatFmt

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.FloatFmt
open Float.Model (Format UnpackedFloat)

private theorem unpackSign_packComponents {spec : Format} {s : UnpackedFloat.Sign} {e m} :
    UnpackedFloat.unpackSign (UnpackedFloat.packComponents spec s e m) = s.toBitVec := by
  ext i hi; grind [UnpackedFloat.unpackSign, UnpackedFloat.packComponents]

private theorem unpack_pack_not_isNaN_aux {spec : Format} {u : UnpackedFloat}
    (h : u ≠ .notANumber) :
    (UnpackedFloat.unpack spec (UnpackedFloat.pack spec u)).isNaN = false := by
  suffices UnpackedFloat.unpackExponent (UnpackedFloat.pack spec u) = -1#_ →
      UnpackedFloat.unpackMantissa (UnpackedFloat.pack spec u) = 0#_ by
    simp only [UnpackedFloat.unpack, apply_ite UnpackedFloat.isNaN, apply_dite UnpackedFloat.isNaN]
    split <;> simp_all [UnpackedFloat.isNaN]
  fun_cases UnpackedFloat.pack spec u with
  | case1 => contradiction
  | case2 | case4 => simp [UnpackedFloat.packedInfinity]
  | case3 => simp [UnpackedFloat.packedZero, Nat.ne_zero_of_lt spec.he]
  | case5 =>
    simp only [UnpackedFloat.unpackExponent_packComponents, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | case6 => simp [Nat.ne_zero_of_lt spec.he]

theorem unpack_pack_not_isNaN (f : FloatFmt) {u : UnpackedFloat} (h : u ≠ .notANumber) :
    (f.unpack (f.pack u)).isNaN = false := by
  cases f <;> exact unpack_pack_not_isNaN_aux h

theorem ofInt_ne_nan (f : FloatFmt) (n : Int) : UnpackedFloat.ofInt f.fmt n ≠ .notANumber := by
  grind [UnpackedFloat.ofInt, UnpackedFloat.normalize, UnpackedFloat.round,
    UnpackedFloat.roundWithAccuracy]

private theorem unpack_pack_unpack_aux {spec : Format}
    (hs : spec = .binary32 ∨ spec = .binary64) (a : BitVec spec.numBits) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec (UnpackedFloat.unpack spec a)) =
      UnpackedFloat.unpack spec a := by
  have hsign (s : UnpackedFloat.Sign) : UnpackedFloat.Sign.ofBitVec s.toBitVec = s := by
    cases s <;> rfl
  have hlog : (1#1 ++ UnpackedFloat.unpackMantissa a).toNat.log2 =
      spec.mantissaBitsWithoutImplicit := (Nat.log2_eq_iff (by simp)).mpr
    ⟨by simpa [BitVec.toNat_append, Nat.shiftLeft_eq] using Nat.left_le_or,
      by simpa [Nat.add_comm] using (1#1 ++ UnpackedFloat.unpackMantissa a).isLt⟩
  conv => lhs; arg 2; arg 2; simp only [UnpackedFloat.unpack]
  conv => rhs; simp only [UnpackedFloat.unpack]
  rcases hs with rfl | rfl <;>
  · split
    · split
      · simp [UnpackedFloat.pack, UnpackedFloat.packedInfinity, UnpackedFloat.unpack,
          unpackSign_packComponents, hsign]
      · simp [UnpackedFloat.pack, UnpackedFloat.packedNaN, UnpackedFloat.unpack]
    · split
      · split
        · simp [UnpackedFloat.pack, UnpackedFloat.packedZero, UnpackedFloat.unpack,
            unpackSign_packComponents, hsign]
        · have := (Nat.log2_lt (by bv_omega)).mpr (UnpackedFloat.unpackMantissa a).isLt
          simp only [UnpackedFloat.pack, Format.exponentBias, Format.mantissaBits, *]
          rw [ite_eq_right (by simp), ite_eq_right (by dsimp only at *; omega)]
          simp [UnpackedFloat.unpack, Format.exponentBias, unpackSign_packComponents, *]
      · simp only [UnpackedFloat.pack, Int.add_assoc, Int.sub_add_cancel, Int.toNat_natCast,
          hlog, Format.mantissaBits, BitVec.ofNat_toNat, BitVec.setWidth_append_eq_right,
          BitVec.setWidth_eq, ite_true]
        rw [ite_eq_right (by bv_omega)]
        simp_all [UnpackedFloat.unpack, unpackSign_packComponents]

theorem unpack_pack_unpack (f : FloatFmt) (a : Ty.Interp f) :
    f.unpack (f.pack (f.unpack a)) = f.unpack a := by
  cases f
  · exact unpack_pack_unpack_aux (.inl rfl) a
  · exact unpack_pack_unpack_aux (.inr rfl) a

theorem truncTo_toInt (f : FloatFmt) (w : AluWidth) (a : Ty.Interp f)
    {Q : BitVec w.bits → Prop} (h : f.truncTo BitVec.toInt a Q) :
    Q (match w with
      | .W32 => (f.unpack a).toInt32.toBitVec
      | .W64 => (f.unpack a).toInt64.toBitVec) := by
  cases hu : f.unpack a <;> simp only [FloatFmt.truncTo, hu] at h
  · exact h _
  · exact h _
  · cases w <;> exact h
  · cases w <;> refine h _ fun _ => BitVec.eq_of_toInt_eq ?_
    all_goals grind [UnpackedFloat.toInt32, UnpackedFloat.toInt64, UnpackedFloat.toInt,
      Int32.toInt, Int64.toInt, Int32.toInt_ofIntClamp, Int64.toInt_ofIntClamp]

theorem truncTo_toUInt (f : FloatFmt) (w : AluWidth) (a : Ty.Interp f)
    {Q : BitVec w.bits → Prop} (h : f.truncTo BitVec.unsigned a Q) :
    Q (match w with
      | .W32 => (f.unpack a).toUInt32.toBitVec
      | .W64 => (f.unpack a).toUInt64.toBitVec) := by
  cases hu : f.unpack a <;> simp only [FloatFmt.truncTo, hu] at h
  · exact h _
  · exact h _
  · cases w <;>
      simpa [UnpackedFloat.toUInt32, UnpackedFloat.toUInt64, UnpackedFloat.toInt,
        UInt32.ofNatClamp_eq_ofNat, UInt64.ofNatClamp_eq_ofNat] using h
  · cases w <;> refine h _ fun _ => BitVec.eq_of_toNat_eq ?_
    all_goals grind [UnpackedFloat.toUInt32, UnpackedFloat.toUInt64,
      UnpackedFloat.toInt, UInt32.ofNatClamp_eq_ofNat, UInt64.ofNatClamp_eq_ofNat]

end Lean.Kernel.LAsm.FloatFmt

end
