/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Float
public import Lean.Kernel.LAsm.BitVec
public import Lean.Kernel.LAsm.FloatFmt
import Lean.Kernel.LAsm.FloatFmtLemmas
import Lean.Kernel.LAsm.ByteInterp.BvBitTactics

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp

open Float.Model (UnpackedFloat)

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

private theorem u64_zext32_toUInt32 (a : BitVec 32) :
    (UInt64.ofBitVec (a.zeroExtend 64)).toUInt32 = UInt32.ofBitVec a := by
  grind

private theorem u64_zext64 (a : BitVec 64) :
    UInt64.ofBitVec (a.zeroExtend 64) = UInt64.ofBitVec a := by
  grind

private theorem u32_toUInt64_eq (v : BitVec 32) :
    (UInt32.ofBitVec v).toUInt64 = UInt64.ofBitVec (v.zeroExtend 64) := by
  grind

private theorem f32_ofBits_unpack (a : BitVec 32) :
    (Float32.ofBits (UInt32.ofBitVec a)).toModel.unpack = FloatFmt.Fp32.unpack a :=
  FloatFmt.unpack_pack_unpack .Fp32 a

private theorem f64_ofBits_unpack (a : BitVec 64) :
    (Float.ofBits (UInt64.ofBitVec a)).toModel.unpack = FloatFmt.Fp64.unpack a :=
  FloatFmt.unpack_pack_unpack .Fp64 a

private theorem beq_self_of_not_isNaN {u : UnpackedFloat} (h : u.isNaN = false) :
    u.beq u = true := by
  cases u with
  | notANumber => cases h
  | infinity s => cases s <;> rfl
  | zero s => cases s <;> rfl
  | finite s m e _ =>
    cases s <;>
      simp [UnpackedFloat.beq, UnpackedFloat.compare, compare, compareOfLessAndEq,
        Ordering.then, Ordering.swap]

private theorem u64OfF32_pack_ne_nan {u : UnpackedFloat} (h : u ≠ .notANumber) :
    u64OfF32 (.ofModel (.pack u)) = UInt64.ofBitVec ((FloatFmt.Fp32.pack u).zeroExtend 64) := by
  have hbeq : (Float32.ofModel (.pack u) == Float32.ofModel (.pack u)) = true :=
    beq_self_of_not_isNaN (FloatFmt.unpack_pack_not_isNaN .Fp32 h)
  rw [u64OfF32, ite_eq_left hbeq]
  exact u32_toUInt64_eq _

private theorem u64OfF64_pack_ne_nan {u : UnpackedFloat} (h : u ≠ .notANumber) :
    u64OfF64 (.ofModel (.pack u)) = UInt64.ofBitVec ((FloatFmt.Fp64.pack u).zeroExtend 64) := by
  have hbeq : (Float.ofModel (.pack u) == Float.ofModel (.pack u)) = true :=
    beq_self_of_not_isNaN (FloatFmt.unpack_pack_not_isNaN .Fp64 h)
  rw [u64OfF64, ite_eq_left hbeq]
  exact (u64_zext64 _).symm

private theorem u64OfF32_packOrQNaN (u : UnpackedFloat) {Q : BitVec 32 → Prop}
    (h : FloatFmt.Fp32.packOrQNaN u Q) :
    ∃ r, u64OfF32 (.ofModel (.pack u)) = UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases u with
  | notANumber => exact ⟨0x7fc00000#32, by decide, h _ (by decide)⟩
  | _ => exact ⟨FloatFmt.Fp32.pack _, u64OfF32_pack_ne_nan (by simp), h⟩

private theorem u64OfF64_packOrQNaN (u : UnpackedFloat) {Q : BitVec 64 → Prop}
    (h : FloatFmt.Fp64.packOrQNaN u Q) :
    ∃ r, u64OfF64 (.ofModel (.pack u)) = UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases u with
  | notANumber => exact ⟨0x7ff8000000000000#64, by decide, h _ (by decide)⟩
  | infinity _ | zero _ | finite _ _ _ _ =>
    exact ⟨FloatFmt.Fp64.pack _, u64OfF64_pack_ne_nan (by simp), h⟩

private theorem floatBin_packOrQNaN
    (uop : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (f32op : Float32 → Float32 → Float32) (f64op : Float → Float → Float)
    (h32 : ∀ x y, f32op x y = .ofModel (.pack (uop .binary32 x.toModel.unpack y.toModel.unpack)))
    (h64 : ∀ x y, f64op x y = .ofModel (.pack (uop .binary64 x.toModel.unpack y.toModel.unpack)))
    (f : FloatFmt) (a b : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (uop f.fmt (f.unpack a) (f.unpack b)) Q) :
    ∃ r, (match f with
      | .Fp32 => u64OfF32 (f32op (Float32.ofBits (UInt64.ofBitVec (a.zeroExtend 64)).toUInt32)
          (Float32.ofBits (UInt64.ofBitVec (b.zeroExtend 64)).toUInt32))
      | .Fp64 => u64OfF64 (f64op (Float.ofBits (UInt64.ofBitVec (a.zeroExtend 64)))
          (Float.ofBits (UInt64.ofBitVec (b.zeroExtend 64))))) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases f with
  | Fp32 =>
    rw [u64_zext32_toUInt32, u64_zext32_toUInt32, h32, f32_ofBits_unpack, f32_ofBits_unpack]
    exact u64OfF32_packOrQNaN _ h
  | Fp64 =>
    rw [u64_zext64, u64_zext64, h64, f64_ofBits_unpack, f64_ofBits_unpack]
    exact u64OfF64_packOrQNaN _ h

theorem floatAdd_packOrQNaN (f : FloatFmt) (a b : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.add f.fmt (f.unpack a) (f.unpack b)) Q) :
    ∃ r, floatAdd f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r :=
  floatBin_packOrQNaN .add (· + ·) (· + ·) (fun _ _ => rfl) (fun _ _ => rfl) f a b h

theorem floatSub_packOrQNaN (f : FloatFmt) (a b : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.sub f.fmt (f.unpack a) (f.unpack b)) Q) :
    ∃ r, floatSub f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r :=
  floatBin_packOrQNaN .sub (· - ·) (· - ·) (fun _ _ => rfl) (fun _ _ => rfl) f a b h

theorem floatMul_packOrQNaN (f : FloatFmt) (a b : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.mul f.fmt (f.unpack a) (f.unpack b)) Q) :
    ∃ r, floatMul f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r :=
  floatBin_packOrQNaN .mul (· * ·) (· * ·) (fun _ _ => rfl) (fun _ _ => rfl) f a b h

theorem floatDiv_packOrQNaN (f : FloatFmt) (a b : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.div f.fmt (f.unpack a) (f.unpack b)) Q) :
    ∃ r, floatDiv f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r :=
  floatBin_packOrQNaN .div (· / ·) (· / ·) (fun _ _ => rfl) (fun _ _ => rfl) f a b h

theorem floatFma_packOrQNaN (f : FloatFmt) (a b c : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.fma f.fmt (f.unpack a) (f.unpack b) (f.unpack c)) Q) :
    ∃ r, floatFma f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64))
      (UInt64.ofBitVec (c.zeroExtend 64)) = UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases f
  · simp only [floatFma, Float32.fma, Float32.Model.fma, u64_zext32_toUInt32, f32_ofBits_unpack]
    exact u64OfF32_packOrQNaN _ h
  · simp only [floatFma, Float.fma, Float.Model.fma, u64_zext64, f64_ofBits_unpack]
    exact u64OfF64_packOrQNaN _ h

theorem floatSqrt_packOrQNaN (f : FloatFmt) (a : Ty.Interp f) {Q : Ty.Interp f → Prop}
    (h : f.packOrQNaN (.sqrt f.fmt (f.unpack a)) Q) :
    ∃ r, floatSqrt f (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases f
  · simp only [floatSqrt, u64_zext32_toUInt32, Float32.sqrt, Float32.Model.sqrt, f32_ofBits_unpack]
    exact u64OfF32_packOrQNaN _ h
  · simp only [floatSqrt, u64_zext64, Float.sqrt, Float.Model.sqrt, f64_ofBits_unpack]
    exact u64OfF64_packOrQNaN _ h

private theorem not_beq_self_eq_isNaN (u : UnpackedFloat) : (!(u.beq u)) = u.isNaN := by
  cases h : u.isNaN
  · rw [beq_self_of_not_isNaN h]; rfl
  · cases u <;> simp [UnpackedFloat.isNaN, UnpackedFloat.beq, UnpackedFloat.compare] at h ⊢

theorem floatCmp_eq (c : FCmpOp) (f : FloatFmt) (a b : Ty.Interp f) :
    floatCmp c f (UInt64.ofBitVec (a.zeroExtend 64)) (UInt64.ofBitVec (b.zeroExtend 64)) =
      match c with
      | .eq => (f.unpack a).beq (f.unpack b)
      | .ne => !((f.unpack a).beq (f.unpack b))
      | .lt => (f.unpack a).lt (f.unpack b)
      | .le => (f.unpack a).le (f.unpack b)
      | .gt => (f.unpack b).lt (f.unpack a)
      | .ge => (f.unpack b).le (f.unpack a)
      | .uno => (f.unpack a).isNaN || (f.unpack b).isNaN := by
  cases f <;> cases c <;> simp [floatCmp, cmpOrd, bne, BEq.beq,
    Float32.beq, Float32.Model.beq, Float.beq, Float.Model.beq,
    f32_ofBits_unpack, f64_ofBits_unpack, not_beq_self_eq_isNaN,
    show ∀ x y : Float32,
      decide (x < y) = x.toModel.unpack.lt y.toModel.unpack from fun _ _ => rfl,
    show ∀ x y : Float32,
      decide (x ≤ y) = x.toModel.unpack.le y.toModel.unpack from fun _ _ => rfl,
    show ∀ x y : Float,
      decide (x < y) = x.toModel.unpack.lt y.toModel.unpack from fun _ _ => rfl,
    show ∀ x y : Float,
      decide (x ≤ y) = x.toModel.unpack.le y.toModel.unpack from fun _ _ => rfl]

theorem fpToSi_truncTo (f : FloatFmt) (w : AluWidth) (a : Ty.Interp f)
    {Q : BitVec w.bits → Prop} (h : f.truncTo BitVec.toInt a Q) :
    ∃ r, fpToSi f w (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  cases f <;> cases w
  all_goals
    refine ⟨_, UInt64.eq_of_toBitVec_eq ?_, FloatFmt.truncTo_toInt _ _ a h⟩
    simp [fpToSi, Float32.toInt32, Float32.toInt64, Float.toInt32, Float.toInt64,
      Float32.Model.toInt32, Float32.Model.toInt64, Float.Model.toInt32, Float.Model.toInt64,
      f32_ofBits_unpack, f64_ofBits_unpack]

theorem floatCvt_exts_packOrQNaN (a : BitVec 32) {Q : BitVec 64 → Prop}
    (h : FloatFmt.Fp64.packOrQNaN ((FloatFmt.Fp32.unpack a).convert .binary64) Q) :
    ∃ r, floatCvt .Fp32 .Fp64 (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  simp only [floatCvt, u64_zext32_toUInt32]
  change ∃ r, u64OfF64 (.ofModel (.pack
    ((Float32.ofBits (UInt32.ofBitVec a)).toModel.unpack.convert .binary64))) = _ ∧ Q r
  rw [f32_ofBits_unpack]
  exact u64OfF64_packOrQNaN _ h

theorem floatCvt_truncd_packOrQNaN (a : BitVec 64) {Q : BitVec 32 → Prop}
    (h : FloatFmt.Fp32.packOrQNaN ((FloatFmt.Fp64.unpack a).convert .binary32) Q) :
    ∃ r, floatCvt .Fp64 .Fp32 (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  simp only [floatCvt, u64_zext64]
  change ∃ r, u64OfF32 (.ofModel (.pack
    ((Float.ofBits (UInt64.ofBitVec a)).toModel.unpack.convert .binary32))) = _ ∧ Q r
  rw [f64_ofBits_unpack]
  exact u64OfF32_packOrQNaN _ h

theorem fpToUi_truncTo (f : FloatFmt) (w : AluWidth) (a : Ty.Interp f)
    {Q : BitVec w.bits → Prop} (h : f.truncTo BitVec.unsigned a Q) :
    ∃ r, fpToUi f w (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec (r.zeroExtend 64) ∧ Q r := by
  refine ⟨_, ?_, FloatFmt.truncTo_toUInt f w a h⟩
  cases f <;> cases w <;>
    simp [fpToUi, Float32.toUInt32, Float32.toUInt64, Float.toUInt32, Float.toUInt64,
      Float32.Model.toUInt32, Float32.Model.toUInt64, Float.Model.toUInt32, Float.Model.toUInt64,
      f32_ofBits_unpack, f64_ofBits_unpack]

theorem siToFp_eq (w : AluWidth) (f : FloatFmt) (a : BitVec w.bits) :
    siToFp w f (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec ((f.pack (.ofInt f.fmt a.toInt)).zeroExtend 64) := by
  cases w <;> cases f <;> simp only [siToFp]
  · rw [u64_zext32_toUInt32]
    exact u64OfF32_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 a.toInt)
  · rw [u64_zext32_toUInt32]
    exact u64OfF64_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 a.toInt)
  · rw [u64_zext64]
    exact u64OfF32_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 a.toInt)
  · rw [u64_zext64]
    exact u64OfF64_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 a.toInt)

theorem uiToFp_eq (w : AluWidth) (f : FloatFmt) (a : BitVec w.bits) :
    uiToFp w f (UInt64.ofBitVec (a.zeroExtend 64)) =
      UInt64.ofBitVec ((f.pack (.ofInt f.fmt (a.toNat : Int))).zeroExtend 64) := by
  cases w <;> cases f <;> simp only [uiToFp]
  · rw [u64_zext32_toUInt32]
    exact u64OfF32_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 (a.toNat : Int))
  · rw [u64_zext32_toUInt32]
    exact u64OfF64_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 (a.toNat : Int))
  · rw [u64_zext64]
    exact u64OfF32_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 (a.toNat : Int))
  · rw [u64_zext64]
    exact u64OfF64_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 (a.toNat : Int))

end Lean.Kernel.LAsm.ByteInterp
