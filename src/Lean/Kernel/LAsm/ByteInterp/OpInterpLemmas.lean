module

public import LAsm.ByteInterp.OpInterp
import LAsm.ByteInterp.BvBitTactics

public section

namespace LAsm.ByteInterp

@[expose, inline] def boolOfBit1 (b : BitVec 1) : Bool :=
  b != 0#1

@[expose] def interpCmp {n : Nat} (c : CmpOp) (a b : BitVec n) : Bool :=
  match c with
  | .eq => a == b
  | .ne => a != b
  | .ult => a < b
  | .ule => a ≤ b
  | .ugt => b < a
  | .uge => b ≤ a
  | .slt => BitVec.slt a b
  | .sle => BitVec.sle a b
  | .sgt => BitVec.slt b a
  | .sge => BitVec.sle b a

@[expose] def sdivOk {n : Nat} (a b : BitVec n) : Bool :=
  b != 0 && !(a == BitVec.intMin n && b == BitVec.allOnes n)

@[simp] theorem sdivOk_eq_true {n : Nat} {a b : BitVec n} :
    sdivOk a b = true ↔ b ≠ 0 ∧ ¬(a = BitVec.intMin n ∧ b = BitVec.allOnes n) := by
  grind [sdivOk]

@[expose] def addcSum {n : Nat} (a b : BitVec n) (c : BitVec 1) : BitVec n :=
  BitVec.ofNat n (a.toNat + b.toNat + c.toNat)

@[expose] def addcCarry {n : Nat} (a b : BitVec n) (c : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (decide (a.toNat + b.toNat + c.toNat ≥ 2 ^ n))

@[expose] def subbDiff {n : Nat} (a b : BitVec n) (c : BitVec 1) : BitVec n :=
  a - b - BitVec.ofNat n c.toNat

@[expose] def subbBorrow {n : Nat} (a b : BitVec n) (c : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (decide (a.toNat < b.toNat + c.toNat))

@[expose] def umulHi {n : Nat} (a b : BitVec n) : BitVec n :=
  BitVec.ofNat n ((a.toNat * b.toNat) >>> n)

@[expose] def smulHi {n : Nat} (a b : BitVec n) : BitVec n :=
  BitVec.ofInt n ((a.toInt * b.toInt) >>> n)

@[expose] def extendLoadedLane (b : LaneWidth) (signed : Bool) (dst : AluWidth) (raw : Nat) :
    BitVec dst.bits :=
  let srcBv : BitVec b.bits := BitVec.ofNat b.bits raw
  (if signed then ExtMode.sext else .zext).extend dst.bits srcBv

private theorem aluMask_toNat (w : AluWidth) : (aluMask w).toNat = 2 ^ w.bits - 1 := by
  cases w <;> decide

private theorem u64_and_mask_toNat (w : AluWidth) (v : UInt64) :
    (v &&& aluMask w).toNat = v.toNat % 2 ^ w.bits := by
  rw [UInt64.toNat_and, aluMask_toNat, Nat.and_two_pow_sub_one_eq_mod]

theorem u64_and_fff_toNat (v : UInt64) : (v &&& 0xffffffff).toNat = v.toNat % 2 ^ 32 := by
  simpa [aluMask] using u64_and_mask_toNat .W32 v

theorem u64_shl_and63 (a b : UInt64) : a <<< (b &&& 63) = a <<< b := by
  apply UInt64.eq_of_toBitVec_eq
  bv_bit_grind

theorem u64_shr_and63 (a b : UInt64) : a >>> (b &&& 63) = a >>> b := by
  apply UInt64.eq_of_toBitVec_eq
  bv_bit_grind

theorem sext32i_toBitVec (imm : Int32) :
    (sext32i imm).toBitVec = imm.toBitVec.signExtend 64 := by
  unfold sext32i
  rw [Int64.toBitVec_toUInt64, Int32.toBitVec_toInt64]

private theorem alignMask_getLsbD {alignLog2 : UInt8} (hlog : alignLog2 ≤ 12) {i : Nat}
    (hi : i < 64) : (alignMask alignLog2).toBitVec.getLsbD i = decide (alignLog2.toNat ≤ i) := by
  have hk : alignLog2.toNat ≤ 12 := UInt8.le_iff_toNat_le.mp hlog
  have hpow : 2 ^ alignLog2.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h1le : 1 ≤ 2 ^ alignLog2.toNat := Nat.one_le_pow _ _ (by decide)
  have hsh : ((1 : UInt64) <<< alignLog2.toUInt64).toNat = 2 ^ alignLog2.toNat := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, show (1 : UInt64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by omega : alignLog2.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt hpow]
  have hsub : (((1 : UInt64) <<< alignLog2.toUInt64) - 1).toBitVec =
      BitVec.ofNat 64 (2 ^ alignLog2.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec,
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh]; exact h1le),
      hsh, BitVec.toNat_ofNat, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  unfold alignMask
  rw [UInt64.toBitVec_not, BitVec.getLsbD_not, hsub, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
  cases h : decide (i < alignLog2.toNat) <;> simp_all <;> omega

theorem alignMask_and_toBitVec (x : UInt64) {alignLog2 : UInt8} (hlog : alignLog2 ≤ 12) :
    (x &&& alignMask alignLog2).toBitVec =
      BitVec.ofNat 64 ((x.toNat / 2 ^ alignLog2.toNat) * 2 ^ alignLog2.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, alignMask_getLsbD hlog hi, BitVec.getLsbD_ofNat,
    ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases hki : alignLog2.toNat ≤ i
  · simp [hi, hki, show alignLog2.toNat + (i - alignLog2.toNat) = i by omega, BitVec.getLsbD]
  · simp [hi, hki]

private theorem u64_and_allOnes (v : UInt64) : v &&& 0xffffffffffffffff = v :=
  UInt64.toNat.inj (by
    simpa [aluMask, Nat.mod_eq_of_lt v.toNat_lt_size] using u64_and_mask_toNat .W64 v)

theorem encInt_toNat (w : AluWidth) (x : BitVec w.bits) : (encInt w x).toNat = x.toNat := by
  cases w with
  | W32 =>
    simpa [encInt] using Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))
  | W64 => rfl

@[simp] theorem decInt_encInt (w : AluWidth) (x : BitVec w.bits) :
    decInt w (encInt w x) = x := by
  cases w with
  | W32 =>
    apply BitVec.eq_of_toNat_eq
    change (encInt .W32 x).toNat % 2 ^ 32 = x.toNat
    rw [encInt_toNat, show 32 = AluWidth.W32.bits from rfl, Nat.mod_eq_of_lt x.isLt]
  | W64 => rfl

private theorem encInt_decInt (w : AluWidth) (v : UInt64) :
    encInt w (decInt w v) = v &&& aluMask w := by
  cases w with
  | W32 =>
    apply UInt64.toNat.inj
    rw [encInt_toNat, u64_and_mask_toNat .W32 v]
    rfl
  | W64 => exact (u64_and_allOnes v).symm

theorem encInt_decInt_of_lt {w : AluWidth} {v : UInt64} (hv : v.toNat < 2 ^ w.bits) :
    encInt w (decInt w v) = v := by
  rw [encInt_decInt]
  exact UInt64.toNat.inj (by rw [u64_and_mask_toNat, Nat.mod_eq_of_lt hv])

theorem encInt_decInt_of_mask {w : AluWidth} {v : UInt64} (hv : v &&& aluMask w = v) :
    encInt w (decInt w v) = v := by
  rw [encInt_decInt, hv]

private theorem encInt_inj {w : AluWidth} {x y : BitVec w.bits}
    (h : encInt w x = encInt w y) : x = y := by
  have := congrArg (decInt w) h
  rwa [decInt_encInt, decInt_encInt] at this

private theorem encInt_beq_iff (w : AluWidth) (x y : BitVec w.bits) :
    (encInt w x == encInt w y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨encInt_inj, congrArg _⟩

theorem encInt_zero (w : AluWidth) : encInt w (0#(w.bits)) = 0 :=
  UInt64.toNat.inj (by simp [encInt_toNat])

private theorem encInt_eq_zero_iff (w : AluWidth) (x : BitVec w.bits) :
    (encInt w x == 0) = (x == 0#(w.bits)) := by
  rw [← encInt_zero w, encInt_beq_iff]

private theorem u64_shr_toNat (x k : UInt64) (hk : k.toNat < 64) :
    (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u64_toBitVec_shl_ofNat (x : UInt64) {k : Nat} (hk : k < 64) :
    (x <<< UInt64.ofNat k).toBitVec = x.toBitVec <<< k := by
  have hmod : (UInt64.ofNat k).toBitVec % (64 : BitVec 64) = BitVec.ofNat 64 k :=
    BitVec.eq_of_toNat_eq (by
      simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk])
  rw [UInt64.toBitVec_shiftLeft, hmod, BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem u64_toBitVec_ashr_ofNat (x : Int64) {k : Nat} (hk : k < 64) :
    (x >>> (UInt64.ofNat k).toInt64).toBitVec = x.toBitVec.sshiftRight k := by
  have hsmod : (UInt64.ofNat k).toInt64.toBitVec.smod (64 : BitVec 64) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_smod, UInt64.toBitVec_toInt64]
    have hbv : (UInt64.ofNat k).toBitVec = BitVec.ofNat 64 k :=
      BitVec.eq_of_toNat_eq (by simp)
    have h1 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      simp [show 2 * k < 2 ^ 64 by omega]
    rw [hbv, h1, show (64 : BitVec 64).toInt = 64 by decide,
      Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  rw [Int64.toBitVec_shiftRight, hsmod]
  dsimp only [BitVec.sshiftRight']
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem sext64_of_shift {k : Nat} (hk0 : 0 < k) (hk : k ≤ 64) (x : UInt64) :
    (sext64 (UInt8.ofNat (64 - k)) x).toBitVec = (x.toBitVec.truncate k).signExtend 64 := by
  unfold sext64
  have hu8 : (UInt8.ofNat (64 - k)).toUInt64 = UInt64.ofNat (64 - k) :=
    UInt64.toNat.inj (by simp; omega)
  rw [hu8, u64_toBitVec_ashr_ofNat _ (by omega), UInt64.toBitVec_toInt64,
    u64_toBitVec_shl_ofNat x (by omega)]
  bv_bit_grind

private theorem sext64_toInt (w : AluWidth) (a : BitVec w.bits) :
    (sext64 (aluShift w) (encInt w a)).toInt = a.toInt := by
  rw [← Int64.toInt_toBitVec]
  cases w with
  | W32 =>
    have h := sext64_of_shift (k := 32) (by decide) (by decide) (encInt .W32 a)
    rw [show (encInt .W32 a).toBitVec.truncate 32 = a from decInt_encInt .W32 a] at h
    rw [aluShift, show (32 : UInt8) = UInt8.ofNat (64 - 32) from rfl, h,
      BitVec.toInt_signExtend_of_le (by decide)]
  | W64 =>
    have h : (sext64 0 (encInt .W64 a)).toBitVec = a := by
      simpa [encInt] using sext64_of_shift (k := 64) (by decide) (by decide) (encInt .W64 a)
    rw [aluShift, h]

theorem encInt_u32_add (a b : BitVec 32) :
    (encInt .W32 a + encInt .W32 b) &&& 0xffffffff = encInt .W32 (a + b) :=
  UInt64.toNat.inj (by
    simp only [u64_and_fff_toNat, UInt64.toNat_add, encInt_toNat, BitVec.toNat_add,
      AluWidth.bits, AluWidth.bytes]
    omega)

theorem encInt_u64_sub (a b : BitVec 64) : encInt .W64 a - encInt .W64 b = encInt .W64 (a - b) :=
  rfl

theorem encInt_u32_sub (a b : BitVec 32) :
    (encInt .W32 a - encInt .W32 b) &&& 0xffffffff = encInt .W32 (a - b) :=
  UInt64.toNat.inj (by
    have := b.isLt
    simp only [u64_and_fff_toNat, UInt64.toNat_sub, encInt_toNat, BitVec.toNat_sub,
      AluWidth.bits, AluWidth.bytes]
    omega)

theorem encInt_u32_mul (a b : BitVec 32) :
    (encInt .W32 a * encInt .W32 b) &&& 0xffffffff = encInt .W32 (a * b) :=
  UInt64.toNat.inj (by
    rw [u64_and_fff_toNat, UInt64.toNat_mul, encInt_toNat, encInt_toNat, encInt_toNat,
      BitVec.toNat_mul, Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩]
    rfl)

private theorem u64_and_pow_sub_one {m : UInt64} (k : Nat) (hm : m.toNat = 2 ^ k - 1)
    (v : UInt64) : (v &&& m).toNat = v.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem encInt_u32_and_31 (b : BitVec 32) (hb : b.toNat < 32) :
    encInt .W32 b &&& 31 = encInt .W32 b :=
  UInt64.toNat.inj (by rw [u64_and_pow_sub_one 5 (by decide), encInt_toNat, Nat.mod_eq_of_lt hb])

theorem encInt_u64_shl (a b : BitVec 64) (hb : b.toNat < 64) :
    encInt .W64 a <<< encInt .W64 b = encInt .W64 (a <<< b) :=
  UInt64.toNat.inj (by
    simp only [UInt64.toNat_shiftLeft, encInt_toNat, Nat.mod_eq_of_lt hb,
      BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, AluWidth.bits, AluWidth.bytes])

theorem encInt_u32_shl_mask31 (a b : BitVec 32) (hb : b.toNat < 32) :
    (encInt .W32 a <<< (encInt .W32 b &&& 31)) &&& 0xffffffff = encInt .W32 (a <<< b) := by
  rw [encInt_u32_and_31 b hb]
  apply UInt64.toNat.inj
  simp only [u64_and_fff_toNat, UInt64.toNat_shiftLeft, encInt_toNat,
    Nat.mod_eq_of_lt (by omega : b.toNat < 64), BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩

theorem encInt_u64_lshr (a b : BitVec 64) (hb : b.toNat < 64) :
    encInt .W64 a >>> encInt .W64 b = encInt .W64 (a >>> b) :=
  UInt64.toNat.inj (by
    simp only [UInt64.toNat_shiftRight, encInt_toNat, Nat.mod_eq_of_lt hb,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight])

theorem encInt_u32_lshr_mask31 (a b : BitVec 32) (hb : b.toNat < 32) :
    encInt .W32 a >>> (encInt .W32 b &&& 31) = encInt .W32 (a >>> b) := by
  rw [encInt_u32_and_31 b hb]
  exact UInt64.toNat.inj (by
    simp only [UInt64.toNat_shiftRight, encInt_toNat,
      Nat.mod_eq_of_lt (by omega : b.toNat < 64), BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight])

theorem encInt_u32_lshr_lt (a : BitVec 32) (b : UInt64) : (encInt .W32 a >>> b).toNat < 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, encInt_toNat]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt

theorem interpAshr64_eq (a b : BitVec 64) (hb : b.toNat < 64) :
    interpAshr64 (encInt .W64 a) (encInt .W64 b) = encInt .W64 (BitVec.sshiftRight a b.toNat) := by
  unfold interpAshr64
  have hm : encInt .W64 b &&& 63 = UInt64.ofNat b.toNat :=
    UInt64.toNat.inj (by
      rw [u64_and_pow_sub_one 6 (by decide), encInt_toNat, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)])
  rw [hm]
  apply UInt64.eq_of_toBitVec_eq
  rw [Int64.toBitVec_toUInt64, u64_toBitVec_ashr_ofNat _ hb]
  rfl

theorem interpAshr32_eq (a b : BitVec 32) (hb : b.toNat < 32) :
    interpAshr32 (encInt .W32 a) (encInt .W32 b) = encInt .W32 (BitVec.sshiftRight a b.toNat) := by
  unfold interpAshr32
  have h32b : (32 + (encInt .W32 b &&& 31) : UInt64) = UInt64.ofNat (32 + b.toNat) := by
    rw [encInt_u32_and_31 b hb]
    exact UInt64.toNat.inj (by simp [encInt_toNat])
  rw [h32b]
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_and, Int64.toBitVec_toUInt64, u64_toBitVec_ashr_ofNat _ (by omega),
    UInt64.toBitVec_toInt64, show (32 : UInt64) = UInt64.ofNat 32 from rfl,
    u64_toBitVec_shl_ofNat _ (by decide : 32 < 64),
    show (0xffffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) by decide]
  dsimp only [encInt]
  bv_bit_grind

theorem interpAshr32_and_mask (a b : UInt64) : interpAshr32 a b &&& 0xffffffff = interpAshr32 a b :=
  UInt64.toNat.inj (by rw [u64_and_fff_toNat, interpAshr32, u64_and_fff_toNat, Nat.mod_mod])

theorem interpCmpW_eq_interpCmp (c : CmpOp) (w : AluWidth) (a b : BitVec w.bits) :
    interpCmpW (CmpOp.toCode c) w (encInt w a) (encInt w b) = encBool (interpCmp c a b) := by
  unfold interpCmpW interpCmpU64 encBool
  congr 1
  have hult (x y : BitVec w.bits) : decide (encInt w x < encInt w y) = decide (x < y) :=
    decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, encInt_toNat, encInt_toNat, BitVec.lt_def])
  have hule (x y : BitVec w.bits) : decide (encInt w x ≤ encInt w y) = decide (x ≤ y) :=
    decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le, encInt_toNat, encInt_toNat, BitVec.le_def])
  have hslt (x y : BitVec w.bits) :
      decide (sext64 (aluShift w) (encInt w x) < sext64 (aluShift w) (encInt w y)) = x.slt y :=
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, sext64_toInt, sext64_toInt,
        BitVec.slt_iff_toInt_lt])
  have hsle (x y : BitVec w.bits) :
      decide (sext64 (aluShift w) (encInt w x) ≤ sext64 (aluShift w) (encInt w y)) = x.sle y :=
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, Int64.le_iff_toInt_le, sext64_toInt, sext64_toInt,
        BitVec.sle_iff_toInt_le])
  cases c <;>
    simp [interpCmpBool, CmpOp.toCode, interpCmp, bne, encInt_beq_iff, hult, hule, hslt, hsle]

theorem encInt_udiv (w : AluWidth) (a b : BitVec w.bits) :
    encInt w a / encInt w b = encInt w (a / b) :=
  UInt64.toNat.inj (by simp only [UInt64.toNat_div, encInt_toNat, BitVec.toNat_udiv])

theorem encInt_urem (w : AluWidth) (a b : BitVec w.bits) :
    encInt w a % encInt w b = encInt w (a % b) :=
  UInt64.toNat.inj (by simp only [UInt64.toNat_mod, encInt_toNat, BitVec.toNat_umod])

theorem sdivOkU64_eq_sdivOk (w : AluWidth) (a b : BitVec w.bits) :
    sdivOkU64 w (encInt w a) (encInt w b) = sdivOk a b := by
  have hb0 : (encInt w b != 0) = (b != 0) := by simp [bne, encInt_eq_zero_iff]
  cases w
  · rw [sdivOkU64, sdivOk, hb0,
      show (0x80000000 : UInt64) = encInt .W32 (BitVec.intMin 32) by decide,
      show (0xffffffff : UInt64) = encInt .W32 (BitVec.allOnes 32) by decide,
      encInt_beq_iff, encInt_beq_iff]
    rfl
  · rw [sdivOkU64, sdivOk, hb0,
      show (0x8000000000000000 : UInt64) = encInt .W64 (BitVec.intMin 64) by decide,
      show (0xffffffffffffffff : UInt64) = encInt .W64 (BitVec.allOnes 64) by decide,
      encInt_beq_iff, encInt_beq_iff]
    rfl

theorem boolOfBit1_ofBool (b : Bool) : boolOfBit1 (BitVec.ofBool b) = b := by
  cases b <;> rfl

theorem interpAddc_eq (w : AluWidth) (a b : BitVec w.bits) (c : Bool) :
    interpAddc w (encInt w a) (encInt w b) (encBool c) =
      (encInt w (addcSum a b (BitVec.ofBool c)),
        encBool (boolOfBit1 (addcCarry a b (BitVec.ofBool c)))) := by
  cases w <;> cases c <;> (
    have ha := a.isLt
    have hb := b.isLt
    simp only [AluWidth.bits, AluWidth.bytes] at ha hb
    simp [interpAddc, interpAddcLo, interpAddcHi, addcSum, addcCarry, boolOfBit1_ofBool,
      encBool, Bool.toUInt64, ← UInt64.toNat_inj, u64_and_fff_toNat,
      -UInt64.toNat_and, encInt_toNat, UInt64.lt_iff_toNat_lt]
    try constructor
    all_goals (try split <;> try split) <;> simp_all <;> omega)

theorem interpSubb_eq (w : AluWidth) (a b : BitVec w.bits) (c : Bool) :
    interpSubb w (encInt w a) (encInt w b) (encBool c) =
      (encInt w (subbDiff a b (BitVec.ofBool c)),
        encBool (boolOfBit1 (subbBorrow a b (BitVec.ofBool c)))) := by
  cases w <;> cases c <;> (
    have ha := a.isLt
    have hb := b.isLt
    simp only [AluWidth.bits, AluWidth.bytes] at ha hb
    simp [interpSubb, interpSubbLo, interpSubbHi, subbDiff, subbBorrow, boolOfBit1_ofBool,
      encBool, Bool.toUInt64, ← UInt64.toNat_inj, u64_and_fff_toNat,
      -UInt64.toNat_and, UInt64.toNat_sub, encInt_toNat, UInt64.lt_iff_toNat_lt,
      encInt_beq_iff, ← BitVec.toNat_inj]
    try constructor
    all_goals (try split <;> try split) <;> simp_all <;> omega)

private theorem mulHi64_toNat (a b : UInt64) :
    (mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  dsimp only [mulHi64]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h32_64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have hshr (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := u64_shr_toNat x 32 (by decide)
  have hmul {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
      (x * y).toNat = x.toNat * y.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt hx hy)]
  let a0 := a.toNat % 2 ^ 32
  let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32
  let b1 := b.toNat / 2 ^ 32
  have hp00 : ((a &&& 0xffffffff) * (b &&& 0xffffffff)).toNat = a0 * b0 := by
    rw [hmul (by rw [u64_and_fff_toNat]; omega) (by rw [u64_and_fff_toNat]; omega),
      u64_and_fff_toNat, u64_and_fff_toNat]
  have hp01 : ((a &&& (0xffffffff : UInt64)) * (b >>> 32)).toNat = a0 * b1 := by
    rw [hmul (by rw [u64_and_fff_toNat]; omega) (by rw [hshr]; omega), u64_and_fff_toNat, hshr]
  have hp10 : ((a >>> 32) * (b &&& 0xffffffff)).toNat = a1 * b0 := by
    rw [hmul (by rw [hshr]; omega) (by rw [u64_and_fff_toNat]; omega), hshr, u64_and_fff_toNat]
  have hp11 : ((a >>> 32) * (b >>> 32)).toNat = a1 * b1 := by
    rw [hmul (by rw [hshr]; omega) (by rw [hshr]; omega), hshr, hshr]
  have hlt00 : a0 * b0 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  let midN := a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32
  have hmul_ab : a.toNat * b.toNat = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
    rw [show a.toNat = a1 * 2 ^ 32 + a0 by omega, show b.toNat = b1 * 2 ^ 32 + b0 by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, ← h32_64]
    ac_rfl
  have hq : (a.toNat * b.toNat) / 2 ^ 64 =
      a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32 := by
    rw [hmul_ab]; dsimp only [midN]; omega
  have hq_lt := hq ▸ Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  simp only [hq, UInt64.toNat_add, hshr, u64_and_fff_toNat, hp00, hp01, hp10, hp11]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp only [midN] at hq_lt; omega)]

theorem interpUmulw_eq (w : AluWidth) (a b : BitVec w.bits) :
    interpUmulw w (encInt w a) (encInt w b) = (encInt w (a * b), encInt w (umulHi a b)) := by
  have hhi_lt : (a.toNat * b.toNat) / 2 ^ w.bits < 2 ^ w.bits :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt)
  cases w with
  | W32 =>
    have hp : (encInt .W32 a * encInt .W32 b).toNat = a.toNat * b.toNat := by
      rw [UInt64.toNat_mul, encInt_toNat, encInt_toNat,
        Nat.mod_eq_of_lt ((by decide : 2 ^ 32 * 2 ^ 32 = 2 ^ 64) ▸
          Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt)]
    simp only [interpUmulw, interpMulwLo, interpUmulwHi,
      show (AluWidth.W32 == AluWidth.W64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · exact UInt64.toNat.inj (by rw [u64_and_fff_toNat, hp, encInt_toNat, BitVec.toNat_mul]; rfl)
    · exact UInt64.toNat.inj (by
        rw [u64_shr_toNat _ 32 (by decide), show (32 : UInt64).toNat = 32 by decide, hp,
          encInt_toNat, umulHi, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt hhi_lt]
        rfl)
  | W64 =>
    simp only [interpUmulw, interpMulwLo, interpUmulwHi, beq_self_eq_true, ↓reduceIte]
    apply Prod.ext
    · rfl
    · exact UInt64.toNat.inj (by
        rw [mulHi64_toNat, encInt_toNat, encInt_toNat, encInt_toNat, umulHi, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hhi_lt]
        rfl)

private theorem laneMask_toBitVec (b : LaneWidth) :
    (laneMask b).toBitVec = BitVec.ofNat 64 (2 ^ b.bits - 1) := by
  cases b <;> decide

private theorem aluMask_toBitVec (w : AluWidth) :
    (aluMask w).toBitVec = BitVec.ofNat 64 (2 ^ w.bits - 1) := by
  cases w <;> decide

private theorem laneShift_eq (b : LaneWidth) : laneShift b = UInt8.ofNat (64 - b.bits) := by
  cases b <;> rfl

theorem interpExtNarrow_eq_extendLoadedLane (dst : AluWidth) (b : LaneWidth) (signed : Bool)
    (raw : UInt64) :
    interpExtNarrow dst b signed raw = encInt dst (extendLoadedLane b signed dst raw.toNat) := by
  have hof : ∀ k, BitVec.ofNat k raw.toNat = raw.toBitVec.truncate k :=
    fun k => BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
  have hsext : ∀ x : UInt64, (sext64 (laneShift b) x).toBitVec =
      (x.toBitVec.truncate b.bits).signExtend 64 := fun x => by
    rw [laneShift_eq]
    exact sext64_of_shift (k := b.bits) (by cases b <;> decide) (by cases b <;> decide) x
  cases dst <;> cases b <;> cases signed <;> (
    apply UInt64.eq_of_toBitVec_eq
    simp only [interpExtNarrow, extendLoadedLane, encInt, aluMask_toBitVec,
      laneMask_toBitVec, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_and,
      Int64.toBitVec_toUInt64, hsext, hof, LaneWidth.bits, AluWidth.bits, AluWidth.bytes]
    bv_bit_grind)

theorem interpSdiv_eq (w : AluWidth) (a b : UInt64) :
    interpSdiv w a b = encInt w (BitVec.sdiv (decInt w a) (decInt w b)) := by
  apply UInt64.eq_of_toBitVec_eq
  cases w <;> simp [interpSdiv, encInt, decInt]

theorem interpSrem_eq (w : AluWidth) (a b : UInt64) :
    interpSrem w a b = encInt w (BitVec.srem (decInt w a) (decInt w b)) := by
  apply UInt64.eq_of_toBitVec_eq
  cases w <;> simp [interpSrem, encInt, decInt]

private theorem u64_rot_amt (amt : UInt64) (k : Nat) (hk : k < 64) :
    (amt &&& UInt64.ofNat (2 ^ k - 1)).toNat = amt.toNat % 2 ^ k ∧
      (UInt64.ofNat (2 ^ k) - (amt &&& UInt64.ofNat (2 ^ k - 1))).toNat =
        2 ^ k - amt.toNat % 2 ^ k := by
  have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have h1 : (amt &&& UInt64.ofNat (2 ^ k - 1)).toNat = amt.toNat % 2 ^ k :=
    u64_and_pow_sub_one k (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) amt
  have hmU : (UInt64.ofNat (2 ^ k)).toNat = 2 ^ k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpow]
  refine ⟨h1, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hmU, h1]
      exact Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))),
    hmU, h1]

local macro "prove_rot " fn:ident rot:ident w:ident amt:ident : tactic =>
  `(tactic| (
    have hm32 : (0xffffffff : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases $w:ident
    · have ⟨h1, h2⟩ : ($amt &&& 31).toNat = ($amt).toNat % 32 ∧
          (32 - ($amt &&& 31)).toNat = 32 - ($amt).toNat % 32 := u64_rot_amt $amt 5 (by decide)
      simp only [$fn:term, encInt, decInt, UInt64.toBitVec_and, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, hm32,
        BitVec.truncate_eq_setWidth, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, $rot:term,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        LAsm.ByteInterp.bv_getLsbD_ofNat_two_pow_sub_one]
      grind
    · have ⟨h1, h2⟩ : ($amt &&& 63).toNat = ($amt).toNat % 64 ∧
          (64 - ($amt &&& 63)).toNat = 64 - ($amt).toNat % 64 := u64_rot_amt $amt 6 (by decide)
      simp only [$fn:term, encInt, decInt, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or, $rot:term,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, UInt64.toNat_toBitVec]
      grind))

theorem interpRotl_eq (w : AluWidth) (a amt : UInt64) :
    interpRotl w a amt = encInt w ((decInt w a).rotateLeft (decInt w amt).toNat) := by
  prove_rot interpRotl BitVec.getLsbD_rotateLeft w amt

theorem interpRotr_eq (w : AluWidth) (a amt : UInt64) :
    interpRotr w a amt = encInt w ((decInt w a).rotateRight (decInt w amt).toNat) := by
  prove_rot interpRotr BitVec.getLsbD_rotateRight w amt

theorem interpSmulw_eq (w : AluWidth) (a b : UInt64) :
    interpSmulw w a b =
      (encInt w (decInt w a * decInt w b), encInt w (smulHi (decInt w a) (decInt w b))) := by
  cases w with
  | W32 =>
    simp only [interpSmulw, interpMulwLo, interpSmulwHi,
      show (AluWidth.W32 == AluWidth.W64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · apply UInt64.toNat.inj
      dsimp only [decInt]
      rw [u64_and_fff_toNat, encInt_toNat, UInt64.toNat_mul, BitVec.toNat_mul]
      simp only [AluWidth.bits, AluWidth.bytes, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        UInt64.toNat_toBitVec]
      change a.toNat * b.toNat % 2 ^ 64 % 2 ^ 32 =
        (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) % 2 ^ 32
      rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.mul_mod]
    · have hdec (x : UInt64) : x.toUInt32.toInt32.toInt = (decInt .W32 x).toInt := by
        simp [decInt, Int32.toInt]
      have hab (x : UInt64) : (decInt .W32 x).toInt.natAbs ≤ 2 ^ 31 := by
        have : (decInt .W32 x).toInt < 2 ^ 31 := (decInt .W32 x).toInt_lt
        have : -(2 ^ 31 : Int) ≤ (decInt .W32 x).toInt := (decInt .W32 x).le_toInt
        omega
      have hnatAbs : ((decInt .W32 a).toInt * (decInt .W32 b).toInt).natAbs ≤ 2 ^ 62 := by
        rw [Int.natAbs_mul]
        exact (by decide : 2 ^ 31 * 2 ^ 31 = 2 ^ 62) ▸ Nat.mul_le_mul (hab a) (hab b)
      let p := a.toUInt32.toInt32.toInt64 * b.toUInt32.toInt32.toInt64
      have hpi : p.toInt = (decInt .W32 a).toInt * (decInt .W32 b).toInt := by
        rw [Int64.toInt_mul, Int32.toInt_toInt64, Int32.toInt_toInt64, hdec, hdec]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hpt := BitVec.toInt_eq_toNat_cond p.toBitVec
      have hpu : p.toUInt64.toNat = p.toBitVec.toNat := by
        rw [← UInt64.toNat_toBitVec, Int64.toBitVec_toUInt64]
      rw [← Int64.toInt, hpi, ← hpu] at hpt
      have hplt := p.toUInt64.toNat_lt
      apply UInt64.toNat.inj
      change (p.toUInt64 >>> 32).toNat = _
      rw [u64_shr_toNat _ 32 (by decide), show (32 : UInt64).toNat = 32 by decide,
        encInt_toNat, smulHi, BitVec.toNat_ofInt]
      simp only [Int.shiftRight_eq_div_pow, AluWidth.bits, AluWidth.bytes,
        show ((2 ^ (8 * 4) : Nat) : Int) = 2 ^ 32 by decide]
      split at hpt <;> omega
  | W64 =>
    simp only [interpSmulw, interpMulwLo, interpSmulwHi, beq_self_eq_true, ↓reduceIte,
      decInt, smulHi, UInt64.le_iff_toNat_le,
      show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 by decide]
    apply Prod.ext
    · rfl
    · apply UInt64.toNat.inj
      have ha := a.toNat_lt
      have hb := b.toNat_lt
      have hti (x : UInt64) : x.toBitVec.toInt =
          if 2 ^ 63 ≤ x.toNat then (x.toNat : Int) - 2 ^ 64 else (x.toNat : Int) := by
        have := x.toNat_lt
        rw [BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
        split <;> omega
      have hm := mulHi64_toNat a b
      have hmlt := (mulHi64 a b).toNat_lt
      simp only [encInt_toNat, AluWidth.bits, AluWidth.bytes, BitVec.toNat_ofInt,
        Int.shiftRight_eq_div_pow, show ((2 ^ (8 * 8) : Nat) : Int) = 2 ^ 64 by decide, hti]
      have hdiv (r : Int) : ((a.toNat * b.toNat : Nat) + r * 2 ^ 64) / 2 ^ 64 =
          (a.toNat * b.toNat : Nat) / 2 ^ 64 + r := Int.add_mul_ediv_right _ r (by decide)
      split <;> split
      · have heq : ((a.toNat : Int) - 2 ^ 64) * ((b.toNat : Int) - 2 ^ 64) =
            (a.toNat * b.toNat : Nat) + (-(a.toNat : Int) - b.toNat + 2 ^ 64) * 2 ^ 64 := by grind
        rw [heq, hdiv]; simp only [UInt64.toNat_sub, hm]; omega
      · have heq : (a.toNat : Int) * ((b.toNat : Int) - 2 ^ 64) =
            (a.toNat * b.toNat : Nat) + (-(a.toNat : Int)) * 2 ^ 64 := by grind
        rw [heq, hdiv]; simp only [UInt64.toNat_sub, hm]; omega
      · have heq : ((a.toNat : Int) - 2 ^ 64) * (b.toNat : Int) =
            (a.toNat * b.toNat : Nat) + (-(b.toNat : Int)) * 2 ^ 64 := by grind
        rw [heq, hdiv]; simp only [UInt64.toNat_sub, hm]; omega
      · simp only [hm]; omega

end LAsm.ByteInterp
