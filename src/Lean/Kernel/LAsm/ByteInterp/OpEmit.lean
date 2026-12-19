module

import LAsm.MemCfg.Impl.SyntaxRelations
import LAsm.MemLemmas
import LAsm.ToBytes
import LAsm.ByteInterp.BoxedLemmas
import LAsm.ByteInterp.InstrLemmas
import LAsm.ByteInterp.OpInterpLemmas
import LAsm.ByteInterp.FloatLemmas

namespace LAsm.ByteInterp

open LAsm.Impl LAsm.MemCfg.Impl

@[inline] def encTy {t : Ty} (v : t.Interp) : UInt64 :=
  UInt64.ofBitVec (v.zeroExtend 64)

@[inline] def decTy (t : Ty) (u : UInt64) : t.Interp :=
  u.toBitVec.truncate t.width

def encVars : {ts : List Ty} → vars Ty.Interp ts → List UInt64
  | [], () => []
  | _ :: _, (v, vs) => encTy v :: encVars vs

theorem ty_width_le_64 (t : Ty) : t.width ≤ 64 := by
  cases t with
  | bits w =>
    cases w with
    | W1 => decide
    | data d =>
      rcases d with ⟨a⟩
      cases a <;> decide

theorem encTy_toNat {t : Ty} (v : t.Interp) : (encTy v).toNat = v.toNat := by
  have := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (ty_width_le_64 t))
  simp [encTy, BitVec.zeroExtend, Nat.mod_eq_of_lt this]

theorem encTy_inj {t : Ty} {a b : t.Interp} (h : encTy a = encTy b) : a = b :=
  BitVec.eq_of_toNat_eq (by rw [← encTy_toNat a, ← encTy_toNat b, h])

@[simp] theorem decTy_encTy {t : Ty} (v : t.Interp) : decTy t (encTy v) = v :=
  BitVec.eq_of_toNat_eq (by simp [decTy, encTy_toNat, Nat.mod_eq_of_lt v.isLt])

theorem encTy_u32 (v : BitVec 32) : encTy (t := AluWidth.W32) v = encInt .W32 v := rfl

theorem encTy_u64 (v : BitVec 64) : encTy (t := AluWidth.W64) v = encInt .W64 v :=
  UInt64.toNat.inj (by simp [encTy_toNat, encInt_toNat])

theorem encTy_decTy_int_of_lt {w : AluWidth} {v : UInt64} (hv : w = .W32 → v.toNat < 2 ^ 32) :
    encTy (decTy w v) = v := by
  cases w <;> apply UInt64.toNat.inj <;> simp [encTy_toNat, decTy]
  exact hv rfl

theorem encTy_decTy_fp_of_lt {f : FloatFmt} {v : UInt64} (hv : f = .Fp32 → v.toNat < 2 ^ 32) :
    encTy (decTy f v) = v := by
  cases f <;> apply UInt64.toNat.inj <;> simp [encTy_toNat, decTy]
  exact hv rfl

theorem encTy_decTy_encInt (w : AluWidth) (v : BitVec w.bits) :
    encTy (decTy w (encInt w v)) = encInt w v :=
  encTy_decTy_int_of_lt (fun hw => by subst hw; rw [encInt_toNat]; exact v.isLt)

theorem encTy_encBool (b : Bool) : encTy (t := .bool) (BitVec.ofBool b) = encBool b := by
  cases b <;> decide

theorem encTy_bool_eq_zero (c : BitVec 1) : encTy (t := .bool) c = 0 ↔ c = 0#1 := by
  have := c.isLt
  constructor <;> intro h
  · exact BitVec.eq_of_toNat_eq (by
      have ht := encTy_toNat (t := .bool) c
      simp [h] at ht
      exact ht.symm)
  · subst h; decide

theorem encTy_and {t : Ty} (a b : t.Interp) : encTy a &&& encTy b = encTy (a &&& b) := by
  apply UInt64.toNat.inj; simp [encTy_toNat]

theorem encTy_or {t : Ty} (a b : t.Interp) : encTy a ||| encTy b = encTy (a ||| b) := by
  apply UInt64.toNat.inj; simp [encTy_toNat]

theorem encTy_xor {t : Ty} (a b : t.Interp) : encTy a ^^^ encTy b = encTy (a ^^^ b) := by
  apply UInt64.toNat.inj; simp [encTy_toNat]

inductive CompileVal : Ty → Type
  | slot {t : Ty} (s : Slot) : CompileVal t
  | roAddr (off : UInt32) : CompileVal .u64
  | rwAddr (off : UInt32) : CompileVal .u64

def slotVars (base : Nat) : (ts : List Ty) → vars CompileVal ts
  | [] => ()
  | _ :: ts => (.slot (UInt16.ofNat base), slotVars (base + 1) ts)

def ValRel (P : Boxed.Prog) (f : List UInt64) (depth : Nat) : ∀ t, CompileVal t → Ty.Interp t → Prop
  | _, .slot s, v => s.toNat < depth ∧ Boxed.frameGet f s = encTy v
  | _, .roAddr off, v => P.roBase + off.toUInt64 = encTy v
  | _, .rwAddr off, v => P.rwBase + off.toUInt64 = encTy v

def SlotsMatch (f : List UInt64) (base : Nat) : {ts : List Ty} → vars Ty.Interp ts → Prop
  | [], () => True
  | _ :: _, (v, vs) =>
    Boxed.frameGet f (UInt16.ofNat base) = encTy v ∧ SlotsMatch f (base + 1) vs

def fitsInt32 (x : BitVec 64) : Bool :=
  x == (x.truncate 32).signExtend 64

def fitsUInt32 {t : Ty} (x : t.Interp) : Bool :=
  decide (x.toNat < 2 ^ 32)

def fitsCmpImm (code : CmpCode) : (w : AluWidth) → BitVec w.bits → Option UInt32
  | .W32, c => some (UInt32.ofBitVec c)
  | .W64, c =>
    if code ≥ 6 then
      if fitsInt32 c then some (UInt32.ofBitVec (c.truncate 32)) else none
    else if fitsUInt32 (t := Ty.u64) c then some (UInt32.ofNat c.toNat)
    else none

def memWidthToLane : MemWidth → LaneWidth
  | .narrow .W8 => .W8
  | .narrow .W16 => .W16
  | .data (.alu .W32) => .W32
  | .data (.alu .W64) => .W64

def dataWidthToAlu : DataWidth → AluWidth
  | .alu w => w

def loadInstr (d sa : Slot) : MemWidth → Instr
  | .narrow .W8 => .hot (.lbu d sa 0)
  | .narrow .W16 => .hot (.lhu d sa 0)
  | .data (.alu .W32) => .hot (.lwu d sa 0)
  | .data (.alu .W64) => .hot (.ld d sa 0)

def storeInstr (sx sa : Slot) : MemWidth → Instr
  | .narrow .W8 => .hot (.sb sx sa 0)
  | .narrow .W16 => .hot (.sh sx sa 0)
  | .data (.alu .W32) => .hot (.sw sx sa 0)
  | .data (.alu .W64) => .hot (.sd sx sa 0)

def materializeArg (tmp : Nat) {t : Ty} (a : Arg CompileVal t) : Slot × List Instr × Nat :=
  match t, a with
  | _, .var (.slot s) => (s, [], tmp)
  | _, .var (.roAddr off) => (UInt16.ofNat tmp, [.slow (.roAddr (UInt16.ofNat tmp) off)], tmp + 1)
  | _, .var (.rwAddr off) => (UInt16.ofNat tmp, [.slow (.rwAddr (UInt16.ofNat tmp) off)], tmp + 1)
  | _, .imm c => (UInt16.ofNat tmp, [.hot (.movi (UInt16.ofNat tmp) (encTy c))], tmp + 1)

def emitCopyTo (dst : Nat) {t : Ty} (a : Arg CompileVal t) : List Instr :=
  match t, a with
  | _, .var (.slot s) => if s.toNat == dst then [] else [.hot (.mov (UInt16.ofNat dst) s)]
  | _, .var (.roAddr off) => [.slow (.roAddr (UInt16.ofNat dst) off)]
  | _, .var (.rwAddr off) => [.slow (.rwAddr (UInt16.ofNat dst) off)]
  | _, .imm c => [.hot (.movi (UInt16.ofNat dst) (encTy c))]

def copyArgsTo (dst : Nat) : {ts : List Ty} → vars (Arg CompileVal) ts → List Instr
  | [], () => []
  | _ :: _, (a, as) => emitCopyTo dst a ++ copyArgsTo (dst + 1) as

def movSlice (dst src : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => .hot (.mov (UInt16.ofNat dst) (UInt16.ofNat src)) :: movSlice (dst + 1) (src + 1) k

def emitUnMat (tmp : Nat) {t : Ty} (a : Arg CompileVal t) (f : Slot → Instr) :
    List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  (ca ++ [f sa], t1)

def emitBinMat (tmp : Nat) {t₁ t₂ : Ty} (a : Arg CompileVal t₁) (b : Arg CompileVal t₂)
    (f : Slot → Slot → Instr) : List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  let (sb, cb, t2) := materializeArg t1 b
  (ca ++ cb ++ [f sa sb], t2)

def emitTriMat (tmp : Nat) {t₁ t₂ t₃ : Ty} (a : Arg CompileVal t₁) (b : Arg CompileVal t₂)
    (c : Arg CompileVal t₃) (f : Slot → Slot → Slot → Instr) : List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  let (sb, cb, t2) := materializeArg t1 b
  let (sc, cc, t3) := materializeArg t2 c
  (ca ++ cb ++ cc ++ [f sa sb sc], t3)

def emitAddSub (isSub : Bool) (d : Slot) (tmp : Nat) (w : AluWidth)
    (a b : Arg CompileVal w) : List Instr × Nat :=
  match w, isSub, b with
  | .W32, false, .imm c => emitUnMat tmp a (fun sa => .hot (.addizw d sa (Int32.ofBitVec c)))
  | .W32, true, .imm c => emitUnMat tmp a (fun sa => .hot (.addizw d sa (Int32.ofBitVec (-c))))
  | .W64, false, .imm c =>
    if fitsInt32 c then
      emitUnMat tmp a (fun sa => .hot (.addi d sa (Int32.ofBitVec (c.truncate 32))))
    else emitBinMat tmp a (.imm c) (fun sa sb => .hot (.add d sa sb))
  | .W64, true, .imm c =>
    if fitsInt32 (-c) then
      emitUnMat tmp a (fun sa => .hot (.addi d sa (Int32.ofBitVec ((-c).truncate 32))))
    else emitBinMat tmp a (.imm c) (fun sa sb => .hot (.sub d sa sb))
  | .W32, false, _ => emitBinMat tmp a b (fun sa sb => .hot (.addzw d sa sb))
  | .W32, true, _ => emitBinMat tmp a b (fun sa sb => .hot (.subzw d sa sb))
  | .W64, false, _ => emitBinMat tmp a b (fun sa sb => .hot (.add d sa sb))
  | .W64, true, _ => emitBinMat tmp a b (fun sa sb => .hot (.sub d sa sb))

def emitBitImm (d : Slot) (tmp : Nat) {t : Ty} (opR : Slot → Slot → Slot → HotOp)
    (opI : Slot → Slot → UInt32 → HotOp) (a b : Arg CompileVal t) : List Instr × Nat :=
  match b with
  | .imm c =>
    if fitsUInt32 c then emitUnMat tmp a (fun sa => .hot (opI d sa (UInt32.ofNat c.toNat)))
    else emitBinMat tmp a b (fun sa sb => .hot (opR d sa sb))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (opR d sa sb))

def emitCmpInt (code : CmpCode) (d : Slot) (tmp : Nat) (w : AluWidth)
    (a b : Arg CompileVal w) : List Instr × Nat :=
  match b with
  | .imm c =>
    match fitsCmpImm code w c with
    | some im => emitUnMat tmp a (fun sa => .hot (.cmpi code d sa im w))
    | none => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb w))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb w))

def emitEqOp (code : CmpCode) (d : Slot) (tmp : Nat) {t : Ty}
    (a b : Arg CompileVal t) : List Instr × Nat :=
  match b with
  | .imm c =>
    if fitsUInt32 c then
      emitUnMat tmp a (fun sa => .hot (.cmpi code d sa (UInt32.ofNat c.toNat) .W64))
    else emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb .W64))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb .W64))

def emitShiftOp (d : Slot) (tmp : Nat) (w : AluWidth)
    (opImm : Slot → Slot → UInt8 → AluWidth → HotOp) (op32 op64 : Slot → Slot → Slot → HotOp)
    (a b : Arg CompileVal w) : List Instr × Nat :=
  match b with
  | .imm c => emitUnMat tmp a (fun sa => .hot (opImm d sa c.toNat.toUInt8 w))
  | _ =>
    emitBinMat tmp a b (fun sa sb =>
      .hot (match w with | .W32 => op32 d sa sb | .W64 => op64 d sa sb))

def emitOp (dst tmp : Nat) {as ts : List Ty} (op : Op as ts)
    (args : vars (Arg CompileVal) as) : List Instr × Nat :=
  let d := UInt16.ofNat dst
  let d1 := UInt16.ofNat (dst + 1)
  match op, args with
  | .const c, () => ([.hot (.movi d (encTy c))], max tmp (dst + 1))
  | @Op.add w, (a, b, ()) => emitAddSub false d tmp w a b
  | @Op.sub w, (a, b, ()) => emitAddSub true d tmp w a b
  | @Op.mul w, (a, b, ()) =>
    emitBinMat tmp a b (fun sa sb =>
      .hot (match w with | .W32 => .mulzw d sa sb | .W64 => .mul d sa sb))
  | @Op.neg w, (a, ()) =>
    match a with
    | .imm c => ([.hot (.movi d (encTy (t := w) (-c)))], max tmp (dst + 1))
    | _ =>
      emitBinMat tmp (Arg.imm (t := w) 0) a (fun z sa =>
        .hot (match w with | .W32 => .subzw d z sa | .W64 => .sub d z sa))
  | @Op.umulx w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .hot (.umulw d d1 sa sb w))
  | @Op.smulx w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.smulw d d1 sa sb w))
  | @Op.udiv w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 0))
  | @Op.urem w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 1))
  | @Op.sdiv w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 2))
  | @Op.srem w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 3))
  | @Op.shl w, (a, b, ()) => emitShiftOp d tmp w .slli .sllzw .sll a b
  | @Op.lshr w, (a, b, ()) => emitShiftOp d tmp w .srli .srlzw .srl a b
  | @Op.ashr w, (a, b, ()) => emitShiftOp d tmp w .srai .srazw .sra a b
  | @Op.rotl w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.rotl d sa sb w))
  | @Op.rotr w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.rotr d sa sb w))
  | .and, (a, b, ()) => emitBitImm d tmp .and .andi a b
  | .or, (a, b, ()) => emitBitImm d tmp .or .ori a b
  | .xor, (a, b, ()) => emitBitImm d tmp .xor .xori a b
  | @Op.fadd f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 0 f d sa sb))
  | @Op.fsub f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 1 f d sa sb))
  | @Op.fmul f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 2 f d sa sb))
  | @Op.fdiv f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 3 f d sa sb))
  | @Op.ffma f, (a, b, c, ()) => emitTriMat tmp a b c (fun sa sb sc => .fp (.fma f d sa sb sc))
  | @Op.fsqrt f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 0 f d sa))
  | @Op.fneg f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 1 f d sa))
  | @Op.fabs f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 2 f d sa))
  | .eq, (a, b, ()) => emitEqOp 0 d tmp a b
  | .ne, (a, b, ()) => emitEqOp 1 d tmp a b
  | @Op.ult w, (a, b, ()) => emitCmpInt 2 d tmp w a b
  | @Op.ule w, (a, b, ()) => emitCmpInt 3 d tmp w a b
  | @Op.ugt w, (a, b, ()) => emitCmpInt 4 d tmp w a b
  | @Op.uge w, (a, b, ()) => emitCmpInt 5 d tmp w a b
  | @Op.slt w, (a, b, ()) => emitCmpInt 6 d tmp w a b
  | @Op.sle w, (a, b, ()) => emitCmpInt 7 d tmp w a b
  | @Op.sgt w, (a, b, ()) => emitCmpInt 8 d tmp w a b
  | @Op.sge w, (a, b, ()) => emitCmpInt 9 d tmp w a b
  | @Op.feq f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .eq f d sa sb))
  | @Op.fne f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .ne f d sa sb))
  | @Op.funo f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .uno f d sa sb))
  | @Op.flt f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .lt f d sa sb))
  | @Op.fle f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .le f d sa sb))
  | @Op.fgt f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .gt f d sa sb))
  | @Op.fge f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .ge f d sa sb))
  | .exts, (a, ()) => emitUnMat tmp a (fun sa => .fp (.cvt .Fp32 .Fp64 d sa))
  | .truncd, (a, ()) => emitUnMat tmp a (fun sa => .fp (.cvt .Fp64 .Fp32 d sa))
  | .sext, (a, ()) => emitUnMat tmp a (fun sa => .hot (.extNarrow d sa .W64 .W32 true))
  | .zext, (a, ()) => (emitCopyTo dst a, max tmp (dst + 1))
  | .trunc, (a, ()) => emitUnMat tmp a (fun sa => .hot (.andi d sa 0xffffffff))
  | @Op.ftosi f w, (a, ()) => emitUnMat tmp a (fun sa => .fp (.fptosi f w d sa))
  | @Op.ftoui f w, (a, ()) => emitUnMat tmp a (fun sa => .fp (.fptoui f w d sa))
  | @Op.sitof w f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.sitofp w f d sa))
  | @Op.uitof w f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.uitofp w f d sa))
  | .copy, (a, ()) => (emitCopyTo dst a, max tmp (dst + 1))
  | .select, (c, a, b, ()) => emitTriMat tmp c a b (fun sc sa sb => .hot (.select d sc sa sb))
  | @Op.clz w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 0))
  | @Op.ctz w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 1))
  | @Op.popcnt w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 2))
  | @Op.addc w, (a, b, c, ()) => emitTriMat tmp a b c (fun sa sb sc => .hot (.addc d d1 sa sb sc w))
  | @Op.subb w, (a, b, c, ()) => emitTriMat tmp a b c (fun sa sb sc => .hot (.subb d d1 sa sb sc w))

def emitMemOp (dst tmp : Nat) {as ts : List Ty} (op : MemOp as ts)
    (args : vars (Arg CompileVal) as) : List Instr × Nat :=
  let d := UInt16.ofNat dst
  match op, args with
  | .load _ mW dstW ext, (a, ()) =>
    let (sa, ca, t1) := materializeArg tmp a
    let extIns :=
      if ext == .zext && decide (mW.bytes ≤ dstW.bytes) then []
      else [.hot (.extNarrow d d (dataWidthToAlu dstW) (memWidthToLane mW) (ext == .sext))]
    (ca ++ [loadInstr d sa mW] ++ extIns, max (dst + 1) t1)
  | .store _ mW _, (a, x, ()) => emitBinMat tmp a x (fun sa sx => storeInstr sx sa mW)
  | .prefetch _ _, (_, ()) => ([], max tmp dst)

theorem materializeArg_ge (tmp : Nat) {t : Ty} (a : Arg CompileVal t) :
    tmp ≤ (materializeArg tmp a).2.2 := by
  cases a with
  | imm _ => simp [materializeArg]
  | var v => cases v <;> simp [materializeArg]

theorem emitBinMat_ge (tmp : Nat) {t₁ t₂ : Ty} (a : Arg CompileVal t₁)
    (b : Arg CompileVal t₂) (f : Slot → Slot → Instr) : tmp ≤ (emitBinMat tmp a b f).2 :=
  Nat.le_trans (materializeArg_ge tmp a) (materializeArg_ge _ b)

theorem emitTriMat_ge (tmp : Nat) {t₁ t₂ t₃ : Ty} (a : Arg CompileVal t₁)
    (b : Arg CompileVal t₂) (c : Arg CompileVal t₃) (f : Slot → Slot → Slot → Instr) :
    tmp ≤ (emitTriMat tmp a b c f).2 :=
  Nat.le_trans (emitBinMat_ge tmp a b (fun _ _ => .slow .trap)) (materializeArg_ge _ c)

structure OpPost (s s' : Boxed.State) (pcDelta depth : Nat) (m' : Mem 64) : Prop where
  pcEq       : s'.pc.toNat = s.pc.toNat + pcDelta
  frameLen   : s'.frame.length = s.frame.length
  frameBelow : ∀ i : Slot, i.toNat < depth → Boxed.frameGet s'.frame i = Boxed.frameGet s.frame i
  romemEq    : s'.romem = s.romem
  memEq      : s'.m = m'
  stkEq      : s'.stk = s.stk
  retCountEq : s'.retCount = s.retCount
  spEq       : s'.sp = s.sp
  spLoEq     : s'.spLo = s.spLo
  spInitEq   : s'.spInit = s.spInit
  slabsEq    : s'.slabs = s.slabs

theorem OpPost.refl (s : Boxed.State) (d : Nat) : OpPost s s 0 d s.m :=
  ⟨by omega, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem OpPost.trans {s₀ s₁ s₂ : Boxed.State} {k₁ k₂ d : Nat} {m₁ m₂ : Mem 64}
    (h₁ : OpPost s₀ s₁ k₁ d m₁) (h₂ : OpPost s₁ s₂ k₂ d m₂) : OpPost s₀ s₂ (k₁ + k₂) d m₂ :=
  ⟨by rw [h₂.pcEq, h₁.pcEq, Nat.add_assoc], h₂.frameLen.trans h₁.frameLen,
   fun i hi => (h₂.frameBelow i hi).trans (h₁.frameBelow i hi),
   h₂.romemEq.trans h₁.romemEq, h₂.memEq, h₂.stkEq.trans h₁.stkEq,
   h₂.retCountEq.trans h₁.retCountEq, h₂.spEq.trans h₁.spEq, h₂.spLoEq.trans h₁.spLoEq,
   h₂.spInitEq.trans h₁.spInitEq, h₂.slabsEq.trans h₁.slabsEq⟩

theorem OpPost.weaken {s s' : Boxed.State} {k d₁ d₂ : Nat} {m' : Mem 64}
    (h : OpPost s s' k d₂ m') (hle : d₁ ≤ d₂) : OpPost s s' k d₁ m' :=
  { h with frameBelow := fun i hi => h.frameBelow i (Nat.lt_of_lt_of_le hi hle) }

theorem u16_ofNat_toNat {n : Nat} (h : n < 65536) : (UInt16.ofNat n).toNat = n := by
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u16_ofNat_ne {a b : Nat} (ha : a < 65536) (hb : b < 65536) (hne : a ≠ b) :
    UInt16.ofNat a ≠ UInt16.ofNat b := fun h =>
  hne (by have := congrArg UInt16.toNat h; rwa [u16_ofNat_toNat ha, u16_ofNat_toNat hb] at this)

private theorem ev_step1 {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {d : Slot} {v : UInt64}
    {depth : Nat} (hsz : P.code.size < 2 ^ 32) (hslice : CodeSliceAt P.code s.pc.toNat [ins])
    (hd : depth ≤ d.toNat)
    (hi : Boxed.instrWp P s ins
      (· = { s with pc := s.pc + 1, frame := Boxed.frameSet s.frame d v })) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' 1 depth s.m ∧ s'.frame = Boxed.frameSet s.frame d v) s := by
  have hpc : s.pc.toNat < P.code.size := by have := hslice.bound; simp at this; omega
  refine .step (by rw [Boxed.stepWp, codeSliceAt_singleton_get? hslice]; exact hi) ?_
  rintro _ rfl
  exact .done ⟨⟨Boxed.pc_add_one_toNat_u32 hpc hsz, Boxed.frameSet_length ..,
    fun _ hj => Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem ev_step1_dst {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {dst depth : Nat}
    {v : UInt64} (hsz : P.code.size < 2 ^ 32) (hslice : CodeSliceAt P.code s.pc.toNat [ins])
    (hdd : depth ≤ dst) (hdst : dst < s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hi : Boxed.instrWp P s ins
      (· = { s with pc := s.pc + 1, frame := Boxed.frameSet s.frame (UInt16.ofNat dst) v })) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' 1 depth s.m ∧ Boxed.frameGet s'.frame (UInt16.ofNat dst) = v) s := by
  have hu := u16_ofNat_toNat (n := dst) (by omega)
  refine (ev_step1 (depth := depth) hsz hslice (by omega) hi).mono (fun s' ⟨hp, hf⟩ => ?_)
  exact ⟨hp, by rw [hf, Boxed.frameGet_frameSet_same _ _ _ (by omega)]⟩

private theorem ev_step2_dst {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {dst depth : Nat}
    {v0 v1 : UInt64} (hsz : P.code.size < 2 ^ 32) (hslice : CodeSliceAt P.code s.pc.toNat [ins])
    (hdd : depth ≤ dst) (hdst : dst + 2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hi : Boxed.instrWp P s ins (· = { s with
      pc := s.pc + 1
      frame := Boxed.frameSet (Boxed.frameSet s.frame (UInt16.ofNat dst) v0)
        (UInt16.ofNat (dst + 1)) v1 })) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' 1 depth s.m ∧
      Boxed.frameGet s'.frame (UInt16.ofNat dst) = v0 ∧
      Boxed.frameGet s'.frame (UInt16.ofNat (dst + 1)) = v1) s := by
  have hu0 := u16_ofNat_toNat (n := dst) (by omega)
  have hu1 := u16_ofNat_toNat (n := dst + 1) (by omega)
  have hpc : s.pc.toNat < P.code.size := by have := hslice.bound; simp at this; omega
  refine .step (by rw [Boxed.stepWp, codeSliceAt_singleton_get? hslice]; exact hi) ?_
  rintro _ rfl
  refine .done ⟨⟨Boxed.pc_add_one_toNat_u32 hpc hsz, by simp, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro _ hj
    rw [Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega),
      Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega)]
  · rw [Boxed.frameGet_frameSet_ne _ _ _ _ (u16_ofNat_ne (by omega) (by omega) (by omega)),
      Boxed.frameGet_frameSet_same _ _ _ (by omega)]
  · rw [Boxed.frameGet_frameSet_same _ _ _ (by simp; omega)]

theorem materializeArg_sound {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t : Ty}
    {a : Arg CompileVal t} {v : Arg Ty.Interp t}
    (hsz : P.code.size < 2 ^ 32) (hdt : depth ≤ tmp)
    (hms : (materializeArg tmp a).2.2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (materializeArg tmp a).2.1)
    (hrel : Arg.Forall₂ (ValRel P s.frame depth) t a v) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (materializeArg tmp a).2.1.length tmp s.m ∧
      (materializeArg tmp a).1.toNat < (materializeArg tmp a).2.2 ∧
      Boxed.frameGet s'.frame (materializeArg tmp a).1 = encTy v.eval) s := by
  cases hrel with
  | imm c =>
    have hu := u16_ofNat_toNat (n := tmp) (by simp [materializeArg] at hms; omega)
    refine (ev_step1_dst (depth := tmp) hsz hslice (Nat.le_refl _)
      (by simp [materializeArg] at hms; omega) hfl rfl).mono ?_
    rintro s' ⟨hp, hg⟩; exact ⟨hp, by simp [materializeArg]; omega, hg⟩
  | var hr =>
    rename_i cv val
    cases cv with
    | slot sl =>
      exact .done ⟨OpPost.refl s tmp, Nat.lt_of_lt_of_le hr.1 hdt, hr.2⟩
    | roAddr off =>
      have hu := u16_ofNat_toNat (n := tmp) (by simp [materializeArg] at hms; omega)
      refine (ev_step1_dst (depth := tmp) hsz hslice (Nat.le_refl _)
        (by simp [materializeArg] at hms; omega) hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, by simp [materializeArg]; omega, hg.trans hr⟩
    | rwAddr off =>
      have hu := u16_ofNat_toNat (n := tmp) (by simp [materializeArg] at hms; omega)
      refine (ev_step1_dst (depth := tmp) hsz hslice (Nat.le_refl _)
        (by simp [materializeArg] at hms; omega) hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, by simp [materializeArg]; omega, hg.trans hr⟩

theorem emitCopyTo_sound {P : Boxed.Prog} {s : Boxed.State} {depth dst : Nat} {t : Ty}
    {a : Arg CompileVal t} {v : Arg Ty.Interp t}
    (hsz : P.code.size < 2 ^ 32)
    (hdst : dst < s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitCopyTo dst a))
    (hrel : Arg.Forall₂ (ValRel P s.frame depth) t a v) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitCopyTo dst a).length dst s.m ∧
      Boxed.frameGet s'.frame (UInt16.ofNat dst) = encTy v.eval) s := by
  cases hrel with
  | imm c => exact ev_step1_dst hsz hslice (Nat.le_refl _) hdst hfl rfl
  | var hr =>
    rename_i cv val
    cases cv with
    | slot sl =>
      simp only [emitCopyTo] at hslice ⊢
      by_cases heq : (sl.toNat == dst) = true <;>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
      · have : UInt16.ofNat dst = sl := UInt16.toNat.inj (by
          rw [u16_ofNat_toNat (by omega), eq_of_beq heq])
        exact .done ⟨OpPost.refl s dst, this ▸ hr.2⟩
      · refine (ev_step1_dst hsz hslice (Nat.le_refl _) hdst hfl rfl).mono ?_
        rintro s' ⟨hp, hg⟩; exact ⟨hp, hg.trans hr.2⟩
    | roAddr off =>
      refine (ev_step1_dst hsz hslice (Nat.le_refl _) hdst hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, hg.trans hr⟩
    | rwAddr off =>
      refine (ev_step1_dst hsz hslice (Nat.le_refl _) hdst hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, hg.trans hr⟩

private theorem argsForall_frameBelow {P : Boxed.Prog} {f₁ f₂ : List UInt64} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (hfb : ∀ i : Slot, i.toNat < d₁ → Boxed.frameGet f₂ i = Boxed.frameGet f₁ i) :
    ∀ {ts : List Ty} {args : vars (Arg CompileVal) ts} {vs : vars (Arg Ty.Interp) ts},
      Args.Forall₂ (ValRel P f₁ d₁) ts args vs → Args.Forall₂ (ValRel P f₂ d₂) ts args vs
  | [], (), (), _ => trivial
  | _ :: _, (a, _), (v, _), ⟨h1, h2⟩ => ⟨by
      cases h1 with
      | imm c => exact .imm c
      | var hr =>
        rename_i cv _
        cases cv with
        | slot sl => exact .var ⟨Nat.lt_of_lt_of_le hr.1 hle, (hfb sl hr.1).trans hr.2⟩
        | roAddr _ => exact .var hr
        | rwAddr _ => exact .var hr,
      argsForall_frameBelow hle hfb h2⟩

theorem copyArgsTo_sound {P : Boxed.Prog} {s : Boxed.State} {depth dst : Nat} {ts : List Ty}
    {args : vars (Arg CompileVal) ts} {vs : vars (Arg Ty.Interp) ts}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst)
    (hms : dst + ts.length ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (copyArgsTo dst args))
    (hrel : Args.Forall₂ (ValRel P s.frame depth) ts args vs) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (copyArgsTo dst args).length depth s.m ∧
      SlotsMatch s'.frame dst (evalArgs vs)) s := by
  induction ts generalizing s dst depth with
  | nil =>
    rcases args with ⟨⟩; rcases vs with ⟨⟩
    exact .done ⟨OpPost.refl s depth, trivial⟩
  | cons t ts ih =>
    rcases args with ⟨a, rest⟩; rcases vs with ⟨v, vrest⟩
    simp only [copyArgsTo, List.length_append] at hslice ⊢
    refine (emitCopyTo_sound hsz (by simp at hms; omega) hfl
      (codeSliceAt_append_left hslice) hrel.1).trans ?_
    rintro s1 ⟨hp1, hg1⟩
    have hrel' := argsForall_frameBelow (d₂ := dst + 1) (by omega)
      (hp1.weaken hdd).frameBelow hrel.2
    refine (ih (s := s1) (depth := dst + 1) (dst := dst + 1) (Nat.le_refl _)
      (by rw [hp1.frameLen]; simp at hms; omega) (by rw [hp1.frameLen]; exact hfl)
      (by rw [hp1.pcEq]; exact codeSliceAt_append_right hslice) hrel').mono ?_
    rintro s2 ⟨hp2, hsm⟩
    have hkeep : Boxed.frameGet s2.frame (UInt16.ofNat dst) = encTy v.eval := by
      rw [hp2.frameBelow _ (by rw [u16_ofNat_toNat (by simp at hms; omega)]; omega)]
      exact hg1
    exact ⟨(hp1.weaken hdd).trans (hp1.memEq ▸ hp2.weaken (by omega)), hkeep, hsm⟩

private theorem slotsMatch_frameSet_lt {f : List UInt64} {d : Slot} {v : UInt64} :
    ∀ {ts : List Ty} {base : Nat} {vs : vars Ty.Interp ts},
      d.toNat < base → base + ts.length ≤ 65536 → SlotsMatch f base vs →
      SlotsMatch (Boxed.frameSet f d v) base vs
  | [], _, (), _, _, _ => trivial
  | _ :: _, base, (_, _), hlt, hle, ⟨h1, h2⟩ =>
    ⟨by rw [Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by
          have := congrArg UInt16.toNat h
          rw [u16_ofNat_toNat (by simp at hle; omega)] at this; omega)]; exact h1,
     slotsMatch_frameSet_lt (by omega) (by simp at hle; omega) h2⟩

theorem movSlice_sound {P : Boxed.Prog} {s : Boxed.State} {dst src : Nat} {ts : List Ty}
    {vs : vars Ty.Interp ts} (hsz : P.code.size < 2 ^ 32)
    (hdisj : dst + ts.length ≤ src) (hms : src + ts.length ≤ s.frame.length)
    (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (movSlice dst src ts.length))
    (hsm : SlotsMatch s.frame src vs) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' ts.length dst s.m ∧ SlotsMatch s'.frame dst vs) s := by
  induction ts generalizing s dst src with
  | nil =>
    rcases vs with ⟨⟩; exact .done ⟨OpPost.refl s dst, trivial⟩
  | cons t ts ih =>
    rcases vs with ⟨v, vrest⟩
    simp only [List.length_cons, movSlice] at hdisj hms hslice ⊢
    have hu := u16_ofNat_toNat (n := dst) (by omega)
    have hsl1 : CodeSliceAt P.code s.pc.toNat
        [.hot (.mov (UInt16.ofNat dst) (UInt16.ofNat src))] :=
      codeSliceAt_append_left (xs := [_]) (ys := movSlice (dst + 1) (src + 1) ts.length) hslice
    refine (ev_step1 (depth := dst) hsz hsl1 (by omega) rfl).trans ?_
    rintro s1 ⟨hp1, hf1⟩
    have hsm' : SlotsMatch s1.frame (src + 1) vrest := by
      rw [hf1]; exact slotsMatch_frameSet_lt (by omega) (by omega) hsm.2
    have hsl2 : CodeSliceAt P.code s1.pc.toNat (movSlice (dst + 1) (src + 1) ts.length) := by
      rw [hp1.pcEq]; exact codeSliceAt_append_right (xs := [_]) hslice
    refine (ih (s := s1) (dst := dst + 1) (src := src + 1) (by omega)
      (by rw [hp1.frameLen]; omega) (by rw [hp1.frameLen]; exact hfl) hsl2 hsm').mono ?_
    rintro s2 ⟨hp2, hsm2⟩
    have hkeep : Boxed.frameGet s2.frame (UInt16.ofNat dst) = encTy v := by
      rw [hp2.frameBelow _ (by omega), hf1, Boxed.frameGet_frameSet_same _ _ _ (by omega), hsm.1]
    exact ⟨by simpa [Nat.add_comm] using hp1.trans (hp1.memEq ▸ hp2.weaken (by omega)), hkeep, hsm2⟩

theorem encVars_length : ∀ {ts : List Ty} (vs : vars Ty.Interp ts), (encVars vs).length = ts.length
  | [], () => rfl
  | _ :: _, (_, vs) => congrArg Nat.succ (encVars_length vs)

theorem movSlice_length (dst src k : Nat) : (movSlice dst src k).length = k := by
  induction k generalizing dst src with
  | zero => rfl
  | succ _ ih => simp [movSlice, ih]

theorem varsRel_slotVars {P : Boxed.Prog} {f : List UInt64} {base depth : Nat} {ts : List Ty}
    {vs : vars Ty.Interp ts} (hbd : base + ts.length ≤ depth) (hb64 : base + ts.length ≤ 65536)
    (hsm : SlotsMatch f base vs) : Vars.Forall₂ (ValRel P f depth) ts (slotVars base ts) vs := by
  induction ts generalizing base with
  | nil => rcases vs with ⟨⟩; trivial
  | cons _ _ ih =>
    rcases vs with ⟨_, _⟩
    simp only [List.length_cons] at hbd hb64
    exact ⟨⟨by rw [u16_ofNat_toNat (by omega)]; omega, hsm.1⟩, ih (by omega) (by omega) hsm.2⟩

theorem readSlice_of_slotsMatch {f : List UInt64} {base : Nat} {ts : List Ty}
    {vs : vars Ty.Interp ts} (hb : base + ts.length ≤ 65536) (hsm : SlotsMatch f base vs) :
    Boxed.readSlice f base ts.length = encVars vs := by
  induction ts generalizing base with
  | nil => rcases vs with ⟨⟩; rfl
  | cons _ _ ih =>
    rcases vs with ⟨_, _⟩
    simp only [List.length_cons] at hb
    simp only [List.length_cons, Boxed.readSlice, encVars, List.cons.injEq]
    have h1 := hsm.1
    rw [Boxed.frameGet, u16_ofNat_toNat (by omega)] at h1
    exact ⟨h1, ih (by omega) hsm.2⟩

theorem slotsMatch_append {args tail : List UInt64} {ts : List Ty} {vs : vars Ty.Interp ts}
    (heq : args = encVars vs) (hb : ts.length ≤ 65536) : SlotsMatch (args ++ tail) 0 vs := by
  have go : ∀ (pre : List UInt64) {l : List Ty} (xs : vars Ty.Interp l),
      pre.length + l.length ≤ 65536 → SlotsMatch (pre ++ encVars xs ++ tail) pre.length xs := by
    intro pre l
    induction l generalizing pre with
    | nil => intro xs _; rcases xs with ⟨⟩; trivial
    | cons _ _ ih =>
      intro ⟨v, rest⟩ hle
      simp only [List.length_cons] at hle
      constructor
      · rw [Boxed.frameGet, u16_ofNat_toNat (by omega), List.getD_eq_getElem?_getD,
          List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp [encVars]
      · have h := ih (pre ++ [encTy v]) rest (by simp; omega)
        simpa [List.append_assoc, encVars] using h
  subst heq
  simpa using go [] vs (by simpa using hb)

theorem slotsMatch_writeSlice {f : List UInt64} {base : Nat} {ts : List Ty}
    {vs : vars Ty.Interp ts} (hbd : base + ts.length ≤ f.length) (hfl : f.length ≤ 65536) :
    SlotsMatch (Boxed.writeSlice f base (encVars vs)) base vs := by
  induction ts generalizing f base with
  | nil => rcases vs with ⟨⟩; trivial
  | cons _ _ ih =>
    rcases vs with ⟨v, rest⟩
    simp only [List.length_cons] at hbd
    constructor
    · rw [Boxed.frameGet_writeSlice_in _ _ _ _ (by rw [u16_ofNat_toNat (by omega)]; omega)
        (by rw [u16_ofNat_toNat (by omega), encVars_length]; simp)
        (by rw [encVars_length]; simp; omega)]
      simp [u16_ofNat_toNat (by omega : base < 65536), encVars]
    · simpa [Boxed.writeSlice, encVars] using
        ih (f := f.set base (encTy v)) (base := base + 1) (by simp; omega) (by simp; omega)

private theorem argForall_frameBelow {P : Boxed.Prog} {f₁ f₂ : List UInt64} {d₁ d₂ : Nat} {t : Ty}
    {a : Arg CompileVal t} {v : Arg Ty.Interp t}
    (hle : d₁ ≤ d₂) (hfb : ∀ i : Slot, i.toNat < d₁ → Boxed.frameGet f₂ i = Boxed.frameGet f₁ i)
    (h : Arg.Forall₂ (ValRel P f₁ d₁) t a v) : Arg.Forall₂ (ValRel P f₂ d₂) t a v :=
  (argsForall_frameBelow hle hfb (ts := [t]) (args := (a, ())) (vs := (v, ())) ⟨h, trivial⟩).1

private theorem runMat2 {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ : Ty}
    {a : Arg CompileVal t₁} {b : Arg CompileVal t₂}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂}
    (hsz : P.code.size < 2 ^ 32) (hdt : depth ≤ tmp)
    (hms : (materializeArg (materializeArg tmp a).2.2 b).2.2 ≤ s.frame.length)
    (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat
      ((materializeArg tmp a).2.1 ++ (materializeArg (materializeArg tmp a).2.2 b).2.1))
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb) :
    Eventually (Boxed.stepWp P) (fun s' =>
      let r1 := materializeArg tmp a
      let r2 := materializeArg r1.2.2 b
      OpPost s s' (r1.2.1.length + r2.2.1.length) depth s.m ∧
      r1.1.toNat < r2.2.2 ∧ r2.1.toNat < r2.2.2 ∧
      Boxed.frameGet s'.frame r1.1 = encTy va.eval ∧
      Boxed.frameGet s'.frame r2.1 = encTy vb.eval) s := by
  have ht1 := materializeArg_ge tmp a
  have ht2 := materializeArg_ge (materializeArg tmp a).2.2 b
  refine (materializeArg_sound hsz hdt (Nat.le_trans ht2 hms) hfl
    (codeSliceAt_append_left hslice) ha).trans ?_
  rintro s1 ⟨hp1, hsa, hga⟩
  have hb1 := argForall_frameBelow (Nat.le_trans hdt ht1)
    (fun i hi => hp1.frameBelow i (by omega)) hb
  refine (materializeArg_sound hsz (Nat.le_refl _) (by rw [hp1.frameLen]; exact hms)
    (by rw [hp1.frameLen]; exact hfl)
    (by rw [hp1.pcEq]; exact codeSliceAt_append_right hslice) hb1).mono ?_
  rintro s2 ⟨hp2, hsb, hgb⟩
  exact ⟨(hp1.weaken hdt).trans (hp1.memEq ▸ hp2.weaken (by omega)),
    Nat.lt_of_lt_of_le hsa ht2, hsb, (hp2.frameBelow _ hsa).trans hga, hgb⟩

private theorem runBin {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ : Ty}
    {a : Arg CompileVal t₁} {b : Arg CompileVal t₂}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂} {f : Slot → Slot → Instr}
    (hsz : P.code.size < 2 ^ 32) (hdt : depth ≤ tmp)
    (hms : (emitBinMat tmp a b f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBinMat tmp a b f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' ((materializeArg tmp a).2.1.length +
        (materializeArg (materializeArg tmp a).2.2 b).2.1.length) depth s.m ∧
      Boxed.frameGet s'.frame (materializeArg tmp a).1 = encTy va.eval ∧
      Boxed.frameGet s'.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval ∧
      CodeSliceAt P.code s'.pc.toNat
        [f (materializeArg tmp a).1 (materializeArg (materializeArg tmp a).2.2 b).1]) s := by
  simp only [emitBinMat] at hms hslice
  refine (runMat2 hsz hdt hms hfl (codeSliceAt_append_left hslice) ha hb).mono ?_
  rintro s2 ⟨hp2, _, _, hga, hgb⟩
  refine ⟨hp2, hga, hgb, ?_⟩
  rw [hp2.pcEq]
  simpa [List.length_append] using codeSliceAt_append_right hslice

private theorem runUn1 {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {t tR : Ty}
    {a : Arg CompileVal t} {va : Arg Ty.Interp t} {f : Slot → Instr} {vR : UInt64} {r : tR.Interp}
    {Q : vars Ty.Interp [tR] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + 1 ≤ tmp)
    (hms : (emitUnMat tmp a f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitUnMat tmp a f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hi : ∀ s1 : Boxed.State, Boxed.frameGet s1.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.instrWp P s1 (f (materializeArg tmp a).1)
        (· = { s1 with pc := s1.pc + 1, frame := Boxed.frameSet s1.frame (UInt16.ofNat dst) vR }))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitUnMat tmp a f).1.length depth s.m ∧
      ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s := by
  simp only [emitUnMat, List.length_append, List.length_singleton] at hms hslice ⊢
  refine (materializeArg_sound hsz (by omega) hms hfl (codeSliceAt_append_left hslice) ha).trans ?_
  rintro s1 ⟨hp1, _, hga⟩
  have hsl : CodeSliceAt P.code s1.pc.toNat [f (materializeArg tmp a).1] := by
    rw [hp1.pcEq]; exact codeSliceAt_append_right hslice
  have htmp : tmp ≤ s.frame.length := Nat.le_trans (materializeArg_ge tmp a) hms
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp1.frameLen]; omega)
    (by rw [hp1.frameLen]; exact hfl) (hi s1 hga)).mono ?_
  rintro s2 ⟨hp2, hg2⟩
  exact ⟨(hp1.weaken (by omega)).trans (hp1.memEq ▸ hp2),
    (r, ()), ⟨hg2.trans henc.symm, trivial⟩, hq⟩

private theorem runBin1 {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {t₁ t₂ tR : Ty}
    {a : Arg CompileVal t₁} {b : Arg CompileVal t₂}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂} {f : Slot → Slot → Instr}
    {vR : UInt64} {r : tR.Interp} {Q : vars Ty.Interp [tR] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + 1 ≤ tmp)
    (hms : (emitBinMat tmp a b f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBinMat tmp a b f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hi : ∀ s2 : Boxed.State, Boxed.frameGet s2.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s2.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.instrWp P s2
        (f (materializeArg tmp a).1 (materializeArg (materializeArg tmp a).2.2 b).1)
        (· = { s2 with pc := s2.pc + 1, frame := Boxed.frameSet s2.frame (UInt16.ofNat dst) vR }))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitBinMat tmp a b f).1.length depth s.m ∧
      ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s := by
  have ht := emitBinMat_ge tmp a b f
  refine (runBin hsz (by omega) hms hfl hslice ha hb).trans ?_
  rintro s2 ⟨hp2, hga, hgb, hsl⟩
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp2.frameLen]; omega) (by rw [hp2.frameLen]; exact hfl) (hi s2 hga hgb)).mono ?_
  rintro s3 ⟨hp3, hg3⟩
  exact ⟨by simpa [emitBinMat, List.length_append, Nat.add_assoc] using hp2.trans (hp2.memEq ▸ hp3),
    (r, ()), ⟨hg3.trans henc.symm, trivial⟩, hq⟩

private theorem runBin2 {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
    {t₁ t₂ t0 t1 : Ty} {a : Arg CompileVal t₁} {b : Arg CompileVal t₂}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂} {f : Slot → Slot → Instr}
    {v0 v1 : UInt64} {r0 : t0.Interp} {r1 : t1.Interp} {Q : vars Ty.Interp [t0, t1] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + 2 ≤ tmp)
    (hms : (emitBinMat tmp a b f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBinMat tmp a b f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hi : ∀ s2 : Boxed.State, Boxed.frameGet s2.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s2.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.instrWp P s2
        (f (materializeArg tmp a).1 (materializeArg (materializeArg tmp a).2.2 b).1)
        (· = { s2 with
          pc := s2.pc + 1
          frame := Boxed.frameSet (Boxed.frameSet s2.frame (UInt16.ofNat dst) v0)
            (UInt16.ofNat (dst + 1)) v1 }))
    (he0 : encTy r0 = v0) (he1 : encTy r1 = v1) (hq : Q (r0, r1, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitBinMat tmp a b f).1.length depth s.m ∧
      ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s := by
  have ht := emitBinMat_ge tmp a b f
  refine (runBin hsz (by omega) hms hfl hslice ha hb).trans ?_
  rintro s2 ⟨hp2, hga, hgb, hsl⟩
  refine (ev_step2_dst (depth := depth) hsz hsl hdd
    (by rw [hp2.frameLen]; omega) (by rw [hp2.frameLen]; exact hfl) (hi s2 hga hgb)).mono ?_
  rintro s3 ⟨hp3, hg0, hg1⟩
  exact ⟨by simpa [emitBinMat, List.length_append, Nat.add_assoc] using hp2.trans (hp2.memEq ▸ hp3),
    (r0, r1, ()), ⟨hg0.trans he0.symm, hg1.trans he1.symm, trivial⟩, hq⟩

private theorem runTri {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ t₃ : Ty}
    {a : Arg CompileVal t₁} {b : Arg CompileVal t₂} {c : Arg CompileVal t₃}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂} {vc : Arg Ty.Interp t₃}
    {f : Slot → Slot → Slot → Instr}
    (hsz : P.code.size < 2 ^ 32) (hdt : depth ≤ tmp)
    (hms : (emitTriMat tmp a b c f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitTriMat tmp a b c f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hc : Arg.Forall₂ (ValRel P s.frame depth) t₃ c vc) :
    Eventually (Boxed.stepWp P) (fun s' =>
      let r1 := materializeArg tmp a
      let r2 := materializeArg r1.2.2 b
      let r3 := materializeArg r2.2.2 c
      OpPost s s' (r1.2.1.length + r2.2.1.length + r3.2.1.length) depth s.m ∧
      Boxed.frameGet s'.frame r1.1 = encTy va.eval ∧
      Boxed.frameGet s'.frame r2.1 = encTy vb.eval ∧
      Boxed.frameGet s'.frame r3.1 = encTy vc.eval ∧
      CodeSliceAt P.code s'.pc.toNat [f r1.1 r2.1 r3.1]) s := by
  simp only [emitTriMat] at hms hslice
  have ht1 := materializeArg_ge tmp a
  have ht2 := materializeArg_ge (materializeArg tmp a).2.2 b
  have ht3 := materializeArg_ge (materializeArg (materializeArg tmp a).2.2 b).2.2 c
  refine (runMat2 hsz hdt (Nat.le_trans ht3 hms) hfl
    (codeSliceAt_append_left (codeSliceAt_append_left hslice)) ha hb).trans ?_
  rintro s2 ⟨hp2, hsa, hsb, hga, hgb⟩
  have hc2 := argForall_frameBelow (Nat.le_trans hdt (Nat.le_trans ht1 ht2))
    (fun i hi => hp2.frameBelow i hi) hc
  have hslC : CodeSliceAt P.code s2.pc.toNat
      (materializeArg (materializeArg (materializeArg tmp a).2.2 b).2.2 c).2.1 := by
    rw [hp2.pcEq]
    simpa [List.length_append] using codeSliceAt_append_right (codeSliceAt_append_left hslice)
  refine (materializeArg_sound hsz (Nat.le_refl _) (by rw [hp2.frameLen]; exact hms)
    (by rw [hp2.frameLen]; exact hfl) hslC hc2).mono ?_
  rintro s3 ⟨hp3, _, hgc⟩
  refine ⟨hp2.trans (hp2.memEq ▸ hp3.weaken (Nat.le_trans hdt (Nat.le_trans ht1 ht2))),
    (hp3.frameBelow _ hsa).trans hga, (hp3.frameBelow _ hsb).trans hgb, hgc, ?_⟩
  rw [hp3.pcEq, hp2.pcEq]
  simpa [List.length_append, Nat.add_assoc] using codeSliceAt_append_right hslice

private theorem runTri1 {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
    {t₁ t₂ t₃ tR : Ty} {a : Arg CompileVal t₁} {b : Arg CompileVal t₂} {c : Arg CompileVal t₃}
    {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂} {vc : Arg Ty.Interp t₃}
    {f : Slot → Slot → Slot → Instr} {vR : UInt64} {r : tR.Interp}
    {Q : vars Ty.Interp [tR] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + 1 ≤ tmp)
    (hms : (emitTriMat tmp a b c f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitTriMat tmp a b c f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hc : Arg.Forall₂ (ValRel P s.frame depth) t₃ c vc)
    (hi : ∀ s3 : Boxed.State,
      Boxed.frameGet s3.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s3.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.frameGet s3.frame
        (materializeArg (materializeArg (materializeArg tmp a).2.2 b).2.2 c).1 = encTy vc.eval →
      Boxed.instrWp P s3 (f (materializeArg tmp a).1
        (materializeArg (materializeArg tmp a).2.2 b).1
        (materializeArg (materializeArg (materializeArg tmp a).2.2 b).2.2 c).1)
        (· = { s3 with pc := s3.pc + 1, frame := Boxed.frameSet s3.frame (UInt16.ofNat dst) vR }))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitTriMat tmp a b c f).1.length depth s.m ∧
      ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s := by
  have ht := emitTriMat_ge tmp a b c f
  refine (runTri hsz (by omega) hms hfl hslice ha hb hc).trans ?_
  rintro s3 ⟨hp3, hga, hgb, hgc, hsl⟩
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp3.frameLen]; omega) (by rw [hp3.frameLen]; exact hfl) (hi s3 hga hgb hgc)).mono ?_
  rintro s4 ⟨hp4, hg4⟩
  exact ⟨by simpa [emitTriMat, List.length_append, Nat.add_assoc] using hp3.trans (hp3.memEq ▸ hp4),
    (r, ()), ⟨hg4.trans henc.symm, trivial⟩, hq⟩

private theorem runTri2 {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
    {t₁ t₂ t₃ t0 t1 : Ty} {a : Arg CompileVal t₁} {b : Arg CompileVal t₂}
    {c : Arg CompileVal t₃} {va : Arg Ty.Interp t₁} {vb : Arg Ty.Interp t₂}
    {vc : Arg Ty.Interp t₃} {f : Slot → Slot → Slot → Instr}
    {v0 v1 : UInt64} {r0 : t0.Interp} {r1 : t1.Interp} {Q : vars Ty.Interp [t0, t1] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + 2 ≤ tmp)
    (hms : (emitTriMat tmp a b c f).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitTriMat tmp a b c f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hc : Arg.Forall₂ (ValRel P s.frame depth) t₃ c vc)
    (hi : ∀ s3 : Boxed.State,
      Boxed.frameGet s3.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s3.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.frameGet s3.frame
        (materializeArg (materializeArg (materializeArg tmp a).2.2 b).2.2 c).1 = encTy vc.eval →
      Boxed.instrWp P s3 (f (materializeArg tmp a).1
        (materializeArg (materializeArg tmp a).2.2 b).1
        (materializeArg (materializeArg (materializeArg tmp a).2.2 b).2.2 c).1)
        (· = { s3 with
          pc := s3.pc + 1
          frame := Boxed.frameSet (Boxed.frameSet s3.frame (UInt16.ofNat dst) v0)
            (UInt16.ofNat (dst + 1)) v1 }))
    (he0 : encTy r0 = v0) (he1 : encTy r1 = v1) (hq : Q (r0, r1, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitTriMat tmp a b c f).1.length depth s.m ∧
      ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s := by
  have ht := emitTriMat_ge tmp a b c f
  refine (runTri hsz (by omega) hms hfl hslice ha hb hc).trans ?_
  rintro s3 ⟨hp3, hga, hgb, hgc, hsl⟩
  refine (ev_step2_dst (depth := depth) hsz hsl hdd
    (by rw [hp3.frameLen]; omega) (by rw [hp3.frameLen]; exact hfl) (hi s3 hga hgb hgc)).mono ?_
  rintro s4 ⟨hp4, hg0, hg1⟩
  exact ⟨by simpa [emitTriMat, List.length_append, Nat.add_assoc] using hp3.trans (hp3.memEq ▸ hp4),
    (r0, r1, ()), ⟨hg0.trans he0.symm, hg1.trans he1.symm, trivial⟩, hq⟩

private theorem addizw_sext32i (a c : BitVec 32) :
    (encTy (t := AluWidth.W32) a + sext32i (Int32.ofBitVec c)) &&& 0xffffffff =
      encTy (t := AluWidth.W32) (a + c) := by
  have htr : (sext32i (Int32.ofBitVec c)).toBitVec.truncate 32 = c := by
    rw [sext32i_toBitVec, Int32.toBitVec_ofBitVec]
    ext i hi
    simp only [BitVec.truncate]
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
  have hsext : (sext32i (Int32.ofBitVec c)).toNat % 2 ^ 32 = c.toNat := by
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using congrArg BitVec.toNat htr
  apply UInt64.toNat.inj
  rw [u64_and_fff_toNat, UInt64.toNat_add, encTy_toNat, encTy_toNat, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.add_mod, hsext]
  simp only [Nat.mod_eq_of_lt a.isLt]
  rfl

private theorem fitsInt32_sext32i {c : BitVec 64} (h : fitsInt32 c = true) :
    sext32i (Int32.ofBitVec (c.truncate 32)) = encTy (t := AluWidth.W64) c := by
  apply UInt64.eq_of_toBitVec_eq
  rw [sext32i_toBitVec]
  simpa [encTy] using (eq_of_beq h).symm

private theorem fitsUInt32_toUInt64 {t : Ty} {c : t.Interp} (h : fitsUInt32 c = true) :
    (UInt32.ofNat c.toNat).toUInt64 = encTy c := by
  have hlt : c.toNat < 2 ^ 32 := of_decide_eq_true h
  apply UInt64.toNat.inj
  rw [encTy_toNat, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

private theorem encTy_and_fff (v : UInt64) :
    encTy (decTy AluWidth.W32 (v &&& 0xffffffff)) = v &&& 0xffffffff :=
  encTy_decTy_int_of_lt (fun _ => by rw [u64_and_fff_toNat]; exact Nat.mod_lt _ (by decide))

private theorem encTy_u64_dec (v : UInt64) : encTy (decTy AluWidth.W64 v) = v :=
  encTy_decTy_int_of_lt (fun h => by cases h)

private theorem encTy_u64_eq_of (a : BitVec 64) : encTy (t := AluWidth.W64) a = UInt64.ofBitVec a :=
  UInt64.toNat.inj (by simp [encTy_toNat])

private theorem u64_and_fff_lt (v : UInt64) : (v &&& 0xffffffff).toNat < 2 ^ 32 := by
  rw [u64_and_fff_toNat]
  exact Nat.mod_lt _ (by decide)

private theorem u64_shr32_lt (x : UInt64) : (x >>> 32).toNat < 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
    Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  omega

private theorem emitEq_sound_aux {code : CmpCode} {t : Ty} (hc : code = 0 ∨ code = 1)
    (a b : t.Interp) :
    interpCmpW code .W64 (encTy a) (encTy b) =
      encTy (t := .bool)
        (if code = 0 then if a = b then 1#1 else 0#1 else if a = b then 0#1 else 1#1) := by
  rcases hc with rfl | rfl <;> by_cases h : a = b
  · subst h
    simp only [interpCmpW, interpCmpU64, interpCmpBool, beq_self_eq_true, ↓reduceIte]; rfl
  · simp only [interpCmpW, interpCmpU64, interpCmpBool,
      beq_eq_false_iff_ne.mpr (fun he => h (encTy_inj he)), ↓reduceIte, ite_eq_right h]; rfl
  · subst h
    simp only [interpCmpW, interpCmpU64, interpCmpBool, bne_self_eq_false,
      show ((1 : CmpCode) == 0) = false by decide, show ((1 : CmpCode) == 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right (show (1 : CmpCode) ≠ 0 by decide)]; rfl
  · simp only [interpCmpW, interpCmpU64, interpCmpBool,
      bne_iff_ne.mpr (fun he => h (encTy_inj he)),
      show ((1 : CmpCode) == 0) = false by decide, show ((1 : CmpCode) == 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right (show (1 : CmpCode) ≠ 0 by decide),
      ite_eq_right h]; rfl

private theorem emitCmpInt_enc (code : CmpCode) (w : AluWidth) (a b : UInt64) :
    encTy (t := .bool) (BitVec.ofBool (interpCmpBool code (aluShift w) a b)) =
      interpCmpW code w a b :=
  encTy_encBool _

private theorem runBitImm {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {t : Ty}
    {opR : Slot → Slot → Slot → HotOp} {opI : Slot → Slot → UInt32 → HotOp}
    {bvOp : t.Interp → t.Interp → t.Interp} {u64Op : UInt64 → UInt64 → UInt64}
    {a b : Arg CompileVal t} {va vb : Arg Ty.Interp t} {Q : vars Ty.Interp [t] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + [t].length ≤ tmp)
    (hms : (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).2 ≤ s.frame.length)
    (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t b vb)
    (hR : ∀ s2 sa sb, Boxed.hotWp P s2 (opR (UInt16.ofNat dst) sa sb)
      (· = { s2 with
        pc := s2.pc + 1
        frame := Boxed.frameSet s2.frame (UInt16.ofNat dst)
          (u64Op (Boxed.frameGet s2.frame sa) (Boxed.frameGet s2.frame sb)) }))
    (hI : ∀ s1 sa im, Boxed.hotWp P s1 (opI (UInt16.ofNat dst) sa im)
      (· = { s1 with
        pc := s1.pc + 1
        frame := Boxed.frameSet s1.frame (UInt16.ofNat dst)
          (u64Op (Boxed.frameGet s1.frame sa) im.toUInt64) }))
    (henc : ∀ x y : t.Interp, u64Op (encTy x) (encTy y) = encTy (bvOp x y))
    (hwp : ∀ r, Q r) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).1.length depth s.m ∧
      ∃ r, SlotsMatch s'.frame dst r ∧ Q r) s := by
  cases b with
  | imm c =>
    cases hb
    simp only [emitBitImm] at hms hslice ⊢
    by_cases hfit : fitsUInt32 c = true <;>
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
    · exact runUn1 (vR := u64Op (encTy va.eval) (UInt32.ofNat c.toNat).toUInt64)
        hsz hdd hdt hms hfl hslice ha
        (fun s1 hga => by rw [Boxed.instrWp, ← hga]; exact hI s1 _ _)
        (by rw [← henc, fitsUInt32_toUInt64 hfit]) (hwp _)
    · exact runBin1 (vR := u64Op (encTy va.eval) (encTy c))
        hsz hdd hdt hms hfl hslice ha (.imm c)
        (fun s2 hga hgb => by
          dsimp [Arg.eval] at hgb; rw [Boxed.instrWp, ← hga, ← hgb]; exact hR s2 _ _)
        (henc ..).symm (hwp _)
  | var _ =>
    simp only [emitBitImm] at hms hslice ⊢
    exact runBin1 (vR := u64Op (encTy va.eval) (encTy vb.eval))
      hsz hdd hdt hms hfl hslice ha hb
      (fun s2 hga hgb => by rw [Boxed.instrWp, ← hga, ← hgb]; exact hR s2 _ _)
      (henc ..).symm (hwp _)

private theorem runEqOp {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
    {code : CmpCode} {t : Ty} {a b : Arg CompileVal t} {va vb : Arg Ty.Interp t}
    {Q : vars Ty.Interp [.bool] → Prop}
    (hc : code = 0 ∨ code = 1) (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst)
    (hdt : dst + [Ty.bool].length ≤ tmp)
    (hms : (emitEqOp code (UInt16.ofNat dst) tmp a b).2 ≤ s.frame.length)
    (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitEqOp code (UInt16.ofNat dst) tmp a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t b vb)
    (hq : Q (if code = 0 then if va.eval = vb.eval then 1#1 else 0#1
             else if va.eval = vb.eval then 0#1 else 1#1, ())) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitEqOp code (UInt16.ofNat dst) tmp a b).1.length depth s.m ∧
      ∃ r, SlotsMatch s'.frame dst r ∧ Q r) s := by
  cases b with
  | imm c =>
    cases hb
    simp only [emitEqOp] at hms hslice ⊢
    by_cases hfit : fitsUInt32 c = true <;>
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
    · exact runUn1 hsz hdd hdt hms hfl hslice ha
        (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
        (by
          have hci : cmpiImm code .W64 (UInt32.ofNat c.toNat) = encTy c := by
            rcases hc with rfl | rfl <;> exact fitsUInt32_toUInt64 hfit
          rw [hci]
          exact (emitEq_sound_aux hc va.eval c).symm)
        hq
    · exact runBin1 hsz hdd hdt hms hfl hslice ha (.imm c)
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (emitEq_sound_aux hc va.eval c).symm hq
  | var _ =>
    simp only [emitEqOp] at hms hslice ⊢
    exact runBin1 hsz hdd hdt hms hfl hslice ha hb
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb])
      (emitEq_sound_aux hc va.eval vb.eval).symm hq

private theorem runCmpInt {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
    {code : CmpCode} {w : AluWidth} {a b : Arg CompileVal w} {va vb : Arg Ty.Interp w}
    {Q : vars Ty.Interp [.bool] → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + [Ty.bool].length ≤ tmp)
    (hms : (emitCmpInt code (UInt16.ofNat dst) tmp w a b).2 ≤ s.frame.length)
    (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitCmpInt code (UInt16.ofNat dst) tmp w a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) w a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) w b vb)
    (hwp : ∀ r, Q r) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitCmpInt code (UInt16.ofNat dst) tmp w a b).1.length depth s.m ∧
      ∃ r, SlotsMatch s'.frame dst r ∧ Q r) s := by
  cases b with
  | imm c =>
    cases hb
    simp only [emitCmpInt] at hms hslice ⊢
    cases hfit : fitsCmpImm code w c with
    | some im =>
      simp only [hfit] at hms hslice ⊢
      exact runUn1 hsz hdd hdt hms hfl hslice ha
        (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
        (emitCmpInt_enc ..) (hwp _)
    | none =>
      simp only [hfit] at hms hslice ⊢
      exact runBin1 hsz hdd hdt hms hfl hslice ha (.imm c)
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (emitCmpInt_enc ..) (hwp _)
  | var _ =>
    simp only [emitCmpInt] at hms hslice ⊢
    exact runBin1 hsz hdd hdt hms hfl hslice ha hb
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
      (emitCmpInt_enc ..) (hwp _)

theorem emitOp_sound {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {as ts : List Ty}
    (op : Op as ts) {args : vars (Arg CompileVal) as} {vs : vars (Arg Ty.Interp) as}
    {Q : vars Ty.Interp ts → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + ts.length ≤ tmp)
    (hms : (emitOp dst tmp op args).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitOp dst tmp op args).1)
    (hrel : Args.Forall₂ (ValRel P s.frame depth) as args vs)
    (hwp : op.Wp as (evalArgs vs) Q) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitOp dst tmp op args).1.length depth s.m ∧
      ∃ r, SlotsMatch s'.frame dst r ∧ Q r) s := by
  cases op with
  | const c =>
    rcases args with ⟨⟩; rcases vs with ⟨⟩
    refine (ev_step1_dst hsz hslice hdd (by simp [emitOp] at hms; omega) hfl rfl).mono ?_
    rintro s' ⟨hp, hg⟩; exact ⟨hp, (c, ()), ⟨hg, trivial⟩, hwp⟩
  | @add w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases w with
    | W32 =>
      cases b with
      | imm c =>
        cases hrel.2.1
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga])
          (addizw_sext32i _ c).symm hwp
      | var _ =>
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (by rw [encTy_u32, encTy_u32, encTy_u32, encInt_u32_add]) hwp
    | W64 =>
      cases b with
      | imm c =>
        cases hrel.2.1
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        by_cases hfit : fitsInt32 c = true <;>
          simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
        · exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
            (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
            (by rw [fitsInt32_sext32i hfit, encTy_u64_eq_of, encTy_u64_eq_of, encTy_u64_eq_of]; rfl)
            hwp
        · exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 (.imm c)
            (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
            (by rw [encTy_u64_eq_of, encTy_u64_eq_of, encTy_u64_eq_of]; rfl) hwp
      | var _ =>
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (by rw [encTy_u64_eq_of, encTy_u64_eq_of, encTy_u64_eq_of]; rfl) hwp
  | @sub w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases w with
    | W32 =>
      cases b with
      | imm _ =>
        cases hrel.2.1
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_and_fff _) (hwp _)
      | var _ =>
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_and_fff _) (hwp _)
    | W64 =>
      cases b with
      | imm c =>
        cases hrel.2.1
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        by_cases hfit : fitsInt32 (-c) = true <;>
          simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
        · exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
            (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
            (encTy_u64_dec _) (hwp _)
        · exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 (.imm c)
            (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
            (encTy_u64_dec _) (hwp _)
      | var _ =>
        simp only [emitOp, emitAddSub] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_u64_dec _) (hwp _)
  | @mul w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    simp only [emitOp] at hms hslice ⊢
    cases w
    · exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (by rw [encTy_u32, encTy_u32, encTy_u32, encInt_u32_mul]) hwp
    · exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (by rw [encTy_u64_eq_of, encTy_u64_eq_of, encTy_u64_eq_of]; rfl) hwp
  | @neg w =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    cases a with
    | imm c =>
      refine (ev_step1_dst hsz hslice hdd (by simp [emitOp] at hms; omega) hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, (-c, ()), ⟨hg, trivial⟩, hwp _⟩
    | var _ =>
      simp only [emitOp] at hms hslice ⊢
      cases w
      · exact runBin1 hsz hdd hdt hms hfl hslice (.imm (t := AluWidth.W32) 0) hrel.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_and_fff _) (hwp _)
      · exact runBin1 hsz hdd hdt hms hfl hslice (.imm (t := AluWidth.W64) 0) hrel.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_u64_dec _) (hwp _)
  | @umulx w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin2 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact u64_and_fff_lt _))
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact u64_shr32_lt _))
      (hwp _)
  | @smulx w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin2 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.slowWp, hga, hgb]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact u64_and_fff_lt _))
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact u64_shr32_lt _))
      (hwp _)
  | @udiv w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have hnz : encTy vb.eval ≠ 0 := fun h => hwp.1 (BitVec.eq_of_toNat_eq (by
      have ht := encTy_toNat (t := w) vb.eval; simp [h] at ht; exact ht.symm))
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => ⟨hgb ▸ hnz, by simp only [hga, hgb]; rfl⟩)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; rw [UInt64.toNat_div]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self ..)
          (by rw [encTy_toNat]; exact va.eval.isLt)))
      (hwp.2 _)
  | @urem w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have hnz : encTy vb.eval ≠ 0 := fun h => hwp.1 (BitVec.eq_of_toNat_eq (by
      have ht := encTy_toNat (t := w) vb.eval; simp [h] at ht; exact ht.symm))
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => ⟨hgb ▸ hnz, by simp only [hga, hgb]; rfl⟩)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; rw [UInt64.toNat_mod]
        exact Nat.lt_of_le_of_lt (Nat.mod_le ..)
          (by rw [encTy_toNat]; exact va.eval.isLt)))
      (hwp.2 _)
  | @sdiv w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have hok : sdivOkU64 w (encTy va.eval) (encTy vb.eval) = true := by
      cases w
      · rw [encTy_u32, encTy_u32, sdivOkU64_eq_sdivOk, sdivOk_eq_true]; exact ⟨hwp.1, hwp.2.1⟩
      · rw [encTy_u64, encTy_u64, sdivOkU64_eq_sdivOk, sdivOk_eq_true]; exact ⟨hwp.1, hwp.2.1⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => ⟨by rw [hga, hgb]; exact hok, by simp only [hga, hgb]; rfl⟩)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; rw [interpSdiv, UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _))
      (hwp.2.2 _)
  | @srem w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have hok : sdivOkU64 w (encTy va.eval) (encTy vb.eval) = true := by
      cases w
      · rw [encTy_u32, encTy_u32, sdivOkU64_eq_sdivOk, sdivOk_eq_true]; exact ⟨hwp.1, hwp.2.1⟩
      · rw [encTy_u64, encTy_u64, sdivOkU64_eq_sdivOk, sdivOk_eq_true]; exact ⟨hwp.1, hwp.2.1⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => ⟨by rw [hga, hgb]; exact hok, by simp only [hga, hgb]; rfl⟩)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; rw [interpSrem, UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _))
      (hwp.2.2 _)
  | @shl w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases w with
    | W32 =>
      cases b with
      | imm c =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_decTy_int_of_lt (fun _ => by
            simp only [interpSlli, show (AluWidth.W32 == .W64) = false by decide,
              Bool.false_eq_true, ↓reduceIte, u64_and_fff_toNat]
            exact Nat.mod_lt _ (by decide)))
          (hwp _ (fun hlt => by
            have hlt' : c.toNat < 32 := hlt
            have heq : c.toNat.toUInt8.toUInt64 = encInt .W32 c := UInt64.toNat.inj (by
              rw [UInt8.toNat_toUInt64, Nat.toUInt8, UInt8.toNat_ofNat', encInt_toNat,
                Nat.mod_eq_of_lt (by omega)])
            have hval : interpSlli (AluWidth.W32 == .W64) (encTy va.eval) c.toNat.toUInt8 =
                encTy (t := AluWidth.W32) (va.eval <<< c) := by
              change (encTy va.eval <<< (c.toNat.toUInt8.toUInt64 &&& 31)) &&& 0xffffffff = _
              rw [heq, encTy_u32, encInt_u32_shl_mask31 va.eval c hlt', ← encTy_u32]
            rw [hval, decTy_encTy]
            rfl))
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_and_fff _)
          (hwp _ (fun hlt => by
            rw [encTy_u32, encTy_u32, encInt_u32_shl_mask31 va.eval vb.eval hlt,
              ← encTy_u32, decTy_encTy]
            rfl))
    | W64 =>
      cases b with
      | imm c =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_u64_dec _)
          (hwp _ (fun hlt => by
            have hlt' : c.toNat < 64 := hlt
            have heq : c.toNat.toUInt8.toUInt64 = encInt .W64 c := UInt64.toNat.inj (by
              rw [UInt8.toNat_toUInt64, Nat.toUInt8, UInt8.toNat_ofNat', encInt_toNat,
                Nat.mod_eq_of_lt (by omega)])
            have hval : interpSlli (AluWidth.W64 == .W64) (encTy va.eval) c.toNat.toUInt8 =
                encTy (t := AluWidth.W64) (va.eval <<< c) := by
              change encTy va.eval <<< (c.toNat.toUInt8.toUInt64 &&& 63) = _
              rw [heq, encTy_u64, u64_shl_and63, encInt_u64_shl va.eval c hlt', ← encTy_u64]
            rw [hval, decTy_encTy]
            rfl))
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_u64_dec _)
          (hwp _ (fun hlt => by
            rw [encTy_u64, encTy_u64, u64_shl_and63, encInt_u64_shl va.eval vb.eval hlt,
              ← encTy_u64, decTy_encTy]
            rfl))
  | @lshr w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases w with
    | W32 =>
      cases b with
      | imm _ =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_decTy_int_of_lt (fun _ => by
            simp only [interpSrli, show (AluWidth.W32 == .W64) = false by decide,
              Bool.false_eq_true, ↓reduceIte, encTy_u32]
            exact encInt_u32_lshr_lt va.eval _)) (hwp _)
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_decTy_int_of_lt (fun _ => by rw [encTy_u32]; exact encInt_u32_lshr_lt ..)) (hwp _)
    | W64 =>
      cases b with
      | imm _ =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_u64_dec _) (hwp _)
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_u64_dec _) (hwp _)
  | @ashr w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases w with
    | W32 =>
      cases b with
      | imm _ =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_decTy_int_of_lt (fun _ => by
            simp only [interpSrai, show (AluWidth.W32 == .W64) = false by decide,
              Bool.false_eq_true, ↓reduceIte]
            rw [← interpAshr32_and_mask, u64_and_fff_toNat]
            exact Nat.mod_lt _ (by decide))) (hwp _)
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_decTy_int_of_lt (fun _ => by
            rw [← interpAshr32_and_mask, u64_and_fff_toNat]
            exact Nat.mod_lt _ (by decide))) (hwp _)
    | W64 =>
      cases b with
      | imm _ =>
        cases hrel.2.1
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
          (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
          (encTy_u64_dec _) (hwp _)
      | var _ =>
        simp only [emitOp, emitShiftOp] at hms hslice ⊢
        exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
          (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
          (encTy_u64_dec _) (hwp _)
  | @rotl w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.slowWp, hga, hgb]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; simp only [interpRotl, u64_and_fff_toNat]; exact Nat.mod_lt _ (by decide)))
      (hwp _)
  | @rotr w =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.slowWp, hga, hgb]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by
        subst hw; simp only [interpRotr, u64_and_fff_toNat]; exact Nat.mod_lt _ (by decide)))
      (hwp _)
  | and =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBitImm (bvOp := (· &&& ·)) (u64Op := (· &&& ·)) hsz hdd hdt hms hfl hslice
      hrel.1 hrel.2.1 (fun _ _ _ => rfl) (fun _ _ _ => rfl) encTy_and hwp
  | or =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBitImm (bvOp := (· ||| ·)) (u64Op := (· ||| ·)) hsz hdd hdt hms hfl hslice
      hrel.1 hrel.2.1 (fun _ _ _ => rfl) (fun _ _ _ => rfl) encTy_or hwp
  | xor =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBitImm (bvOp := (· ^^^ ·)) (u64Op := (· ^^^ ·)) hsz hdd hdt hms hfl hslice
      hrel.1 hrel.2.1 (fun _ _ _ => rfl) (fun _ _ _ => rfl) encTy_xor hwp
  | fadd | fsub | fmul | fdiv =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.interpFp, hga, hgb]; rfl)
      (encTy_decTy_fp_of_lt (fun hf => by subst hf; exact interpFpBin_lt ..)) (hwp _)
  | ffma =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    exact runTri1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hga hgb hgc => by simp only [Boxed.instrWp, Boxed.interpFp, hga, hgb, hgc]; rfl)
      (encTy_decTy_fp_of_lt (fun hf => by subst hf; exact floatFma_lt ..)) (hwp _)
  | fsqrt | fneg | fabs =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_fp_of_lt (fun hf => by subst hf; exact interpFpUn_lt ..)) (hwp _)
  | eq =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runEqOp (.inl rfl) hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (by by_cases h : va.eval = vb.eval <;> simpa [Op.Wp, evalArgs, h] using hwp)
  | ne =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runEqOp (.inr rfl) hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 (by
      rw [ite_eq_right (by decide)]
      by_cases h : va.eval = vb.eval <;> simpa [Op.Wp, evalArgs, h] using hwp)
  | ult | ule | ugt | uge | slt | sle | sgt | sge =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runCmpInt hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 hwp
  | feq | fne | funo | flt | fle | fgt | fge =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact runBin1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.interpFp, hga, hgb]; rfl)
      (encTy_encBool _) (hwp _)
  | exts =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_fp_of_lt (fun h => by cases h)) (hwp _)
  | truncd =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_fp_of_lt (fun _ => floatCvt_lt ..)) (hwp _)
  | sext =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
      (encTy_u64_dec _) (hwp _)
  | zext =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    refine (emitCopyTo_sound hsz (by simp only [emitOp] at hms; omega) hfl hslice hrel.1).mono ?_
    rintro s' ⟨hp, hg⟩
    have hv : va.eval.toNat < 2 ^ 32 := va.eval.isLt
    exact ⟨hp.weaken hdd, (va.eval.zeroExtend 64, ()),
      ⟨hg.trans (UInt64.toNat.inj (by simp [encTy_toNat, BitVec.zeroExtend]; omega)), trivial⟩,
      hwp _⟩
  | trunc =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
      (encTy_and_fff _) (hwp _)
  | ftosi =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact fpToSi_lt ..)) (hwp _)
  | ftoui =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact fpToUi_lt ..)) (hwp _)
  | sitof =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_fp_of_lt (fun hf => by subst hf; exact siToFp_lt ..)) (hwp _)
  | uitof =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.interpFp, hga]; rfl)
      (encTy_decTy_fp_of_lt (fun hf => by subst hf; exact uiToFp_lt ..)) (hwp _)
  | copy =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    refine (emitCopyTo_sound hsz (by simp only [emitOp] at hms; omega) hfl hslice hrel.1).mono ?_
    rintro s' ⟨hp, hg⟩; exact ⟨hp.weaken hdd, (va.eval, ()), ⟨hg, trivial⟩, hwp _⟩
  | select =>
    rcases args with ⟨c, a, b, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
    exact runTri1 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hgc hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hgc, hga, hgb]; rfl)
      (by split <;> rfl)
      (hwp (if encTy vc.eval != 0 then va.eval else vb.eval, ()))
  | @clz w | @ctz w | @popcnt w =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hdt hms hfl hslice hrel.1
      (fun _ hga => by simp only [Boxed.instrWp, Boxed.slowWp, hga]; rfl)
      (encTy_decTy_encInt w _) (hwp _)
  | @addc w =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    cases w <;> exact runTri2 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hga hgb hgc => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb, hgc]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by first | exact u64_and_fff_lt _ | cases hw))
      (encTy_encBool _) (hwp _)
  | @subb w =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    exact runTri2 hsz hdd hdt hms hfl hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hga hgb hgc => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb, hgc]; rfl)
      (encTy_decTy_int_of_lt (fun hw => by subst hw; exact u64_and_fff_lt _))
      (encTy_encBool _) (hwp _)

theorem emitMemOp_sound {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {as ts : List Ty}
    (op : MemOp as ts) {args : vars (Arg CompileVal) as} {vs : vars (Arg Ty.Interp) as}
    {Q : Body.State → vars Ty.Interp ts → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + ts.length ≤ tmp)
    (hms : (emitMemOp dst tmp op args).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hdisj : s.romem.inter s.m = ∅)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitMemOp dst tmp op args).1)
    (hrel : Args.Forall₂ (ValRel P s.frame depth) as args vs)
    (hwp : MemOp.Wp ⟨s.romem⟩ ⟨s.m⟩ as op (evalArgs vs) Q) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' (emitMemOp dst tmp op args).1.length depth s'.m ∧
      (∀ k, k ∈ s'.m → k ∈ s.m) ∧ ∃ r, SlotsMatch s'.frame dst r ∧ Q ⟨s'.m⟩ r) s := by
  cases op with
  | load _ mW dstW ext =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    obtain ⟨bs, hld, hQ⟩ := hwp
    have hload : (s.romem.union s.m).loadBytes (va.eval.zeroExtend 64) mW.bytes = some bs :=
      hld.elim Mem.loadBytes_union_right (Mem.loadBytes_union_left_of_disjoint hdisj)
    have haddr0 : Boxed.dispAddr (encTy va.eval) 0 = va.eval.zeroExtend 64 := by
      simp [Boxed.dispAddr, encTy, sext32i_toBitVec, BitVec.zeroExtend]
    have hml : Boxed.memLoad (s.romem.union s.m) (Boxed.dispAddr (encTy va.eval) 0) mW.bytes =
        some (UInt64.ofNat (Nat.ofBytes bs)) := by
      rw [haddr0]; simp only [Boxed.memLoad, hload]
    have hrawLt : Nat.ofBytes bs < 2 ^ mW.bits := by
      have := Nat.ofBytes_lt bs; rwa [Mem.loadBytes_length hload] at this
    have hmW_le : mW.bits ≤ 64 := by
      cases mW with
      | narrow w => cases w <;> decide
      | data w => rcases w with ⟨w⟩; cases w <;> decide
    have hraw64 : Nat.ofBytes bs < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hrawLt (Nat.pow_le_pow_right (by decide) hmW_le)
    simp only [emitMemOp, Nat.max_le, List.length_cons, List.length_nil] at hdt hms hslice ⊢
    have hslPre := codeSliceAt_append_left
      (xs := (materializeArg tmp a).2.1 ++
        [loadInstr (UInt16.ofNat dst) (materializeArg tmp a).1 mW])
      hslice
    refine (materializeArg_sound hsz (by omega) hms.2 hfl
      (codeSliceAt_append_left hslPre) hrel.1).trans ?_
    rintro s1 ⟨hp1, _, hva⟩
    have hslLd : CodeSliceAt P.code s1.pc.toNat
        [loadInstr (UInt16.ofNat dst) (materializeArg tmp a).1 mW] := by
      rw [hp1.pcEq]; exact codeSliceAt_append_right hslPre
    have hldInstr : Boxed.instrWp P s1 (loadInstr (UInt16.ofNat dst) (materializeArg tmp a).1 mW)
        (· = { s1 with
          pc := s1.pc + 1
          frame := Boxed.frameSet s1.frame (UInt16.ofNat dst)
            (UInt64.ofNat (Nat.ofBytes bs)) }) := by
      cases mW with
      | narrow w => cases w <;> exact ⟨_, by simpa [hp1.romemEq, hp1.memEq, hva] using hml, rfl⟩
      | data w =>
        rcases w with ⟨w⟩
        cases w <;> exact ⟨_, by simpa [hp1.romemEq, hp1.memEq, hva] using hml, rfl⟩
    refine (ev_step1_dst (depth := depth) hsz hslLd hdd
      (by rw [hp1.frameLen]; omega) (by rw [hp1.frameLen]; exact hfl) hldInstr).trans ?_
    rintro s2 ⟨hp2, hg2⟩
    by_cases hc : (ext == .zext && decide (mW.bytes ≤ dstW.bytes)) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hmem2 : s2.m = s.m := hp2.memEq.trans hp1.memEq
      refine .done ⟨by simpa [hmem2] using (hp1.weaken (by omega)).trans (hp1.memEq ▸ hp2),
        fun _ hk => hmem2 ▸ hk, (_, ()), ⟨?_, trivial⟩, by simpa [hmem2] using hQ⟩
      rw [hg2, hc.1]; apply UInt64.toNat.inj
      rw [encTy_toNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hraw64]
      have hle : mW.bits ≤ dstW.bits := by
        have := hc.2; simp only [MemWidth.bits, DataWidth.bits]; omega
      simp [Nat.mod_eq_of_lt hrawLt,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrawLt (Nat.pow_le_pow_right (by decide) hle))]
    · have hslExt : CodeSliceAt P.code s2.pc.toNat
          [.hot (.extNarrow (UInt16.ofNat dst) (UInt16.ofNat dst)
            (dataWidthToAlu dstW) (memWidthToLane mW) (ext == .sext))] := by
        rw [hp2.pcEq, hp1.pcEq]
        simpa [List.length_append, Nat.add_assoc] using codeSliceAt_append_right
          (xs := (materializeArg tmp a).2.1 ++
            [loadInstr (UInt16.ofNat dst) (materializeArg tmp a).1 mW])
          hslice
      refine (ev_step1_dst (depth := depth) hsz hslExt hdd
        (by rw [hp2.frameLen, hp1.frameLen]; omega)
        (by rw [hp2.frameLen, hp1.frameLen]; exact hfl) rfl).mono ?_
      rintro s3 ⟨hp3, hg3⟩
      have hmem3 : s3.m = s.m := hp3.memEq.trans (hp2.memEq.trans hp1.memEq)
      have hp12 := (hp1.weaken (by omega)).trans (hp1.memEq ▸ hp2)
      refine ⟨by simpa [hmem3, Nat.add_assoc] using
          hp12.trans ((hp2.memEq.trans hp1.memEq) ▸ hp3),
        fun _ hk => hmem3 ▸ hk, (_, ()), ⟨?_, trivial⟩, by simpa [hmem3] using hQ⟩
      rw [hg3, hg2, interpExtNarrow_eq_extendLoadedLane]
      rcases dstW with ⟨dw⟩; cases dw
      all_goals
        first | rw [encTy_u32] | rw [encTy_u64]
        congr 1
        cases mW with
        | narrow nw =>
          cases nw <;> cases ext <;>
            simp [extendLoadedLane, ExtMode.extend, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hraw64, dataWidthToAlu, memWidthToLane]
        | data mw =>
          rcases mw with ⟨mw⟩; cases mw <;> cases ext
          all_goals
            simp [extendLoadedLane, ExtMode.extend, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hraw64, dataWidthToAlu, memWidthToLane]
            try (apply BitVec.eq_of_toNat_eq; simp [LaneWidth.bits])
  | store _ mW _ =>
    rcases args with ⟨a, x, ⟨⟩⟩; rcases vs with ⟨va, vx, ⟨⟩⟩
    obtain ⟨hok, hQ⟩ := hwp
    have hmsEq : Boxed.memStore s.m (Boxed.dispAddr (encTy va.eval) 0) (encTy vx.eval) mW.bytes =
        some (s.m.storeBytes (va.eval.zeroExtend 64) (Nat.toBytes mW.bytes vx.eval.toNat)) := by
      have haddr0 : Boxed.dispAddr (encTy va.eval) 0 = va.eval.zeroExtend 64 := by
        simp [Boxed.dispAddr, encTy, sext32i_toBitVec, BitVec.zeroExtend]
      unfold Boxed.memStore
      rw [haddr0, encTy_toNat]
      simp only [hok, ↓reduceIte]
    refine (runBin hsz (by omega) hms hfl hslice hrel.1 hrel.2.1).trans ?_
    rintro s2 ⟨hp2, hva2, hvx2, hsl⟩
    have hpc : s2.pc.toNat < P.code.size := by have := hsl.bound; simp at this; omega
    have hst : Boxed.stepWp P s2 (· = { s2 with
        pc := s2.pc + 1
        m := s.m.storeBytes (va.eval.zeroExtend 64)
          (Nat.toBytes mW.bytes vx.eval.toNat) }) := by
      rw [Boxed.stepWp, codeSliceAt_singleton_get? hsl]
      cases mW with
      | narrow w =>
        cases w <;> exact ⟨_, by simpa [hp2.memEq, hva2, hvx2] using hmsEq, rfl⟩
      | data w =>
        rcases w with ⟨w⟩
        cases w <;> exact ⟨_, by simpa [hp2.memEq, hva2, hvx2] using hmsEq, rfl⟩
    refine .step hst ?_
    rintro _ rfl
    have hp3 : OpPost s2
        { s2 with
          pc := s2.pc + 1
          m := s.m.storeBytes (va.eval.zeroExtend 64) (Nat.toBytes mW.bytes vx.eval.toNat) }
        1 depth (s.m.storeBytes (va.eval.zeroExtend 64) (Nat.toBytes mW.bytes vx.eval.toNat)) :=
      ⟨Boxed.pc_add_one_toNat_u32 hpc hsz, rfl, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpTot := hp2.trans hp3
    exact .done ⟨by simpa [emitMemOp, emitBinMat, List.length_append, Nat.add_assoc] using hpTot,
      fun _ hk => Mem.storeBytes_mem_of_loadBytes_isSome (by rwa [Nat.toBytes_length]) hk,
      (), trivial, hQ⟩
  | prefetch _ _ =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨_, ⟨⟩⟩
    exact .done ⟨OpPost.refl s depth, fun _ h => h, (), trivial, hwp⟩

end LAsm.ByteInterp
