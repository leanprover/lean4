/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import all Lean.Kernel.LAsm.Impl.Types
import all Lean.Kernel.LAsm.Types
import all Lean.Kernel.LAsm.Impl.Ops
import all Lean.Kernel.LAsm.Ops
import all Lean.Kernel.LAsm.State
import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.ToBytes
import Lean.Kernel.LAsm.ByteInterp.BoxedLemmas
import Lean.Kernel.LAsm.ByteInterp.InstrLemmas
import Lean.Kernel.LAsm.ByteInterp.OpInterpLemmas
import Lean.Kernel.LAsm.ByteInterp.FloatLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp

open Lean.Kernel.LAsm.MemCfg.Impl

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
  | roAddr {w : AddrWidth} (off : UInt32) : CompileVal w
  | rwAddr {w : AddrWidth} (off : UInt32) : CompileVal w

structure CompileLabel (ts : List Ty) where
  pc        : Nat
  paramBase : Nat

structure CompileFn (as rs : List Ty) where
  idx      : Nat
  maxStack : Nat

abbrev CompileVar : Var :=
  { val := CompileVal, label := CompileLabel, fn := CompileFn }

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

def memWidthToLane (w : MemWidth) : LaneWidth :=
  match w.impl with
  | .W8 => .W8
  | .W16 => .W16
  | .W32 => .W32
  | .W64 => .W64

def dataWidthToAlu : DataWidth → AluWidth
  | .alu w => w

def loadInstr (d sa : Slot) (w : MemWidth) : Instr :=
  match w.impl with
  | .W8 => .hot (.lbu d sa 0)
  | .W16 => .hot (.lhu d sa 0)
  | .W32 => .hot (.lwu d sa 0)
  | .W64 => .hot (.ld d sa 0)

def storeInstr (sx sa : Slot) (w : MemWidth) : Instr :=
  match w.impl with
  | .W8 => .hot (.sb sx sa 0)
  | .W16 => .hot (.sh sx sa 0)
  | .W32 => .hot (.sw sx sa 0)
  | .W64 => .hot (.sd sx sa 0)

def materializeArg (tmp : Nat) {t : Ty} (a : Arg CompileVar t) : Slot × List Instr × Nat :=
  match t, a with
  | _, .var (.slot s) => (s, [], tmp)
  | _, .var (.roAddr off) => (UInt16.ofNat tmp, [.slow (.roAddr (UInt16.ofNat tmp) off)], tmp + 1)
  | _, .var (.rwAddr off) => (UInt16.ofNat tmp, [.slow (.rwAddr (UInt16.ofNat tmp) off)], tmp + 1)
  | _, .imm c => (UInt16.ofNat tmp, [.hot (.movi (UInt16.ofNat tmp) (encTy c))], tmp + 1)

def emitCopyTo (dst : Nat) {t : Ty} (a : Arg CompileVar t) : List Instr :=
  match t, a with
  | _, .var (.slot s) => if s.toNat == dst then [] else [.hot (.mov (UInt16.ofNat dst) s)]
  | _, .var (.roAddr off) => [.slow (.roAddr (UInt16.ofNat dst) off)]
  | _, .var (.rwAddr off) => [.slow (.rwAddr (UInt16.ofNat dst) off)]
  | _, .imm c => [.hot (.movi (UInt16.ofNat dst) (encTy c))]

def copyArgsTo (dst : Nat) : {ts : List Ty} → vars (Arg CompileVar) ts → List Instr
  | [], () => []
  | _ :: _, (a, as) => emitCopyTo dst a ++ copyArgsTo (dst + 1) as

def movSlice (dst src : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => .hot (.mov (UInt16.ofNat dst) (UInt16.ofNat src)) :: movSlice (dst + 1) (src + 1) k

def emitUnMat (tmp : Nat) {t : Ty} (a : Arg CompileVar t) (f : Slot → Instr) :
    List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  (ca ++ [f sa], t1)

def emitBinMat (tmp : Nat) {t₁ t₂ : Ty} (a : Arg CompileVar t₁) (b : Arg CompileVar t₂)
    (f : Slot → Slot → Instr) : List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  let (sb, cb, t2) := materializeArg t1 b
  (ca ++ cb ++ [f sa sb], t2)

def emitTriMat (tmp : Nat) {t₁ t₂ t₃ : Ty} (a : Arg CompileVar t₁) (b : Arg CompileVar t₂)
    (c : Arg CompileVar t₃) (f : Slot → Slot → Slot → Instr) : List Instr × Nat :=
  let (sa, ca, t1) := materializeArg tmp a
  let (sb, cb, t2) := materializeArg t1 b
  let (sc, cc, t3) := materializeArg t2 c
  (ca ++ cb ++ cc ++ [f sa sb sc], t3)

def emitAddSub (isSub : Bool) (d : Slot) (tmp : Nat) (w : AluWidth)
    (a b : Arg CompileVar w) : List Instr × Nat :=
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
    (opI : Slot → Slot → UInt32 → HotOp) (a b : Arg CompileVar t) : List Instr × Nat :=
  match b with
  | .imm c =>
    if fitsUInt32 c then emitUnMat tmp a (fun sa => .hot (opI d sa (UInt32.ofNat c.toNat)))
    else emitBinMat tmp a b (fun sa sb => .hot (opR d sa sb))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (opR d sa sb))

def emitCmpInt (code : CmpCode) (d : Slot) (tmp : Nat) (w : AluWidth)
    (a b : Arg CompileVar w) : List Instr × Nat :=
  match b with
  | .imm c =>
    match fitsCmpImm code w c with
    | some im => emitUnMat tmp a (fun sa => .hot (.cmpi code d sa im w))
    | none => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb w))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb w))

def emitEqOp (code : CmpCode) (d : Slot) (tmp : Nat) {t : Ty}
    (a b : Arg CompileVar t) : List Instr × Nat :=
  match b with
  | .imm c =>
    if fitsUInt32 c then
      emitUnMat tmp a (fun sa => .hot (.cmpi code d sa (UInt32.ofNat c.toNat) .W64))
    else emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb .W64))
  | _ => emitBinMat tmp a b (fun sa sb => .hot (.cmp code d sa sb .W64))

def emitShiftOp (d : Slot) (tmp : Nat) (w : AluWidth)
    (opImm : Slot → Slot → UInt8 → AluWidth → HotOp) (op32 op64 : Slot → Slot → Slot → HotOp)
    (a b : Arg CompileVar w) : List Instr × Nat :=
  match b with
  | .imm c => emitUnMat tmp a (fun sa => .hot (opImm d sa c.toNat.toUInt8 w))
  | _ =>
    emitBinMat tmp a b (fun sa sb =>
      .hot (match w with | .W32 => op32 d sa sb | .W64 => op64 d sa sb))

def emitOp (dst tmp : Nat) {as ts : List Ty} (op : Op as ts)
    (args : vars (Arg CompileVar) as) : List Instr × Nat :=
  let d := UInt16.ofNat dst
  let d1 := UInt16.ofNat (dst + 1)
  match op.impl, args with
  | .const c, () => ([.hot (.movi d (encTy c))], max tmp (dst + 1))
  | @Impl.Op.add w, (a, b, ()) => emitAddSub false d tmp w a b
  | @Impl.Op.sub w, (a, b, ()) => emitAddSub true d tmp w a b
  | @Impl.Op.mul w, (a, b, ()) =>
    emitBinMat tmp a b (fun sa sb =>
      .hot (match w with | .W32 => .mulzw d sa sb | .W64 => .mul d sa sb))
  | @Impl.Op.neg w, (a, ()) =>
    match a with
    | .imm c => ([.hot (.movi d (encTy (t := w) (-c)))], max tmp (dst + 1))
    | _ =>
      emitBinMat tmp (Arg.imm (t := w) 0) a (fun z sa =>
        .hot (match w with | .W32 => .subzw d z sa | .W64 => .sub d z sa))
  | @Impl.Op.umulx w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .hot (.umulw d d1 sa sb w))
  | @Impl.Op.smulx w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.smulw d d1 sa sb w))
  | @Impl.Op.udiv w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 0))
  | @Impl.Op.urem w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 1))
  | @Impl.Op.sdiv w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 2))
  | @Impl.Op.srem w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.divRem d sa sb w 3))
  | @Impl.Op.shl w, (a, b, ()) => emitShiftOp d tmp w .slli .sllzw .sll a b
  | @Impl.Op.lshr w, (a, b, ()) => emitShiftOp d tmp w .srli .srlzw .srl a b
  | @Impl.Op.ashr w, (a, b, ()) => emitShiftOp d tmp w .srai .srazw .sra a b
  | @Impl.Op.rotl w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.rotl d sa sb w))
  | @Impl.Op.rotr w, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .slow (.rotr d sa sb w))
  | .and, (a, b, ()) => emitBitImm d tmp .and .andi a b
  | .or, (a, b, ()) => emitBitImm d tmp .or .ori a b
  | .xor, (a, b, ()) => emitBitImm d tmp .xor .xori a b
  | @Impl.Op.fadd f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 0 f d sa sb))
  | @Impl.Op.fsub f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 1 f d sa sb))
  | @Impl.Op.fmul f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 2 f d sa sb))
  | @Impl.Op.fdiv f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.bin 3 f d sa sb))
  | @Impl.Op.ffma f, (a, b, c, ()) => emitTriMat tmp a b c (fun sa sb sc => .fp (.fma f d sa sb sc))
  | @Impl.Op.fsqrt f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 0 f d sa))
  | @Impl.Op.fneg f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 1 f d sa))
  | @Impl.Op.fabs f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.un 2 f d sa))
  | .eq, (a, b, ()) => emitEqOp 0 d tmp a b
  | .ne, (a, b, ()) => emitEqOp 1 d tmp a b
  | @Impl.Op.ult w, (a, b, ()) => emitCmpInt 2 d tmp w a b
  | @Impl.Op.ule w, (a, b, ()) => emitCmpInt 3 d tmp w a b
  | @Impl.Op.ugt w, (a, b, ()) => emitCmpInt 4 d tmp w a b
  | @Impl.Op.uge w, (a, b, ()) => emitCmpInt 5 d tmp w a b
  | @Impl.Op.slt w, (a, b, ()) => emitCmpInt 6 d tmp w a b
  | @Impl.Op.sle w, (a, b, ()) => emitCmpInt 7 d tmp w a b
  | @Impl.Op.sgt w, (a, b, ()) => emitCmpInt 8 d tmp w a b
  | @Impl.Op.sge w, (a, b, ()) => emitCmpInt 9 d tmp w a b
  | @Impl.Op.feq f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .eq f d sa sb))
  | @Impl.Op.fne f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .ne f d sa sb))
  | @Impl.Op.funo f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .uno f d sa sb))
  | @Impl.Op.flt f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .lt f d sa sb))
  | @Impl.Op.fle f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .le f d sa sb))
  | @Impl.Op.fgt f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .gt f d sa sb))
  | @Impl.Op.fge f, (a, b, ()) => emitBinMat tmp a b (fun sa sb => .fp (.cmp .ge f d sa sb))
  | .exts, (a, ()) => emitUnMat tmp a (fun sa => .fp (.cvt .Fp32 .Fp64 d sa))
  | .truncd, (a, ()) => emitUnMat tmp a (fun sa => .fp (.cvt .Fp64 .Fp32 d sa))
  | @Impl.Op.sext w₁ w₂, (a, ()) =>
    match w₁, w₂ with
    | .W32, .W64 => emitUnMat tmp a (fun sa => .hot (.extNarrow d sa .W64 .W32 true))
    | .W64, .W32 => emitUnMat tmp a (fun sa => .hot (.andi d sa 0xffffffff))
    | .W32, .W32 | .W64, .W64 => (emitCopyTo dst a, max tmp (dst + 1))
  | @Impl.Op.zext w₁ w₂, (a, ()) =>
    match w₁, w₂ with
    | .W64, .W32 => emitUnMat tmp a (fun sa => .hot (.andi d sa 0xffffffff))
    | .W32, .W64 | .W32, .W32 | .W64, .W64 => (emitCopyTo dst a, max tmp (dst + 1))
  | @Impl.Op.ftosi f w, (a, ()) => emitUnMat tmp a (fun sa => .fp (.fptosi f w d sa))
  | @Impl.Op.ftoui f w, (a, ()) => emitUnMat tmp a (fun sa => .fp (.fptoui f w d sa))
  | @Impl.Op.sitof w f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.sitofp w f d sa))
  | @Impl.Op.uitof w f, (a, ()) => emitUnMat tmp a (fun sa => .fp (.uitofp w f d sa))
  | .copy, (a, ()) => (emitCopyTo dst a, max tmp (dst + 1))
  | .select, (c, a, b, ()) => emitTriMat tmp c a b (fun sc sa sb => .hot (.select d sc sa sb))
  | @Impl.Op.clz w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 0))
  | @Impl.Op.ctz w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 1))
  | @Impl.Op.popcnt w, (a, ()) => emitUnMat tmp a (fun sa => .slow (.bitUn d sa w 2))
  | @Impl.Op.addc w, (a, b, c, ()) =>
    emitTriMat tmp a b c (fun sa sb sc => .hot (.addc d d1 sa sb sc w))
  | @Impl.Op.subb w, (a, b, c, ()) =>
    emitTriMat tmp a b c (fun sa sb sc => .hot (.subb d d1 sa sb sc w))

def emitMemOp (dst tmp : Nat) {as ts : List Ty} (op : MemOp as ts)
    (args : vars (Arg CompileVar) as) : List Instr × Nat :=
  let d := UInt16.ofNat dst
  match op.impl, args with
  | .load mW dstW ext, (a, ()) =>
    let (sa, ca, t1) := materializeArg tmp a
    let extIns :=
      if ext == .zext && decide (mW.bytes ≤ dstW.bytes) then []
      else [.hot (.extNarrow d d (dataWidthToAlu dstW) (memWidthToLane mW) (ext == .sext))]
    (ca ++ [loadInstr d sa mW] ++ extIns, max (dst + 1) t1)
  | .store mW _, (a, x, ()) => emitBinMat tmp a x (fun sa sx => storeInstr sx sa mW)
  | .prefetch _, (_, ()) => ([], max tmp dst)

theorem materializeArg_ge (tmp : Nat) {t : Ty} (a : Arg CompileVar t) :
    tmp ≤ (materializeArg tmp a).2.2 := by
  cases a with
  | imm _ => simp [materializeArg]
  | var v => cases v <;> simp [materializeArg]

theorem emitBinMat_ge (tmp : Nat) {t₁ t₂ : Ty} (a : Arg CompileVar t₁)
    (b : Arg CompileVar t₂) (f : Slot → Slot → Instr) : tmp ≤ (emitBinMat tmp a b f).2 :=
  Nat.le_trans (materializeArg_ge tmp a) (materializeArg_ge _ b)

theorem emitTriMat_ge (tmp : Nat) {t₁ t₂ t₃ : Ty} (a : Arg CompileVar t₁)
    (b : Arg CompileVar t₂) (c : Arg CompileVar t₃) (f : Slot → Slot → Slot → Instr) :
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

theorem ev_step1 {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {d : Slot} {v : UInt64}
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

theorem ev_step1_dst {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {dst depth : Nat}
    {v : UInt64} (hsz : P.code.size < 2 ^ 32) (hslice : CodeSliceAt P.code s.pc.toNat [ins])
    (hdd : depth ≤ dst) (hdst : dst < s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hi : Boxed.instrWp P s ins
      (· = { s with pc := s.pc + 1, frame := Boxed.frameSet s.frame (UInt16.ofNat dst) v })) :
    Eventually (Boxed.stepWp P) (fun s' =>
      OpPost s s' 1 depth s.m ∧ Boxed.frameGet s'.frame (UInt16.ofNat dst) = v) s := by
  have hu := u16_ofNat_toNat (n := dst) (by omega)
  refine (ev_step1 (depth := depth) hsz hslice (by omega) hi).mono (fun s' ⟨hp, hf⟩ => ?_)
  exact ⟨hp, by rw [hf, Boxed.frameGet_frameSet_same _ _ _ (by omega)]⟩

theorem ev_step2_dst {P : Boxed.Prog} {s : Boxed.State} {ins : Instr} {dst depth : Nat}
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

theorem materializeArg_sound {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t : Ty}
    {a : Arg CompileVar t} {v : Arg ⟨Ty.Interp, L, F⟩ t}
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
    | roAddr _ | rwAddr _ =>
      have hu := u16_ofNat_toNat (n := tmp) (by simp [materializeArg] at hms; omega)
      refine (ev_step1_dst (depth := tmp) hsz hslice (Nat.le_refl _)
        (by simp [materializeArg] at hms; omega) hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, by simp [materializeArg]; omega, hg.trans hr⟩

theorem emitCopyTo_sound {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth dst : Nat} {t : Ty}
    {a : Arg CompileVar t} {v : Arg ⟨Ty.Interp, L, F⟩ t}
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
    | roAddr _ | rwAddr _ =>
      refine (ev_step1_dst hsz hslice (Nat.le_refl _) hdst hfl rfl).mono ?_
      rintro s' ⟨hp, hg⟩; exact ⟨hp, hg.trans hr⟩

theorem argsForall_frameBelow {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {f₁ f₂ : List UInt64} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (hfb : ∀ i : Slot, i.toNat < d₁ → Boxed.frameGet f₂ i = Boxed.frameGet f₁ i) :
    ∀ {ts : List Ty} {args : vars (Arg CompileVar) ts} {vs : vars (Arg ⟨Ty.Interp, L, F⟩) ts},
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

theorem copyArgsTo_sound {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth dst : Nat} {ts : List Ty}
    {args : vars (Arg CompileVar) ts} {vs : vars (Arg ⟨Ty.Interp, L, F⟩) ts}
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

theorem slotsMatch_frameSet_lt {f : List UInt64} {d : Slot} {v : UInt64} :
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

theorem argForall_frameBelow {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {f₁ f₂ : List UInt64} {d₁ d₂ : Nat} {t : Ty}
    {a : Arg CompileVar t} {v : Arg ⟨Ty.Interp, L, F⟩ t}
    (hle : d₁ ≤ d₂) (hfb : ∀ i : Slot, i.toNat < d₁ → Boxed.frameGet f₂ i = Boxed.frameGet f₁ i)
    (h : Arg.Forall₂ (ValRel P f₁ d₁) t a v) : Arg.Forall₂ (ValRel P f₂ d₂) t a v :=
  (argsForall_frameBelow hle hfb (ts := [t]) (args := (a, ())) (vs := (v, ())) ⟨h, trivial⟩).1

theorem runMat2 {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ : Ty}
    {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂}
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

theorem runBin {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ : Ty}
    {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂} {f : Slot → Slot → Instr}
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

theorem runTri {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth tmp : Nat} {t₁ t₂ t₃ : Ty}
    {a : Arg CompileVar t₁} {b : Arg CompileVar t₂} {c : Arg CompileVar t₃}
    {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂} {vc : Arg ⟨Ty.Interp, L, F⟩ t₃}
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

abbrev OpOk (P : Boxed.Prog) (s : Boxed.State) (depth dst len : Nat) {ts : List Ty}
    (Q : vars Ty.Interp ts → Prop) : Prop :=
  Eventually (Boxed.stepWp P) (fun s' =>
    OpPost s s' len depth s.m ∧ ∃ res, SlotsMatch s'.frame dst res ∧ Q res) s

abbrev Next1 (s : Boxed.State) (dst : Nat) (v : UInt64) : Boxed.State :=
  { s with pc := s.pc + 1, frame := Boxed.frameSet s.frame (UInt16.ofNat dst) v }

abbrev Next2 (s : Boxed.State) (dst : Nat) (v0 v1 : UInt64) : Boxed.State :=
  { s with
    pc := s.pc + 1
    frame := Boxed.frameSet (Boxed.frameSet s.frame (UInt16.ofNat dst) v0)
      (UInt16.ofNat (dst + 1)) v1 }

section RunOps
variable {L : List Ty → Type} {F : List Ty → List Ty → Type}
variable {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
variable (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hfl : s.frame.length ≤ 65536)
include hsz hdd hfl

theorem runUn1 {t tR : Ty} {a : Arg CompileVar t} {va : Arg ⟨Ty.Interp, L, F⟩ t}
    {f : Slot → Instr}
    {vR : UInt64} {r : tR.Interp} {Q : vars Ty.Interp [tR] → Prop}
    (hdt : dst + 1 ≤ tmp) (hms : (emitUnMat tmp a f).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitUnMat tmp a f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hi : ∀ s1 : Boxed.State, Boxed.frameGet s1.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.instrWp P s1 (f (materializeArg tmp a).1) (· = Next1 s1 dst vR))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    OpOk P s depth dst (emitUnMat tmp a f).1.length Q := by
  simp only [emitUnMat, List.length_append, List.length_singleton] at hms hslice ⊢
  refine (materializeArg_sound hsz (by omega) hms hfl (codeSliceAt_append_left hslice) ha).trans ?_
  rintro s1 ⟨hp1, _, hga⟩
  have hsl : CodeSliceAt P.code s1.pc.toNat [f (materializeArg tmp a).1] := by
    rw [hp1.pcEq]; exact codeSliceAt_append_right hslice
  have htmp : tmp ≤ s.frame.length := Nat.le_trans (materializeArg_ge tmp a) hms
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp1.frameLen]; omega) (by rw [hp1.frameLen]; exact hfl) (hi s1 hga)).mono ?_
  rintro s2 ⟨hp2, hg2⟩
  exact ⟨(hp1.weaken (by omega)).trans (hp1.memEq ▸ hp2),
    (r, ()), ⟨hg2.trans henc.symm, trivial⟩, hq⟩

theorem runBin1 {t₁ t₂ tR : Ty} {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂} {f : Slot → Slot → Instr}
    {vR : UInt64} {r : tR.Interp} {Q : vars Ty.Interp [tR] → Prop}
    (hdt : dst + 1 ≤ tmp) (hms : (emitBinMat tmp a b f).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBinMat tmp a b f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hi : ∀ s2 : Boxed.State, Boxed.frameGet s2.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s2.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.instrWp P s2
        (f (materializeArg tmp a).1 (materializeArg (materializeArg tmp a).2.2 b).1)
        (· = Next1 s2 dst vR))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    OpOk P s depth dst (emitBinMat tmp a b f).1.length Q := by
  have ht := emitBinMat_ge tmp a b f
  refine (runBin hsz (by omega) hms hfl hslice ha hb).trans ?_
  rintro s2 ⟨hp2, hga, hgb, hsl⟩
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp2.frameLen]; omega) (by rw [hp2.frameLen]; exact hfl) (hi s2 hga hgb)).mono ?_
  rintro s3 ⟨hp3, hg3⟩
  exact ⟨by simpa [emitBinMat, List.length_append, Nat.add_assoc] using hp2.trans (hp2.memEq ▸ hp3),
    (r, ()), ⟨hg3.trans henc.symm, trivial⟩, hq⟩

theorem runBin2 {t₁ t₂ t0 t1 : Ty} {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂} {f : Slot → Slot → Instr}
    {v0 v1 : UInt64} {r0 : t0.Interp} {r1 : t1.Interp} {Q : vars Ty.Interp [t0, t1] → Prop}
    (hdt : dst + 2 ≤ tmp) (hms : (emitBinMat tmp a b f).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBinMat tmp a b f).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t₁ a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t₂ b vb)
    (hi : ∀ s2 : Boxed.State, Boxed.frameGet s2.frame (materializeArg tmp a).1 = encTy va.eval →
      Boxed.frameGet s2.frame (materializeArg (materializeArg tmp a).2.2 b).1 = encTy vb.eval →
      Boxed.instrWp P s2
        (f (materializeArg tmp a).1 (materializeArg (materializeArg tmp a).2.2 b).1)
        (· = Next2 s2 dst v0 v1))
    (he0 : encTy r0 = v0) (he1 : encTy r1 = v1) (hq : Q (r0, r1, ())) :
    OpOk P s depth dst (emitBinMat tmp a b f).1.length Q := by
  have ht := emitBinMat_ge tmp a b f
  refine (runBin hsz (by omega) hms hfl hslice ha hb).trans ?_
  rintro s2 ⟨hp2, hga, hgb, hsl⟩
  refine (ev_step2_dst (depth := depth) hsz hsl hdd
    (by rw [hp2.frameLen]; omega) (by rw [hp2.frameLen]; exact hfl) (hi s2 hga hgb)).mono ?_
  rintro s3 ⟨hp3, hg0, hg1⟩
  exact ⟨by simpa [emitBinMat, List.length_append, Nat.add_assoc] using hp2.trans (hp2.memEq ▸ hp3),
    (r0, r1, ()), ⟨hg0.trans he0.symm, hg1.trans he1.symm, trivial⟩, hq⟩

theorem runTri1 {t₁ t₂ t₃ tR : Ty} {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {c : Arg CompileVar t₃} {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂}
    {vc : Arg ⟨Ty.Interp, L, F⟩ t₃} {f : Slot → Slot → Slot → Instr} {vR : UInt64} {r : tR.Interp}
    {Q : vars Ty.Interp [tR] → Prop}
    (hdt : dst + 1 ≤ tmp) (hms : (emitTriMat tmp a b c f).2 ≤ s.frame.length)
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
        (· = Next1 s3 dst vR))
    (henc : encTy r = vR) (hq : Q (r, ())) :
    OpOk P s depth dst (emitTriMat tmp a b c f).1.length Q := by
  have ht := emitTriMat_ge tmp a b c f
  refine (runTri hsz (by omega) hms hfl hslice ha hb hc).trans ?_
  rintro s3 ⟨hp3, hga, hgb, hgc, hsl⟩
  refine (ev_step1_dst (depth := depth) hsz hsl hdd
    (by rw [hp3.frameLen]; omega) (by rw [hp3.frameLen]; exact hfl) (hi s3 hga hgb hgc)).mono ?_
  rintro s4 ⟨hp4, hg4⟩
  exact ⟨by simpa [emitTriMat, List.length_append, Nat.add_assoc] using hp3.trans (hp3.memEq ▸ hp4),
    (r, ()), ⟨hg4.trans henc.symm, trivial⟩, hq⟩

theorem runTri2 {t₁ t₂ t₃ t0 t1 : Ty} {a : Arg CompileVar t₁} {b : Arg CompileVar t₂}
    {c : Arg CompileVar t₃} {va : Arg ⟨Ty.Interp, L, F⟩ t₁} {vb : Arg ⟨Ty.Interp, L, F⟩ t₂}
    {vc : Arg ⟨Ty.Interp, L, F⟩ t₃} {f : Slot → Slot → Slot → Instr}
    {v0 v1 : UInt64} {r0 : t0.Interp} {r1 : t1.Interp} {Q : vars Ty.Interp [t0, t1] → Prop}
    (hdt : dst + 2 ≤ tmp) (hms : (emitTriMat tmp a b c f).2 ≤ s.frame.length)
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
        (· = Next2 s3 dst v0 v1))
    (he0 : encTy r0 = v0) (he1 : encTy r1 = v1) (hq : Q (r0, r1, ())) :
    OpOk P s depth dst (emitTriMat tmp a b c f).1.length Q := by
  have ht := emitTriMat_ge tmp a b c f
  refine (runTri hsz (by omega) hms hfl hslice ha hb hc).trans ?_
  rintro s3 ⟨hp3, hga, hgb, hgc, hsl⟩
  refine (ev_step2_dst (depth := depth) hsz hsl hdd
    (by rw [hp3.frameLen]; omega) (by rw [hp3.frameLen]; exact hfl) (hi s3 hga hgb hgc)).mono ?_
  rintro s4 ⟨hp4, hg0, hg1⟩
  exact ⟨by simpa [emitTriMat, List.length_append, Nat.add_assoc] using hp3.trans (hp3.memEq ▸ hp4),
    (r0, r1, ()), ⟨hg0.trans he0.symm, hg1.trans he1.symm, trivial⟩, hq⟩

end RunOps

theorem addizw_sext32i (a c : BitVec 32) :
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

theorem fitsInt32_sext32i {c : BitVec 64} (h : fitsInt32 c = true) :
    sext32i (Int32.ofBitVec (c.truncate 32)) = encTy (t := AluWidth.W64) c := by
  apply UInt64.eq_of_toBitVec_eq
  rw [sext32i_toBitVec]
  simpa [encTy] using (eq_of_beq h).symm

theorem fitsUInt32_toUInt64 {t : Ty} {c : t.Interp} (h : fitsUInt32 c = true) :
    (UInt32.ofNat c.toNat).toUInt64 = encTy c := by
  have hlt : c.toNat < 2 ^ 32 := of_decide_eq_true h
  apply UInt64.toNat.inj
  rw [encTy_toNat, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem encTy_alu (w : AluWidth) (v : BitVec w.bits) : encTy (t := w) v = encInt w v := by
  cases w with
  | W32 => exact encTy_u32 v
  | W64 => exact encTy_u64 v

theorem encTy_fp64 (v : BitVec 64) : encTy (t := FloatFmt.Fp64) v = ⟨v⟩ :=
  encTy_u64 v

theorem cmpiImm_of_fits {code : CmpCode} {w : AluWidth} {c : BitVec w.bits} {im : UInt32}
    (h : fitsCmpImm code w c = some im) : cmpiImm code w im = encInt w c := by
  cases w
  · cases h
    exact UInt64.toNat.inj (by grind [cmpiImm, interpCmpiImm, encInt_toNat, c.isLt])
  · simp only [fitsCmpImm] at h
    split at h <;> split at h <;> cases h
    · grind [cmpiImm, interpCmpiImm, fitsInt32_sext32i, UInt32.toInt32_ofBitVec, encTy_u64]
    · exact UInt64.toNat.inj (by grind [cmpiImm, interpCmpiImm, encInt_toNat, fitsUInt32])

theorem bv1_ofBool_eq (c : BitVec 1) : BitVec.ofBool (c == 1#1) = c := by
  rcases BitVec.eq_zero_or_eq_one c with rfl | rfl <;> decide

theorem encTy_bool_eq_encBool (c : BitVec 1) :
    encTy (t := .bool) c = encBool (c == 1#1) := by
  rcases BitVec.eq_zero_or_eq_one c with rfl | rfl <;> decide

theorem emitEq_sound_aux {code : CmpCode} {t : Ty} (hc : code = 0 ∨ code = 1)
    (a b : t.Interp) :
    interpCmpW code .W64 (encTy a) (encTy b) =
      encTy (t := .bool)
        (if code = 0 then .ofBool (a = b) else .ofBool (a ≠ b)) := by
  rcases hc with rfl | rfl <;> by_cases h : a = b
  · subst h
    simp only [interpCmpW, interpCmpU64, interpCmpBool, beq_self_eq_true, ↓reduceIte,
      decide_true]; rfl
  · simp only [interpCmpW, interpCmpU64, interpCmpBool,
      beq_eq_false_iff_ne.mpr (fun he => h (encTy_inj he)), ↓reduceIte, decide_eq_false h]; rfl
  · subst h
    simp only [interpCmpW, interpCmpU64, interpCmpBool, bne_self_eq_false,
      show ((1 : CmpCode) == 0) = false by decide, show ((1 : CmpCode) == 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right (show (1 : CmpCode) ≠ 0 by decide),
      ne_eq, not_true_eq_false, decide_false]; rfl
  · simp only [interpCmpW, interpCmpU64, interpCmpBool,
      bne_iff_ne.mpr (fun he => h (encTy_inj he)),
      show ((1 : CmpCode) == 0) = false by decide, show ((1 : CmpCode) == 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right (show (1 : CmpCode) ≠ 0 by decide),
      decide_eq_true_eq.mpr h]; rfl

theorem u8_shiftImm_mask {w : AluWidth} (c : BitVec w.bits) :
    c.toNat.toUInt8.toUInt64 &&& (if w == .W64 then 63 else 31) =
      encInt w c &&& (if w == .W64 then 63 else 31) := by
  have hm : (if w == .W64 then (63 : UInt64) else 31).toNat =
      2 ^ (if w == .W64 then 6 else 5) - 1 := by cases w <;> decide
  have hd : 2 ^ (if w == .W64 then 6 else 5) ∣ 256 := by cases w <;> decide
  apply UInt64.toNat.inj
  simp [-beq_iff_eq, encInt_toNat, hm, Nat.mod_mod_of_dvd c.toNat hd]

section RunOps
variable {L : List Ty → Type} {F : List Ty → List Ty → Type}
variable {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat}
variable (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hfl : s.frame.length ≤ 65536)
include hsz hdd hfl

theorem runBitImm {t : Ty} {opR : Slot → Slot → Slot → HotOp}
    {opI : Slot → Slot → UInt32 → HotOp}
    {bvOp : t.Interp → t.Interp → t.Interp} {u64Op : UInt64 → UInt64 → UInt64}
    {a b : Arg CompileVar t} {va vb : Arg ⟨Ty.Interp, L, F⟩ t} {Q : vars Ty.Interp [t] → Prop}
    (hdt : dst + [t].length ≤ tmp)
    (hms : (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t b vb)
    (hR : ∀ s2 sa sb, Boxed.hotWp P s2 (opR (UInt16.ofNat dst) sa sb)
      (· = Next1 s2 dst (u64Op (Boxed.frameGet s2.frame sa) (Boxed.frameGet s2.frame sb))))
    (hI : ∀ s1 sa im, Boxed.hotWp P s1 (opI (UInt16.ofNat dst) sa im)
      (· = Next1 s1 dst (u64Op (Boxed.frameGet s1.frame sa) im.toUInt64)))
    (henc : ∀ x y : t.Interp, u64Op (encTy x) (encTy y) = encTy (bvOp x y))
    (hq : Q (bvOp va.eval vb.eval, ())) :
    OpOk P s depth dst (emitBitImm (UInt16.ofNat dst) tmp opR opI a b).1.length Q := by
  cases b with
  | imm c =>
    cases hb; simp only [emitBitImm] at hms hslice ⊢
    by_cases hfit : fitsUInt32 c = true <;>
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
    · exact runUn1 (vR := u64Op (encTy va.eval) (UInt32.ofNat c.toNat).toUInt64)
        hsz hdd hfl hdt hms hslice ha
        (fun s1 hga => by rw [Boxed.instrWp, ← hga]; exact hI s1 _ _)
        (by rw [Arg.eval, ← henc, fitsUInt32_toUInt64 hfit]) hq
    · exact runBin1 (vR := u64Op (encTy va.eval) (encTy c)) hsz hdd hfl hdt hms hslice ha (.imm c)
        (fun s2 hga hgb => by
          rw [Arg.eval] at hgb; rw [Boxed.instrWp, ← hga, ← hgb]; exact hR s2 _ _)
        (by rw [Arg.eval]; exact (henc ..).symm) hq
  | var _ =>
    simp only [emitBitImm] at hms hslice ⊢
    exact runBin1 (vR := u64Op (encTy va.eval) (encTy vb.eval)) hsz hdd hfl hdt hms hslice ha hb
      (fun s2 hga hgb => by rw [Boxed.instrWp, ← hga, ← hgb]; exact hR s2 _ _)
      (henc ..).symm hq

theorem runEqOp {code : CmpCode} {t : Ty} {a b : Arg CompileVar t}
    {va vb : Arg ⟨Ty.Interp, L, F⟩ t}
    {Q : vars Ty.Interp [.bool] → Prop}
    (hc : code = 0 ∨ code = 1) (hdt : dst + [Ty.bool].length ≤ tmp)
    (hms : (emitEqOp code (UInt16.ofNat dst) tmp a b).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitEqOp code (UInt16.ofNat dst) tmp a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) t a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) t b vb)
    (hq : Q (if code = 0 then .ofBool (va.eval = vb.eval)
             else .ofBool (va.eval ≠ vb.eval), ())) :
    OpOk P s depth dst (emitEqOp code (UInt16.ofNat dst) tmp a b).1.length Q := by
  cases b with
  | imm c =>
    cases hb; simp only [emitEqOp] at hms hslice ⊢
    by_cases hfit : fitsUInt32 c = true <;>
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hms hslice ⊢
    · exact runUn1 hsz hdd hfl hdt hms hslice ha
        (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
        (by
          have hci : cmpiImm code .W64 (UInt32.ofNat c.toNat) = encTy c := by
            rcases hc with rfl | rfl <;> exact fitsUInt32_toUInt64 hfit
          rw [hci]; exact (emitEq_sound_aux hc va.eval c).symm) hq
    · exact runBin1 hsz hdd hfl hdt hms hslice ha (.imm c)
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (emitEq_sound_aux hc va.eval c).symm hq
  | var _ =>
    simp only [emitEqOp] at hms hslice ⊢
    exact runBin1 hsz hdd hfl hdt hms hslice ha hb
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb])
      (emitEq_sound_aux hc va.eval vb.eval).symm hq

theorem runCmpInt (c : CmpOp) {w : AluWidth} {a b : Arg CompileVar w}
    {va vb : Arg ⟨Ty.Interp, L, F⟩ w} {Q : vars Ty.Interp [.bool] → Prop}
    (hdt : dst + [Ty.bool].length ≤ tmp)
    (hms : (emitCmpInt c.toCode (UInt16.ofNat dst) tmp w a b).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitCmpInt c.toCode (UInt16.ofNat dst) tmp w a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) w a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) w b vb)
    (hq : Q (BitVec.ofBool (interpCmp c va.eval vb.eval), ())) :
    OpOk P s depth dst (emitCmpInt c.toCode (UInt16.ofNat dst) tmp w a b).1.length Q := by
  have henc (x y : BitVec w.bits) :
      encTy (t := .bool) (BitVec.ofBool (interpCmp c x y)) =
        interpCmpW c.toCode w (encInt w x) (encInt w y) := by
    rw [interpCmpW_eq_interpCmp, encTy_encBool]
  cases b with
  | imm m =>
    cases hb; simp only [emitCmpInt] at hms hslice ⊢
    cases hfit : fitsCmpImm c.toCode w m with
    | some im =>
      simp only [hfit] at hms hslice ⊢
      exact runUn1 hsz hdd hfl hdt hms hslice ha
        (fun _ hga => by simp only [Boxed.instrWp, Boxed.hotWp, hga]; rfl)
        (by rw [encTy_alu, cmpiImm_of_fits hfit]; exact henc va.eval m) hq
    | none =>
      simp only [hfit] at hms hslice ⊢
      exact runBin1 hsz hdd hfl hdt hms hslice ha (.imm m)
        (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
        (by rw [Arg.eval, encTy_alu, encTy_alu]; exact henc va.eval m) hq
  | var _ =>
    simp only [emitCmpInt] at hms hslice ⊢
    exact runBin1 hsz hdd hfl hdt hms hslice ha hb
      (fun _ hga hgb => by simp only [Boxed.instrWp, Boxed.hotWp, hga, hgb]; rfl)
      (by rw [encTy_alu, encTy_alu]; exact henc va.eval vb.eval) hq

theorem runAddSub (isSub : Bool) {w : AluWidth} {a b : Arg CompileVar w}
    {va vb : Arg ⟨Ty.Interp, L, F⟩ w} {Q : vars Ty.Interp [w] → Prop}
    (hdt : dst + [Ty.bits (.data (.alu w))].length ≤ tmp)
    (hms : (emitAddSub isSub (UInt16.ofNat dst) tmp w a b).2 ≤ s.frame.length)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitAddSub isSub (UInt16.ofNat dst) tmp w a b).1)
    (ha : Arg.Forall₂ (ValRel P s.frame depth) w a va)
    (hb : Arg.Forall₂ (ValRel P s.frame depth) w b vb)
    (hq : Q (if isSub then va.eval - vb.eval else va.eval + vb.eval, ())) :
    OpOk P s depth dst (emitAddSub isSub (UInt16.ofNat dst) tmp w a b).1.length Q := by
  cases w <;> cases isSub <;> cases hb <;>
    simp only [emitAddSub, Bool.false_eq_true, ↓reduceIte] at hms hslice hq ⊢
  all_goals try (split at hms <;> first
    | rw [ite_eq_left ‹fitsInt32 _ = true›] at hslice ⊢
    | rw [ite_eq_right ‹¬fitsInt32 _ = true›] at hslice ⊢)
  all_goals first
    | exact runUn1 hsz hdd hfl hdt hms hslice ha (fun s1 hga => congrArg (Next1 s1 dst) (by
        rw [hga]; try rw [BitVec.sub_eq_add_neg]
        try rw [fitsInt32_sext32i ‹fitsInt32 _ = true›]
        first | exact addizw_sext32i _ _
              | exact UInt64.eq_of_toBitVec_eq (by simp [encTy_u64, encInt, Arg.eval]))) rfl hq
    | exact runBin1 hsz hdd hfl hdt hms hslice ha (by constructor <;> assumption)
        (fun s2 hga hgb => congrArg (Next1 s2 dst) (by
          rw [hga, hgb]
          first | exact encInt_u32_add _ _ | exact encInt_u32_sub _ _
                | exact UInt64.eq_of_toBitVec_eq (by simp [encTy_u64, encInt, Arg.eval]))) rfl hq

end RunOps

theorem emitOp_sound {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State} {depth dst tmp : Nat} {as ts : List Ty}
    (op : Op as ts) {args : vars (Arg CompileVar) as} {vs : vars (Arg ⟨Ty.Interp, L, F⟩) as}
    {Q : vars Ty.Interp ts → Prop}
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + ts.length ≤ tmp)
    (hms : (emitOp dst tmp op args).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitOp dst tmp op args).1)
    (hrel : Args.Forall₂ (ValRel P s.frame depth) as args vs)
    (hwp : op.Wp (evalArgs vs) Q) :
    OpOk P s depth dst (emitOp dst tmp op args).1.length Q := by
  rcases op with ⟨op⟩
  dsimp only [Op.Wp] at hwp
  cases op with
  | const c =>
    refine (ev_step1_dst hsz hslice hdd (by simp only [emitOp] at hms; omega) hfl rfl).mono
      fun s' ⟨hp, hg⟩ => ⟨hp, (c, ()), ⟨hg, trivial⟩, hwp⟩
  | add | sub =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    first | exact runAddSub hsz hdd hfl false hdt hms hslice hrel.1 hrel.2.1 hwp
          | exact runAddSub hsz hdd hfl true hdt hms hslice hrel.1 hrel.2.1 hwp
  | @mul w =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    cases w <;> exact runBin1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by rw [Boxed.instrWp, Boxed.hotWp, hga, hgb])
      (by simp [encTy_u32, encInt_u32_mul, encTy_toNat, ← UInt64.toNat_inj]) hwp
  | @neg w =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨_, ⟨⟩⟩
    cases a with
    | imm c =>
      cases hrel.1
      refine (ev_step1_dst hsz hslice hdd (by simp only [emitOp] at hms; omega) hfl rfl).mono
        fun s' ⟨hp, hg⟩ => ⟨hp, (-c, ()), ⟨hg, trivial⟩, hwp⟩
    | var _ =>
      cases w <;> exact runBin1 hsz hdd hfl hdt hms hslice (.imm 0) hrel.1
        (fun _ hga hgb => by rw [Boxed.instrWp, Boxed.hotWp, hga, hgb])
        (by simp [Arg.eval, encTy_u32, encInt_u32_sub, encTy_u64, encInt_u64_sub]) hwp
  | @umulx w | @smulx w =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have hu := interpUmulw_eq w va.eval vb.eval
    have hs := interpSmulw_eq w (encInt w va.eval) (encInt w vb.eval)
    rw [decInt_encInt, decInt_encInt] at hs
    exact runBin2 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by first
        | rw [Boxed.instrWp, Boxed.hotWp, hga, hgb] | rw [Boxed.instrWp, Boxed.slowWp, hga, hgb])
      (by grind [encTy_alu, BitVec.ofInt_mul])
      (by simp only [encTy_alu, hu, hs, umulHi, smulHi] <;> (congr 1 <;> grind)) hwp
  | udiv | urem | sdiv | srem | rotl | rotr =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    exact runBin1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by rw [Boxed.instrWp, Boxed.slowWp, hga, hgb])
      (by simp only [encTy_alu, encInt_udiv, encInt_urem, interpSdiv_eq, interpSrem_eq,
        interpRotl_eq, interpRotr_eq, decInt_encInt]) hwp
  | @shl w | @lshr w | @ashr w =>
    rcases args with ⟨_, b, ⟨⟩⟩; rcases vs with ⟨va, _, ⟨⟩⟩
    cases b with
    | imm c =>
      cases hrel.2.1
      exact runUn1 hsz hdd hfl hdt hms hslice hrel.1
        (fun _ hga => by rw [Boxed.instrWp, Boxed.hotWp, hga])
        (by
          have hm := u8_shiftImm_mask c
          rw [encTy_alu, encTy_alu]; dsimp only [Arg.eval]
          cases w <;> simp only [interpSlli, interpSrli, interpSrai, interpAshr32, interpAshr64,
            beq_self_eq_true, show (AluWidth.W32 == AluWidth.W64) = false by decide,
            Bool.false_eq_true, ↓reduceIte, AluWidth.bits, AluWidth.bytes] at hm ⊢
          all_goals rw [hm]; first
            | rw [encInt_u32_shl_mask31] | rw [u64_shl_and63, encInt_u64_shl]
            | rw [encInt_u32_lshr_mask31] | rw [u64_shr_and63, encInt_u64_lshr]
            | rw [← interpAshr32, interpAshr32_eq]
            | (have h := interpAshr64_eq va.eval c
               simp only [interpAshr64, Arg.eval] at h; rw [h])) hwp
    | var _ =>
      cases w <;> exact runBin1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
        (fun _ hga hgb => by rw [Boxed.instrWp, Boxed.hotWp, hga, hgb])
        (by simp [encTy_u32, encTy_u64, AluWidth.bits, AluWidth.bytes, encInt_u32_shl_mask31,
          u64_shl_and63, encInt_u64_shl, encInt_u32_lshr_mask31, u64_shr_and63, encInt_u64_lshr,
          interpAshr32_eq, interpAshr64_eq]) hwp
  | and | or | xor =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    refine runBitImm hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ hwp
    first | exact encTy_and | exact encTy_or | exact encTy_xor
  | fadd | fsub | fmul | fdiv =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨r, heq, hqr⟩ := by first
      | exact floatAdd_packOrQNaN _ va.eval vb.eval hwp
      | exact floatSub_packOrQNaN _ va.eval vb.eval hwp
      | exact floatMul_packOrQNaN _ va.eval vb.eval hwp
      | exact floatDiv_packOrQNaN _ va.eval vb.eval hwp
    exact runBin1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1 (fun _ hga hgb => by
      simp [Boxed.instrWp, Boxed.interpFp, hga, hgb, encTy, interpFpBin]) heq.symm hqr
  | ffma =>
    rcases args with ⟨_, _, _, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨r, heq, hqr⟩ := floatFma_packOrQNaN _ va.eval vb.eval vc.eval hwp
    exact runTri1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1 hrel.2.2.1 (fun _ hga hgb hgc => by
      simp [Boxed.instrWp, Boxed.interpFp, hga, hgb, hgc, encTy]) heq.symm hqr
  | fsqrt | exts | truncd | ftosi | ftoui =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    obtain ⟨r, heq, hqr⟩ := by first
      | exact floatSqrt_packOrQNaN _ va.eval hwp
      | exact floatCvt_exts_packOrQNaN va.eval (Q := fun r => Q (r, ())) hwp
      | exact floatCvt_truncd_packOrQNaN va.eval (Q := fun r => Q (r, ())) hwp
      | exact fpToSi_truncTo _ _ va.eval (Q := fun r => Q (r, ())) hwp
      | exact fpToUi_truncTo _ _ va.eval (Q := fun r => Q (r, ())) hwp
    exact runUn1 hsz hdd hfl hdt hms hslice hrel.1 (fun _ hga => by
      first | (simp [Boxed.instrWp, Boxed.interpFp, hga, encTy]; done)
            | simp [Boxed.instrWp, Boxed.interpFp, hga, encTy, interpFpUn]) heq.symm hqr
  | @fneg f | @fabs f =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨_, ⟨⟩⟩
    exact runUn1 hsz hdd hfl hdt hms hslice hrel.1
      (fun _ hga => by dsimp only [Boxed.instrWp, Boxed.interpFp]; rw [hga])
      (by cases f <;> first
        | exact (floatNeg_fp32_eq _).symm | exact (floatAbs_fp32_eq _).symm
        | (rw [encTy_fp64, encTy_fp64]
           first | exact (floatNeg_fp64_eq _).symm | exact (floatAbs_fp64_eq _).symm)) hwp
  | sitof | uitof | clz | ctz | popcnt =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact runUn1 hsz hdd hfl hdt hms hslice hrel.1
      (fun _ hga => by first
        | rw [Boxed.instrWp, Boxed.slowWp, hga]
        | (dsimp only [Boxed.instrWp, Boxed.interpFp]; rw [hga]))
      (by first
        | exact (siToFp_eq _ _ va.eval).symm | exact (uiToFp_eq _ _ va.eval).symm
        | simp [encTy_alu, interpClz, interpCtz, interpPopcnt]) hwp
  | @sext w₁ w₂ | @zext w₁ w₂ =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    cases w₁ <;> cases w₂
    all_goals first
    | exact runUn1 hsz hdd hfl hdt hms hslice hrel.1
        (fun _ hga => by rw [Boxed.instrWp, Boxed.hotWp, hga])
        (by first
          | (simp [interpExtNarrow_eq_extendLoadedLane, encTy_u64, extendLoadedLane, encTy_toNat]
             done)
          | exact UInt64.toNat.inj (by
              rw [show (0xffffffff : UInt32).toUInt64 = 0xffffffff from rfl, u64_and_fff_toNat]
              grind [encTy_toNat, BitVec.signExtend_eq_setWidth_of_le])) hwp
    | (refine (emitCopyTo_sound hsz (by simp only [emitOp] at hms; omega) hfl hslice hrel.1).mono
          fun s' ⟨hp, hg⟩ => ⟨hp.weaken hdd, (_, ()), ⟨hg.trans ?_, trivial⟩, hwp⟩
       exact UInt64.toNat.inj (by grind [encTy_toNat, BitVec.signExtend_eq_setWidth_of_le]))
  | eq | ne =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    first | exact runEqOp hsz hdd hfl (.inl rfl) hdt hms hslice hrel.1 hrel.2.1 hwp
          | exact runEqOp hsz hdd hfl (.inr rfl) hdt hms hslice hrel.1 hrel.2.1 hwp
  | ult | ule | ugt | uge | slt | sle | sgt | sge =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    first
    | exact runCmpInt hsz hdd hfl .ult hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .ule hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .ugt hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .uge hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .slt hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .sle hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .sgt hdt hms hslice hrel.1 hrel.2.1 hwp
    | exact runCmpInt hsz hdd hfl .sge hdt hms hslice hrel.1 hrel.2.1 hwp
  | feq | fne | funo | flt | fle | fgt | fge =>
    rcases args with ⟨_, _, ⟨⟩⟩; rcases vs with ⟨_, _, ⟨⟩⟩
    exact runBin1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1
      (fun _ hga hgb => by dsimp only [Boxed.instrWp, Boxed.interpFp]; rw [hga, hgb])
      (by rw [encTy_encBool]; simp [encTy, floatCmp_eq]) hwp
  | copy =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨_, ⟨⟩⟩
    refine (emitCopyTo_sound hsz (by simp only [emitOp] at hms; omega) hfl hslice hrel.1).mono ?_
    rintro s' ⟨hp, hg⟩; exact ⟨hp.weaken hdd, (_, ()), ⟨hg, trivial⟩, hwp⟩
  | select =>
    rcases args with ⟨_, _, _, ⟨⟩⟩; rcases vs with ⟨vc, _, _, ⟨⟩⟩
    exact runTri1 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hgc hga hgb => by rw [Boxed.instrWp, Boxed.hotWp, hgc, hga, hgb])
      (by rcases BitVec.eq_zero_or_eq_one vc.eval with h | h <;>
        simp [h, encTy_bool_eq_encBool, encBool, Bool.toUInt64]) hwp
  | @addc w | @subb w =>
    rcases args with ⟨_, _, _, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    exact runTri2 hsz hdd hfl hdt hms hslice hrel.1 hrel.2.1 hrel.2.2.1
      (fun _ hga hgb hgc => by rw [Boxed.instrWp, Boxed.hotWp, hga, hgb, hgc])
      (by simp only [encTy_alu, encTy_bool_eq_encBool, interpAddc_eq, interpSubb_eq,
            bv1_ofBool_eq, addcSum, subbDiff] <;> (congr 1; cases w <;> grind))
      (by rw [encTy_encBool, encTy_bool_eq_encBool]
          simp only [encTy_alu, interpAddc_eq, interpSubb_eq, bv1_ofBool_eq,
            addcCarry, subbBorrow, boolOfBit1_ofBool]
          congr 1; cases w <;> grind) hwp

def embedMem {w : AddrWidth} (m : Mem w.bits) : Mem 64 :=
  fun k => if k.toNat < 2 ^ w.bits then m (k.truncate w.bits) else none

theorem addrWidth_bits_bounds (w : AddrWidth) :
    2 ^ 32 ≤ 2 ^ w.bits ∧ 2 ^ w.bits ≤ 2 ^ 64 := by
  cases w <;> decide

theorem embedMem_empty {w : AddrWidth} : embedMem (w := w) ∅ = ∅ := by
  funext k; simp [embedMem, Mem.empty, EmptyCollection.emptyCollection]

theorem embedMem_union {w : AddrWidth} (m₁ m₂ : Mem w.bits) :
    embedMem (m₁.union m₂) = (embedMem m₁).union (embedMem m₂) := by
  funext k; simp only [embedMem, Mem.union]; split <;> rfl

theorem embedMem_inter {w : AddrWidth} (m₁ m₂ : Mem w.bits) :
    embedMem (m₁.inter m₂) = (embedMem m₁).inter (embedMem m₂) := by
  funext k; simp only [embedMem, Mem.inter]; split <;> rfl

theorem embedMem_zeroExtend {w : AddrWidth} (m : Mem w.bits) (a : BitVec w.bits) :
    embedMem m (a.zeroExtend 64) = m a := by
  have h : (a.zeroExtend 64).toNat < 2 ^ w.bits := by
    simpa using Nat.lt_of_le_of_lt (Nat.mod_le a.toNat (2 ^ 64)) a.isLt
  simp only [embedMem, h, ↓reduceIte]
  cases w <;> simp

theorem embedMem_inter_empty {w : AddrWidth} {m₁ m₂ : Mem w.bits} (h : m₁.inter m₂ = ∅) :
    (embedMem m₁).inter (embedMem m₂) = ∅ := by
  rw [← embedMem_inter, h, embedMem_empty]

theorem inter_empty_of_embedMem {w : AddrWidth} {m₁ m₂ : Mem w.bits}
    (h : (embedMem m₁).inter (embedMem m₂) = ∅) : m₁.inter m₂ = ∅ :=
  funext fun a => by
    simpa [← embedMem_inter, embedMem_zeroExtend] using congrFun h (a.zeroExtend 64)

theorem embedMem_At {w : AddrWidth} {a : BitVec w.bits} {bs : List UInt8}
    (hb : a.toNat + bs.length ≤ 2 ^ w.bits) :
    embedMem (bs.At a) = bs.At (a.zeroExtend 64) := by
  funext k; cases w
  · simp only [embedMem, List.At, AddrWidth.bits, AddrWidth.bytes, AluWidth.bytes,
      Nat.reduceMul] at *
    by_cases h : (k - a.zeroExtend 64).toNat < bs.length
    · simp only [show k.toNat < 2 ^ 32 by bv_omega, ↓reduceIte]; congr 1; bv_omega
    · rw [show bs[(k - a.zeroExtend 64).toNat]? = none from List.getElem?_eq_none (by omega)]
      split <;> first | rfl | exact List.getElem?_eq_none (by bv_omega)
  · simp [embedMem, k.isLt]

theorem loadBytes_noWrap {w : AddrWidth} {m : Mem w.bits} {a : BitVec w.bits} {n : Nat}
    {bs : List UInt8} (htop : m (BitVec.allOnes w.bits) = none)
    (hld : m.loadBytes a n = some bs) : a.toNat + n ≤ 2 ^ w.bits :=
  Classical.byContradiction fun h => by
    have ha := a.isLt; have hg := Mem.loadBytes_getElem hld (2 ^ w.bits - 1 - a.toNat) (by omega)
    simp [show a + .ofNat w.bits (2 ^ w.bits - 1 - a.toNat) = .allOnes w.bits by
      cases w <;> simp only [AddrWidth.bits, AddrWidth.bytes, AluWidth.bytes, Nat.reduceMul] at *
        <;> exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; bv_omega), htop] at hg

theorem embedMem_loadBytes {w : AddrWidth} {m : Mem w.bits} {a : BitVec w.bits} {n : Nat}
    {bs : List UInt8} (htop : m (BitVec.allOnes w.bits) = none)
    (hld : m.loadBytes a n = some bs) :
    (embedMem m).loadBytes (a.zeroExtend 64) n = some bs := by
  have hb := loadBytes_noWrap htop hld
  rw [← hld]; unfold Mem.loadBytes; congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have heq : a.zeroExtend 64 + .ofNat 64 i = (a + .ofNat w.bits i).zeroExtend 64 := by
    cases w <;> simp only [AddrWidth.bits, AddrWidth.bytes, AluWidth.bytes, Nat.reduceMul] at *
      <;> exact BitVec.eq_of_toNat_eq (by bv_omega)
  simp only [Mem.get?, heq, embedMem_zeroExtend]

theorem embedMem_storeBytes {w : AddrWidth} (m : Mem w.bits) {a : BitVec w.bits} {bs : List UInt8}
    (hb : a.toNat + bs.length ≤ 2 ^ w.bits) :
    embedMem (m.storeBytes a bs) = (embedMem m).storeBytes (a.zeroExtend 64) bs := by
  rw [Mem.storeBytes, Mem.storeBytes, embedMem_union, embedMem_At hb]

theorem setWidth_zeroExtend_eq {aW w : AddrWidth} {a : BitVec aW.bits}
    (ha : a.toNat < 2 ^ w.bits) :
    (a.setWidth w.bits).zeroExtend 64 = a.zeroExtend 64 :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt ha])

theorem emitMemOp_sound {w : AddrWidth} {L : List Ty → Type} {F : List Ty → List Ty → Type}
    {P : Boxed.Prog} {s : Boxed.State}
    {romem m : Mem w.bits} {depth dst tmp : Nat} {as ts : List Ty}
    (op : MemOp as ts) {args : vars (Arg CompileVar) as} {vs : vars (Arg ⟨Ty.Interp, L, F⟩) as}
    {Q : Body.State w → vars Ty.Interp ts → Prop}
    (hro : s.romem = embedMem romem) (hm : s.m = embedMem m)
    (hroTop : romem (BitVec.allOnes w.bits) = none)
    (hmTop : m (BitVec.allOnes w.bits) = none)
    (hsz : P.code.size < 2 ^ 32) (hdd : depth ≤ dst) (hdt : dst + ts.length ≤ tmp)
    (hms : (emitMemOp dst tmp op args).2 ≤ s.frame.length) (hfl : s.frame.length ≤ 65536)
    (hdisj : s.romem.inter s.m = ∅)
    (hslice : CodeSliceAt P.code s.pc.toNat (emitMemOp dst tmp op args).1)
    (hrel : Args.Forall₂ (ValRel P s.frame depth) as args vs)
    (hwp : MemOp.Wp romem m op (evalArgs vs) (fun m' r => Q ⟨m'⟩ r)) :
    Eventually (Boxed.stepWp P) (fun s' =>
      ∃ m' : Mem w.bits, s'.m = embedMem m' ∧
        OpPost s s' (emitMemOp dst tmp op args).1.length depth s'.m ∧
        (∀ k, k ∈ m' → k ∈ m) ∧ ∃ r, SlotsMatch s'.frame dst r ∧ Q ⟨m'⟩ r) s := by
  rcases op with ⟨op⟩
  dsimp only [MemOp.Wp] at hwp
  cases op with
  | load mW dstW ext =>
    rcases args with ⟨a, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    obtain ⟨ha, bs, hld, hQ⟩ := hwp
    have hze := setWidth_zeroExtend_eq ha
    have hload : (s.romem.union s.m).loadBytes (va.eval.zeroExtend 64) mW.bytes = some bs :=
      hld.elim
        (fun h => Mem.loadBytes_union_right (hm ▸ hze ▸ embedMem_loadBytes hmTop h))
        (fun h => Mem.loadBytes_union_left_of_disjoint hdisj
          (hro ▸ hze ▸ embedMem_loadBytes hroTop h))
    have haddr0 : Boxed.dispAddr (encTy va.eval) 0 = va.eval.zeroExtend 64 := by
      simp [Boxed.dispAddr, encTy, sext32i_toBitVec, BitVec.zeroExtend]
    have hml : Boxed.memLoad (s.romem.union s.m) (Boxed.dispAddr (encTy va.eval) 0) mW.bytes =
        some (UInt64.ofNat (Nat.ofBytes bs)) := by
      rw [haddr0]; simp only [Boxed.memLoad, hload]
    have hrawLt : Nat.ofBytes bs < 2 ^ mW.bits := by
      have := Nat.ofBytes_lt bs; rwa [Mem.loadBytes_length hload] at this
    have hmW_le : mW.bits ≤ 64 := by
      rcases mW with ⟨w⟩
      cases w <;> decide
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
      rcases mW with ⟨w⟩
      cases w <;> exact ⟨_, by simpa [hp1.romemEq, hp1.memEq, hva, MemWidth.bytes] using hml, rfl⟩
    refine (ev_step1_dst (depth := depth) hsz hslLd hdd
      (by rw [hp1.frameLen]; omega) (by rw [hp1.frameLen]; exact hfl) hldInstr).trans ?_
    rintro s2 ⟨hp2, hg2⟩
    by_cases hc : (ext == .zext && decide (mW.bytes ≤ dstW.bytes)) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hmem2 : s2.m = s.m := hp2.memEq.trans hp1.memEq
      refine .done ⟨m, hmem2.trans hm,
        by simpa [hmem2] using (hp1.weaken (by omega)).trans (hp1.memEq ▸ hp2),
        fun _ hk => hk, (_, ()), ⟨?_, trivial⟩, hQ⟩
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
      refine ⟨m, hmem3.trans hm,
        by simpa [hmem3, Nat.add_assoc] using
          hp12.trans ((hp2.memEq.trans hp1.memEq) ▸ hp3),
        fun _ hk => hk, (_, ()), ⟨?_, trivial⟩, hQ⟩
      rw [hg3, hg2, interpExtNarrow_eq_extendLoadedLane]
      rcases dstW with ⟨dw⟩; cases dw
      all_goals
        first | rw [encTy_u32] | rw [encTy_u64]
        congr 1
        rcases mW with ⟨mw⟩
        cases mw <;> cases ext
        all_goals
          simp [extendLoadedLane,
            MemWidth.bits, MemWidth.bytes, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt hraw64, dataWidthToAlu, memWidthToLane]
          try (apply BitVec.eq_of_toNat_eq; simp [LaneWidth.bits])
  | store mW _ =>
    rcases args with ⟨a, x, ⟨⟩⟩; rcases vs with ⟨va, vx, ⟨⟩⟩
    obtain ⟨ha, hok, hQ⟩ := hwp
    have hze := setWidth_zeroExtend_eq ha
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hok
    have hok64 := hze ▸ embedMem_loadBytes hmTop hbs
    have hmsEq : Boxed.memStore s.m (Boxed.dispAddr (encTy va.eval) 0) (encTy vx.eval) mW.bytes =
        some (s.m.storeBytes (va.eval.zeroExtend 64) (Nat.toBytes mW.bytes vx.eval.toNat)) := by
      have haddr0 : Boxed.dispAddr (encTy va.eval) 0 = va.eval.zeroExtend 64 := by
        simp [Boxed.dispAddr, encTy, sext32i_toBitVec, BitVec.zeroExtend]
      unfold Boxed.memStore
      rw [haddr0, encTy_toNat, hm, hok64]
      rfl
    refine (runBin hsz (by omega) hms hfl hslice hrel.1 hrel.2.1).trans ?_
    rintro s2 ⟨hp2, hva2, hvx2, hsl⟩
    have hpc : s2.pc.toNat < P.code.size := by have := hsl.bound; simp at this; omega
    have hst : Boxed.stepWp P s2 (· = { s2 with
        pc := s2.pc + 1
        m := s.m.storeBytes (va.eval.zeroExtend 64)
          (Nat.toBytes mW.bytes vx.eval.toNat) }) := by
      rw [Boxed.stepWp, codeSliceAt_singleton_get? hsl]
      rcases mW with ⟨mw⟩
      cases mw <;> exact ⟨_, by simpa [hp2.memEq, hva2, hvx2, MemWidth.bytes] using hmsEq, rfl⟩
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
    exact .done ⟨m.storeBytes (va.eval.setWidth w.bits) (Nat.toBytes mW.bytes vx.eval.toNat),
      by rw [hm, embedMem_storeBytes m
          (by rw [Nat.toBytes_length]; exact loadBytes_noWrap hmTop hbs), hze],
      by simpa [emitMemOp, emitBinMat, List.length_append, Nat.add_assoc] using hpTot,
      fun _ hk => Mem.storeBytes_mem_of_loadBytes_isSome (by rwa [Nat.toBytes_length]) hk,
      (), trivial, hQ⟩
  | prefetch _ =>
    rcases args with ⟨_, ⟨⟩⟩; rcases vs with ⟨_, ⟨⟩⟩
    exact .done ⟨m, hm, OpPost.refl s depth, fun _ h => h, (), trivial, hwp⟩

end Lean.Kernel.LAsm.ByteInterp
