/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Instr
public import Lean.Kernel.LAsm.ByteInterp.Eventually
public import Lean.Kernel.LAsm.ByteInterp.ByteArrayLemmas
public import Lean.Kernel.LAsm.ByteInterp.USizeLemmas

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp.Packed

abbrev constIndexLimit : Nat := 134217728 -- 2 ^ 27, so idx * 8 < 2 ^ 30 < USize.size

structure Prog where
  words   : ByteArray
  consts  : ByteArray
  fns     : Array FnMeta
  roBase  : UInt64 := 0
  rwBase  : UInt64 := 0
  deriving Inhabited

inductive OpCode where
  | add | sub | mul | and | or | xor | sll | srl | sra
  | lbu | lhu | lwu | ld | sb | sh | sw | sd | mov | addi
  | andi | ori | xori | slli | srli | srai
  | addzw | subzw | mulzw | sllzw | srlzw | srazw | addizw
  | jmp | beqz | call | ret
  | movi32 | ldconst | extNarrow | cmp | cmpi | select | addc | subb | umulw
  | divRem | bitUn | rotl | rotr | smulw | trap | roAddr | rwAddr | stackAlloc | stackFree
  | fp
  deriving Inhabited

-- `@[noinline]` keeps flat C switch lowering.
@[noinline] def opCodeOfByte (b : UInt8) : OpCode :=
  match b with
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .and | 4 => .or | 5 => .xor | 6 => .sll | 7 => .srl
  | 8 => .sra | 9 => .lbu | 10 => .lhu | 11 => .lwu | 12 => .ld | 13 => .sb | 14 => .sh | 15 => .sw
  | 16 => .sd | 17 => .mov | 18 => .addi | 19 => .andi | 20 => .ori | 21 => .xori | 22 => .slli
  | 23 => .srli | 24 => .srai | 25 => .addzw | 26 => .subzw | 27 => .mulzw | 28 => .sllzw
  | 29 => .srlzw | 30 => .srazw | 31 => .addizw | 32 => .jmp | 33 => .beqz | 34 => .call
  | 35 => .ret | 36 => .movi32 | 37 => .ldconst | 38 => .extNarrow | 39 => .cmp | 40 => .cmpi
  | 41 => .select | 42 => .addc | 43 => .subb | 44 => .umulw | 45 => .divRem | 46 => .bitUn
  | 47 => .rotl | 48 => .rotr | 49 => .smulw | 50 => .trap | 51 => .roAddr | 52 => .rwAddr
  | 53 => .stackAlloc | 54 => .stackFree
  | _ => .fp

theorem opCodeOfByte_ctorIdx (b : UInt8) : (opCodeOfByte b).ctorIdx = min b.toNat 55 := by
  have h :=
    (by decide +kernel : ∀ (hi lo : Fin 16),
      (opCodeOfByte (UInt8.ofNat (hi.val * 16 + lo.val))).ctorIdx =
        min (hi.val * 16 + lo.val) 55)
      ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩ ⟨b.toNat % 16, by omega⟩
  have hdiv : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  simpa [hdiv] using h

theorem byte_eq_of_opCode {b : UInt8} {op : OpCode} (h : opCodeOfByte b = op)
    (hlt : op.ctorIdx < 55 := by decide) : b = OfNat.ofNat op.ctorIdx := by
  have hc := opCodeOfByte_ctorIdx b
  rw [h] at hc
  exact UInt8.toNat.inj (by
    change b.toNat = (UInt8.ofNat op.ctorIdx).toNat
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)

theorem slot_ok_of_2048 (s : UInt8) {hi : ByteArray} (hhi : hi.size = 2048) :
    (s.toUSize <<< 3).toNat + 8 ≤ hi.size := by
  have := UInt8.toNat_lt s
  rw [usize_shl3_u8, hhi]
  omega

theorem const_off_ok {consts : ByteArray} {imm32 : UInt32}
    (hc : imm32.toNat < constIndexLimit) (hb : imm32.toNat * 8 + 8 ≤ consts.size) :
    (imm32.toUSize <<< 3).toNat + 8 ≤ consts.size := by
  have := USize.le_size
  unfold constIndexLimit at hc
  rw [usize_shl3_toNat (by rw [UInt32.toNat_toUSize]; omega), UInt32.toNat_toUSize]
  omega

@[always_inline] def slotGet (hi : ByteArray) (s : UInt8) (hhi : hi.size = 2048) : UInt64 :=
  hi.ugetUInt64LE (s.toUSize <<< 3) (slot_ok_of_2048 s hhi)

@[always_inline] def slotSet (hi : ByteArray) (s : UInt8) (v : UInt64) (hhi : hi.size = 2048) :
    ByteArray :=
  hi.usetUInt64LE (s.toUSize <<< 3) v (slot_ok_of_2048 s hhi)

@[simp] theorem slotSet_size (hi : ByteArray) (s : UInt8) (v : UInt64) (hhi : hi.size = 2048) :
    (slotSet hi s v hhi).size = 2048 := by
  simp [slotSet, hhi]

@[always_inline] def memLd2 (mem : ByteArray) (off : USize) (h : off.toNat + 2 ≤ mem.size)
    (hsz : mem.size < USize.size) : UInt64 :=
  have h1 : (off + 1).toNat < mem.size := by
    rw [usize_add_toNat (k := 1) (by decide) (by omega)]
    omega
  (mem.uget off (by omega)).toUInt64 ||| ((mem.uget (off + 1) h1).toUInt64 <<< 8)

@[noinline] def execShCold (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 2 ≤ mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  let m1 := mem.uset off v.toUInt8 (by omega)
  have hm1 : m1.size = mem.size := Array.size_uset ..
  have h1 : (off + 1).toNat < m1.size := by
    rw [hm1, usize_add_toNat (k := 1) (by decide) (by omega)]
    omega
  m1.uset (off + 1) (v >>> 8).toUInt8 h1

def emptyFrame : ByteArray := ByteArray.empty

@[always_inline] def fastAluWidth (b : UInt8) : AluWidth :=
  if b == 0 then .W32 else .W64

@[always_inline] def fastFloatFmt (b : UInt8) : FloatFmt :=
  if b == 0 then .Fp32 else .Fp64

@[always_inline] def fastFCmpOp (b : UInt8) : FCmpOp :=
  if b == 0 then .eq
  else if b == 1 then .ne
  else if b == 2 then .lt
  else if b == 3 then .le
  else if b == 4 then .gt
  else if b == 5 then .ge
  else .uno

@[always_inline] def withWord {α : Type} (word : UInt64)
    (k : UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt32 → α) : α :=
  k (word >>> 8).toUInt8 (word >>> 16).toUInt8 (word >>> 24).toUInt8
    (word >>> 32).toUInt8 (word >>> 40).toUInt8 (word >>> 48).toUInt8 (word >>> 32).toUInt32

@[always_inline] def withWordEq {α : Type} (word : UInt64)
    (k : (b1 b2 b3 b4 b5 b6 : UInt8) → (imm32 : UInt32) →
      b1 = (word >>> 8).toUInt8 → b2 = (word >>> 16).toUInt8 → b3 = (word >>> 24).toUInt8 →
      b4 = (word >>> 32).toUInt8 → b5 = (word >>> 40).toUInt8 → b6 = (word >>> 48).toUInt8 →
      imm32 = (word >>> 32).toUInt32 → α) : α :=
  k (word >>> 8).toUInt8 (word >>> 16).toUInt8 (word >>> 24).toUInt8
    (word >>> 32).toUInt8 (word >>> 40).toUInt8 (word >>> 48).toUInt8 (word >>> 32).toUInt32
    rfl rfl rfl rfl rfl rfl rfl

@[noinline] def execSlowCold (hi : ByteArray) (word : UInt64) (hhi : hi.size = 2048) : ByteArray :=
  withWord word (fun b1 b2 b3 b4 b5 _ _ =>
    match word.toUInt8 with
    | 45 =>
      let iw := fastAluWidth b4
      let a := slotGet hi b2 hhi
      let b := slotGet hi b3 hhi
      let r := match b5 with
        | 0 => a / b
        | 1 => a % b
        | 2 => interpSdiv iw a b
        | _ => interpSrem iw a b
      slotSet hi b1 r hhi
    | 46 =>
      let iw := fastAluWidth b3
      let a := slotGet hi b2 hhi
      let r := match b4 with
        | 0 => interpClz iw a
        | 1 => interpCtz iw a
        | _ => interpPopcnt iw a
      slotSet hi b1 r hhi
    | 47 =>
      let v := interpRotl (fastAluWidth b4) (slotGet hi b2 hhi) (slotGet hi b3 hhi)
      slotSet hi b1 v hhi
    | 48 =>
      let v := interpRotr (fastAluWidth b4) (slotGet hi b2 hhi) (slotGet hi b3 hhi)
      slotSet hi b1 v hhi
    | 49 =>
      let is64 := b5 != 0
      let a := slotGet hi b3 hhi
      let b := slotGet hi b4 hhi
      let hi1 := slotSet hi b1 (interpMulwLo is64 a b) hhi
      slotSet hi1 b2 (interpSmulwHi is64 a b) (slotSet_size ..)
    | 55 =>
      slotSet hi b1 (floatFma (fastFloatFmt b5)
        (slotGet hi b2 hhi) (slotGet hi b3 hhi) (slotGet hi b4 hhi)) hhi
    | 56 =>
      slotSet hi b1 (fpToUi (fastFloatFmt b3) (fastAluWidth b4) (slotGet hi b2 hhi)) hhi
    | 57 =>
      slotSet hi b1 (fpToSi (fastFloatFmt b3) (fastAluWidth b4) (slotGet hi b2 hhi)) hhi
    | 58 =>
      slotSet hi b1 (uiToFp (fastAluWidth b3) (fastFloatFmt b4) (slotGet hi b2 hhi)) hhi
    | 59 =>
      slotSet hi b1 (siToFp (fastAluWidth b3) (fastFloatFmt b4) (slotGet hi b2 hhi)) hhi
    | 60 =>
      slotSet hi b1 (interpFpBin b5 (fastFloatFmt b4) (slotGet hi b2 hhi) (slotGet hi b3 hhi)) hhi
    | 61 =>
      slotSet hi b1 (interpFpUn b4 (fastFloatFmt b3) (slotGet hi b2 hhi)) hhi
    | 62 =>
      slotSet hi b1 (encBool (floatCmp (fastFCmpOp b5) (fastFloatFmt b4)
        (slotGet hi b2 hhi) (slotGet hi b3 hhi))) hhi
    | _ =>
      slotSet hi b1 (floatCvt (fastFloatFmt b3) (fastFloatFmt b4) (slotGet hi b2 hhi)) hhi)

structure CallCtl where
  frames   : Array ByteArray
  ctlBuf   : ByteArray
  depth    : USize
  retCount : UInt16
  sp       : UInt64
  deriving Inhabited

@[noinline] def setCtlSpCold (ctl : CallCtl) (p : UInt64) : CallCtl :=
  { ctl with sp := p }

structure State where
  pcByte : USize
  hi     : ByteArray
  mem    : ByteArray
  ctl    : CallCtl
  deriving Inhabited

inductive StepOut where
  | cont (pcByte : USize) (hi mem : ByteArray) (ctl : CallCtl)
  | done (mem : ByteArray) (rets : List UInt64)
  deriving Inhabited

inductive HotOut where
  | cont (pcByte : USize) (hi mem : ByteArray) (ctl : CallCtl)
  | doCall
  | doRet
  deriving Inhabited

@[always_inline] def packRetMeta (retBase : UInt8) (callerRetCount : UInt16) : UInt64 :=
  retBase.toUInt64 ||| (callerRetCount.toUInt64 <<< 16)

@[always_inline] def unpackRetBase (metaW : UInt64) : UInt8 :=
  metaW.toUInt8

@[always_inline] def unpackRetCount (metaW : UInt64) : UInt16 :=
  (metaW >>> 16).toUInt16

structure CallCtlInv (ctl : CallCtl) : Prop where
  framesLeMax : ctl.frames.size ≤ maxFastDepth
  depthLt     : ctl.depth.toNat < ctl.frames.size
  ctlBufSz    : ctl.ctlBuf.size = ctl.frames.size * 16
  activeEmpty : ctl.frames[ctl.depth.toNat]'depthLt = emptyFrame
  frames2048  : ∀ (i : Nat) (hi : i < ctl.frames.size),
    i ≠ ctl.depth.toNat → (ctl.frames[i]'hi).size = 2048

theorem ctl_off0 {d : USize} (hd : d.toNat < maxFastDepth) : (d <<< 4).toNat = d.toNat * 16 := by
  have := USize.le_size
  unfold maxFastDepth at hd
  exact usize_shl_toNat (x := d) (k := 4) (by decide) (by omega)

theorem ctl_off1 {d : USize} (hd : d.toNat < maxFastDepth) :
    ((d <<< 4) + 8).toNat = d.toNat * 16 + 8 := by
  have := USize.le_size
  unfold maxFastDepth at hd
  rw [usize_add_toNat (k := 8) (by decide) (by rw [ctl_off0 hd]; omega), ctl_off0 hd]

private theorem u16_sub_add1_lt {i n : UInt16} (h : i < n) :
    n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have := UInt16.lt_iff_toNat_lt.mp h
  have := n.toNat_lt
  rw [UInt16.toNat_add]
  simp [Nat.mod_eq_of_lt (show i.toNat + 1 < 65536 by omega)]
  omega

@[noinline] def copySlotsLoopCold (src dst : ByteArray) (srcBase dstBase : UInt8) (i count : UInt16)
    (hsrc : src.size = 2048) (hdst : dst.size = 2048) : ByteArray :=
  if hlt : i < count then
    let v := slotGet src (srcBase + i.toUInt8) hsrc
    let dst' := slotSet dst (dstBase + i.toUInt8) v hdst
    copySlotsLoopCold src dst' srcBase dstBase (i + 1) count hsrc (slotSet_size ..)
  else
    dst
termination_by count.toNat - i.toNat
decreasing_by exact u16_sub_add1_lt hlt

@[noinline] def readRetSliceCold (hi : ByteArray) (resBase : UInt8) (i retCount : UInt16)
    (hhi : hi.size = 2048) : List UInt64 :=
  if hlt : i < retCount then
    slotGet hi (resBase + i.toUInt8) hhi :: readRetSliceCold hi resBase (i + 1) retCount hhi
  else
    []
termination_by retCount.toNat - i.toNat
decreasing_by exact u16_sub_add1_lt hlt

@[never_extract, noinline] def allocZero (n : Nat) : ByteArray :=
  zeroBytes n

def pushFrames (k : Nat) (fs : Array ByteArray) : Array ByteArray :=
  match k with
  | 0 => fs
  | k' + 1 => pushFrames k' (fs.push (allocZero 2048))

@[noinline] def growCallBankCold (frames : Array ByteArray) (ctlBuf : ByteArray) :
    Array ByteArray × ByteArray :=
  let add := min frames.size (maxFastDepth - frames.size)
  (pushFrames add frames, ctlBuf.append (zeroBytes (add * 16)))

theorem pushFrames_size (k : Nat) (fs : Array ByteArray) :
    (pushFrames k fs).size = fs.size + k := by
  induction k generalizing fs with
  | zero => simp [pushFrames]
  | succ k ih =>
    simp [pushFrames, ih]
    omega

theorem pushFrames_spec (k : Nat) (fs : Array ByteArray) :
    (∀ (i : Nat) (h : i < fs.size),
      (pushFrames k fs)[i]'(by rw [pushFrames_size]; omega) = fs[i]'h) ∧
    (∀ (i : Nat) (_h1 : fs.size ≤ i) (h2 : i < (pushFrames k fs).size),
      ((pushFrames k fs)[i]'h2).size = 2048) := by
  induction k generalizing fs with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ h1 h2 => by simp [pushFrames] at h2; omega⟩
  | succ k ih =>
    have h1 := ih (fs.push (allocZero 2048))
    refine ⟨fun i hi => by
      simpa [pushFrames, Array.getElem_push_lt hi] using h1.1 i (by simp; omega),
      fun i hlo hhi => ?_⟩
    by_cases heq : i = fs.size
    · subst heq
      have h := h1.1 fs.size (by simp)
      simp only [pushFrames] at h ⊢
      rw [h, Array.getElem_push_eq]
      exact zeroBytes_size 2048
    · exact h1.2 i (by simp; omega) (by simpa [pushFrames] using hhi)

theorem growCallBankCold_spec (frames : Array ByteArray) (ctlBuf : ByteArray) :
    let r := growCallBankCold frames ctlBuf
    let add := min frames.size (maxFastDepth - frames.size)
    r.1.size = frames.size + add ∧ r.2.size = ctlBuf.size + add * 16 ∧
      (∀ (i : Nat) (h : i < frames.size),
        r.1[i]'(by
          show (pushFrames add frames).size > i; rw [pushFrames_size]; omega) =
          frames[i]'h) ∧
      (∀ (i : Nat) (_h1 : frames.size ≤ i) (h2 : i < r.1.size), (r.1[i]'h2).size = 2048) := by
  have hp := pushFrames_spec (min frames.size (maxFastDepth - frames.size)) frames
  refine ⟨pushFrames_size .., ?_, hp.1, hp.2⟩
  dsimp only [growCallBankCold]
  show (ctlBuf ++ zeroBytes (min frames.size (maxFastDepth - frames.size) * 16)).size = _
  rw [ByteArray.size_append, zeroBytes_size]

def writeArgs2048 (hi : ByteArray) (hhi : hi.size = 2048) (args : List UInt64) (idx : Nat)
    (hbd : idx + args.length ≤ 256) : ByteArray :=
  match args with
  | [] => hi
  | v :: rest =>
    writeArgs2048 (slotSet hi (UInt8.ofNat idx) v hhi) (slotSet_size ..) rest (idx + 1)
      (by simp at hbd; omega)

@[never_extract] def initCallBank (_ : Unit) : Array ByteArray × ByteArray :=
  (((Array.emptyWithCapacity 2).push emptyFrame).push (allocZero 2048), allocZero 32)

def State.init (pp : Prog) (fnIdx : Nat) (args : List UInt64) (mem : ByteArray)
    (sp : UInt64) : Option State :=
  if hfn : fnIdx < pp.fns.size then
    let fm := pp.fns[fnIdx]'hfn
    if hcond : args.length = fm.arity.toNat ∧ fm.arity.toNat ≤ fm.numSlots.toNat ∧
        fm.numSlots.toNat ≤ 256 then
      let hi0 : ByteArray := allocZero 2048
      let hi := writeArgs2048 hi0 (zeroBytes_size 2048) args 0 (by omega)
      let bank := initCallBank ()
      some ⟨fm.entry.toUSize <<< 3, hi, mem,
        { frames := bank.1, ctlBuf := bank.2, depth := 0, retCount := fm.retCount, sp }⟩
    else
      none
  else
    none

@[always_inline] def swapSavedFrames (frames : Array ByteArray) (d d1 : USize) (hi : ByteArray)
    (hd : d.toNat < frames.size) (hd1 : d1.toNat < frames.size) : Array ByteArray :=
  (frames.uset d1 emptyFrame hd1).uset d hi (by rw [Array.size_uset]; exact hd)

@[always_inline] def pushCtlBuf (ctlBuf : ByteArray) (depth pcNext : USize) (retBase : UInt8)
    (retCount : UInt16) (hdBd : depth.toNat < maxFastDepth)
    (hsz : depth.toNat * 16 + 16 ≤ ctlBuf.size) : ByteArray :=
  let c1 := ctlBuf.usetUInt64LE (depth <<< 4) pcNext.toUInt64 (by rw [ctl_off0 hdBd]; omega)
  have hc1Sz : c1.size = ctlBuf.size := ByteArray.size_usetUInt64LE ..
  c1.usetUInt64LE ((depth <<< 4) + 8) (packRetMeta retBase retCount)
    (by rw [ctl_off1 hdBd, hc1Sz]; omega)

@[always_inline] def withPoppedFrame (frames : Array ByteArray) (ctlBuf hi : ByteArray)
    (depth : USize) (sp : UInt64) (hdLt : depth.toNat < frames.size)
    (hfLe : frames.size ≤ maxFastDepth) (hbufSz : ctlBuf.size = frames.size * 16)
    (hf2048 : ∀ (i : Nat) (hi' : i < frames.size), i ≠ depth.toNat → (frames[i]'hi').size = 2048)
    (hpos : (0 : USize) < depth)
    (k : (callerHi0 : ByteArray) → callerHi0.size = 2048 → USize → UInt8 → CallCtl → StepOut) :
    StepOut :=
  let d1U : USize := depth - 1
  have hd1U : d1U.toNat = depth.toNat - 1 := usize_sub1_pos hpos
  have hdPos : 0 < depth.toNat := by
    have := USize.lt_iff_toNat_lt.mp hpos
    have h0 := usize_ofNat_lt (n := 0) (by decide)
    omega
  have hd1Lt : d1U.toNat < frames.size := by omega
  have hdBd : depth.toNat < maxFastDepth := by omega
  have hd1Bd : d1U.toNat < maxFastDepth := by omega
  let callerHi0 := frames.uget d1U hd1Lt
  have hcallerSz : callerHi0.size = 2048 := by
    simpa [callerHi0, Array.uget] using hf2048 d1U.toNat hd1Lt (by omega)
  let frames2 := swapSavedFrames frames depth d1U hi hdLt hd1Lt
  let retPcByte : USize :=
    (ctlBuf.ugetUInt64LE (d1U <<< 4) (by rw [ctl_off0 hd1Bd, hbufSz]; omega)).toUSize
  let metaW : UInt64 :=
    ctlBuf.ugetUInt64LE ((d1U <<< 4) + 8) (by rw [ctl_off1 hd1Bd, hbufSz]; omega)
  let retBase : UInt8 := unpackRetBase metaW
  let callerRc : UInt16 := unpackRetCount metaW
  k callerHi0 hcallerSz retPcByte retBase
    { frames := frames2, ctlBuf, depth := d1U, retCount := callerRc, sp }

@[noinline] def stepCallSlowCold (callee : FnMeta) (pcNext : USize) (hi mem : ByteArray)
    (ctl : CallCtl) (argBase retBase : UInt8)
    (hhi : hi.size = 2048) (hctl : CallCtlInv ctl)
    (hltMax : ctl.depth.toNat + 1 < maxFastDepth)
    (hge : ctl.frames.size ≤ ctl.depth.toNat + 1) : StepOut :=
  match ctl, hctl, hltMax, hge with
  | ⟨frames, ctlBuf, depth, retCount, sp⟩, hctl, hltMax, hge =>
    have hdLt : depth.toNat < frames.size := hctl.depthLt
    have hfLe : frames.size ≤ maxFastDepth := hctl.framesLeMax
    have hbufSz : ctlBuf.size = frames.size * 16 := hctl.ctlBufSz
    have hltMax' : depth.toNat + 1 < maxFastDepth := hltMax
    have hge' : frames.size ≤ depth.toNat + 1 := hge
    have hdBd : depth.toNat < maxFastDepth := by omega
    let d1U : USize := depth + 1
    have hd1U : d1U.toNat = depth.toNat + 1 := usize_add1_lt (Nat.lt_trans hdBd (by decide))
    let grew := growCallBankCold frames ctlBuf
    have hsp := growCallBankCold_spec frames ctlBuf
    have hsp1 : grew.1.size = frames.size + min frames.size (maxFastDepth - frames.size) := hsp.1
    have hsp2 : grew.2.size = ctlBuf.size + min frames.size (maxFastDepth - frames.size) * 16 :=
      hsp.2.1
    have hg1 : d1U.toNat < grew.1.size := by omega
    have hg0 : depth.toNat < grew.1.size := by omega
    have hgBuf : grew.2.size = grew.1.size * 16 := by omega
    let framesG := grew.1
    let ctlBufG := grew.2
    let cand := framesG.uget d1U hg1
    have hg2048 : cand.size = 2048 := by
      simpa [cand, framesG, Array.uget] using hsp.2.2.2 d1U.toNat (by omega) hg1
    let frames2 := swapSavedFrames framesG depth d1U hi hg0 hg1
    let calleeHi := copySlotsLoopCold hi cand argBase 0 0 callee.arity hhi hg2048
    let ctl2 := pushCtlBuf ctlBufG depth pcNext retBase retCount hdBd
      (by rw [show ctlBufG.size = grew.1.size * 16 from hgBuf]; omega)
    .cont (callee.entry.toUSize <<< 3) calleeHi mem
      { frames := frames2, ctlBuf := ctl2, depth := d1U, retCount := callee.retCount, sp }

@[always_inline] def stepCallCore (pp : Prog) (pcNext : USize) (hi mem : ByteArray)
    (ctl : CallCtl) (fnIdx : UInt32) (argBase retBase : UInt8)
    (hhi : hi.size = 2048) (hctl : CallCtlInv ctl)
    (hltMax : ctl.depth.toNat + 1 < maxFastDepth) (hfn : fnIdx.toNat < pp.fns.size) : StepOut :=
  let callee := pp.fns.uget fnIdx.toUSize (by rw [UInt32.toNat_toUSize]; exact hfn)
  let arity := callee.arity
  if hfast : ctl.depth + 1 < ctl.frames.usize then
    match ctl, hctl, hltMax, hfast with
    | ⟨frames, ctlBuf, depth, retCount, sp⟩, hctl, hltMax, hfast =>
      have hdLt : depth.toNat < frames.size := hctl.depthLt
      have hbufSz : ctlBuf.size = frames.size * 16 := hctl.ctlBufSz
      have hdBd : depth.toNat < maxFastDepth := by
        have : depth.toNat + 1 < maxFastDepth := hltMax
        omega
      let d1U : USize := depth + 1
      have hd1U : d1U.toNat = depth.toNat + 1 := usize_add1_lt (Nat.lt_trans hdBd (by decide))
      have hd1Lt : d1U.toNat < frames.size := array_usize_lt hfast
      have hcandSz : (frames.uget d1U hd1Lt).size = 2048 := by
        simpa [Array.uget] using hctl.frames2048 d1U.toNat hd1Lt
          (by change d1U.toNat ≠ depth.toNat; omega)
      let ctl2 := pushCtlBuf ctlBuf depth pcNext retBase retCount hdBd (by rw [hbufSz]; omega)
      if arity ≤ 3 then
        let v0 : UInt64 := if (1 : UInt16) ≤ arity then slotGet hi argBase hhi else 0
        let v1 : UInt64 := if (2 : UInt16) ≤ arity then slotGet hi (argBase + 1) hhi else 0
        let v2 : UInt64 := if arity == 3 then slotGet hi (argBase + 2) hhi else 0
        let cand := frames.uget d1U hd1Lt
        let frames2 := swapSavedFrames frames depth d1U hi hdLt hd1Lt
        let c1 := if (1 : UInt16) ≤ arity then slotSet cand 0 v0 hcandSz else cand
        have hc1Sz : c1.size = 2048 := by
          dsimp only [c1]
          split <;> first | exact slotSet_size .. | exact hcandSz
        let c2 := if (2 : UInt16) ≤ arity then slotSet c1 1 v1 hc1Sz else c1
        have hc2Sz : c2.size = 2048 := by
          dsimp only [c2]
          split <;> first | exact slotSet_size .. | exact hc1Sz
        let calleeHi := if arity == 3 then slotSet c2 2 v2 hc2Sz else c2
        .cont (callee.entry.toUSize <<< 3) calleeHi mem
          { frames := frames2, ctlBuf := ctl2, depth := d1U, retCount := callee.retCount, sp }
      else
        let cand := frames.uget d1U hd1Lt
        let frames2 := swapSavedFrames frames depth d1U hi hdLt hd1Lt
        let calleeHi := copySlotsLoopCold hi cand argBase 0 0 arity hhi hcandSz
        .cont (callee.entry.toUSize <<< 3) calleeHi mem
          { frames := frames2, ctlBuf := ctl2, depth := d1U, retCount := callee.retCount, sp }
  else
    have hge : ctl.frames.size ≤ ctl.depth.toNat + 1 := by
      have ha : ctl.frames.size < 2 ^ 32 := by
        have := hctl.framesLeMax
        unfold maxFastDepth at *
        omega
      simpa [usize_add1_lt (by unfold maxFastDepth at *; omega : ctl.depth.toNat < 2 ^ 31)] using
        array_usize_ge hfast ha
    stepCallSlowCold callee pcNext hi mem ctl argBase retBase hhi hctl hltMax hge

@[noinline] def stepRetSlowCold (hi mem : ByteArray) (ctl : CallCtl) (resBase : UInt8)
    (hhi : hi.size = 2048) (hctl : CallCtlInv ctl) : StepOut :=
  match ctl, hctl with
  | ⟨frames, ctlBuf, depth, retCount, sp⟩, hctl =>
    if hpos : (0 : USize) < depth then
      withPoppedFrame frames ctlBuf hi depth sp hctl.depthLt hctl.framesLeMax hctl.ctlBufSz
        hctl.frames2048 hpos (fun callerHi0 hcallerSz retPcByte retBase ctl' =>
          let callerHi := copySlotsLoopCold hi callerHi0 resBase retBase 0 retCount hhi hcallerSz
          .cont retPcByte callerHi mem ctl')
    else
      .done mem (readRetSliceCold hi resBase 0 retCount hhi)

@[always_inline] def stepRetCore (hi mem : ByteArray) (ctl : CallCtl) (resBase : UInt8)
    (hhi : hi.size = 2048) (hctl : CallCtlInv ctl) : StepOut :=
  if hfast : decide ((0 : USize) < ctl.depth) && decide (ctl.retCount ≤ 1) then
    match ctl, hctl, hfast with
    | ⟨frames, ctlBuf, depth, retCount, sp⟩, hctl, hfast =>
      have hpos : (0 : USize) < depth := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        exact hfast.1
      let rv : UInt64 := if retCount == 1 then slotGet hi resBase hhi else 0
      withPoppedFrame frames ctlBuf hi depth sp hctl.depthLt hctl.framesLeMax hctl.ctlBufSz
        hctl.frames2048 hpos (fun callerHi0 hcallerSz retPcByte retBase ctl' =>
          let callerHi :=
            if retCount == 1 then slotSet callerHi0 retBase rv hcallerSz else callerHi0
          .cont retPcByte callerHi mem ctl')
  else
    stepRetSlowCold hi mem ctl resBase hhi hctl

theorem stepCallCore_not_done {pp pcNext hi mem ctl fnIdx argBase retBase hhi hctl hltMax hfn
    mem' rets}
    (h : stepCallCore pp pcNext hi mem ctl fnIdx argBase retBase hhi hctl hltMax hfn =
      .done mem' rets) : False := by
  rcases ctl with ⟨_, _, _, _, _⟩
  unfold stepCallCore at h
  dsimp only at h
  split at h <;>
    first
      | (split at h <;> cases h)
      | (unfold stepCallSlowCold at h; dsimp only at h; cases h)

-- Uses `if`, not `match`, so zero splitter C code is emitted.
def OpOk (pp : Prog) (word : UInt64) (hi mem : ByteArray) (ctl : CallCtl)
    (hhi : hi.size = 2048) : Prop :=
  let b0 := word.toUInt8
  let b2 := (word >>> 16).toUInt8
  let imm32 := (word >>> 32).toUInt32
  if b0 = 9 ∨ b0 = 13 then
    (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 1 ≤ mem.size
  else if b0 = 10 ∨ b0 = 14 then
    (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 2 ≤ mem.size
  else if b0 = 11 ∨ b0 = 15 then
    (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 4 ≤ mem.size
  else if b0 = 12 ∨ b0 = 16 then
    (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 8 ≤ mem.size
  else if b0 = 34 then
    ctl.depth.toNat + 1 < maxFastDepth ∧ imm32.toNat < pp.fns.size
  else if b0 = 37 then
    imm32.toNat < constIndexLimit ∧ imm32.toNat * 8 + 8 ≤ pp.consts.size
  else if b0 = 50 then
    False
  else
    b0.toNat < 64

structure StepOk (pp : Prog) (pcByte : USize) (hi mem : ByteArray) (ctl : CallCtl) :
    Prop where
  hiSize     : hi.size = 2048
  memFit     : mem.size + 8 < USize.size
  ctlInv     : CallCtlInv ctl
  fetchBound : pcByte.toNat + 8 ≤ pp.words.size
  opOk       : OpOk pp (pp.words.ugetUInt64LE pcByte fetchBound) hi mem ctl hiSize

@[always_inline] def stepHotOpAux (pp : Prog)
    (pcNext : USize) (word : UInt64) (hi mem : ByteArray) (ctl : CallCtl)
    (hhi : hi.size = 2048) (hmem : mem.size + 8 < USize.size)
    (hok : OpOk pp word hi mem ctl hhi)
    (op : OpCode) (hOp : opCodeOfByte word.toUInt8 = op) : HotOut :=
  have hmemSz : mem.size < USize.size := by omega
  match op with
  | .add => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi + slotGet hi b3 hhi) hhi) mem ctl)
  | .sub => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi - slotGet hi b3 hhi) hhi) mem ctl)
  | .mul => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi * slotGet hi b3 hhi) hhi) mem ctl)
  | .and => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi &&& slotGet hi b3 hhi) hhi) mem ctl)
  | .or => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi ||| slotGet hi b3 hhi) hhi) mem ctl)
  | .xor => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi ^^^ slotGet hi b3 hhi) hhi) mem ctl)
  | .sll => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi <<< (slotGet hi b3 hhi &&& 63)) hhi) mem ctl)
  | .srl => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi >>> (slotGet hi b3 hhi &&& 63)) hhi) mem ctl)
  | .sra => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (interpAshr64 (slotGet hi b2 hhi) (slotGet hi b3 hhi)) hhi)
        mem ctl)
  | .lbu => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 1 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 9 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext (slotSet hi b1
        (mem.uget off (by dsimp only [off]; have := u64_toUSize_add_le hmemSz hb; omega)).toUInt64
        hhi) mem ctl)
  | .lhu => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      let addr := slotGet hi b2 hhi + sext32i imm32.toInt32
      have hb : addr.toNat + 2 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 10 := byte_eq_of_opCode hOp
        simpa [OpOk, addr, hb'] using hok
      .cont pcNext
        (slotSet hi b1 (memLd2 mem addr.toUSize (u64_toUSize_add_le hmemSz hb) hmemSz) hhi) mem ctl)
  | .lwu => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 4 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 11 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext
        (slotSet hi b1 (mem.ugetUInt32LE off (u64_toUSize_add_le hmemSz hb)).toUInt64 hhi) mem ctl)
  | .ld => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 8 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 12 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext (slotSet hi b1 (mem.ugetUInt64LE off (u64_toUSize_add_le hmemSz hb)) hhi)
        mem ctl)
  | .sb => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 1 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 13 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext hi (mem.uset off (slotGet hi b1 hhi).toUInt8
        (by dsimp only [off]; have := u64_toUSize_add_le hmemSz hb; omega)) ctl)
  | .sh => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      let addr := slotGet hi b2 hhi + sext32i imm32.toInt32
      have hb : addr.toNat + 2 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 14 := byte_eq_of_opCode hOp
        simpa [OpOk, addr, hb'] using hok
      .cont pcNext hi
        (execShCold mem addr.toUSize (slotGet hi b1 hhi) (u64_toUSize_add_le hmemSz hb) hmemSz) ctl)
  | .sw => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 4 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 15 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext hi
        (mem.usetUInt32LE off (slotGet hi b1 hhi).toUInt32 (u64_toUSize_add_le hmemSz hb)) ctl)
  | .sd => withWordEq word (fun b1 b2 _ _ _ _ imm32 _ hb2 _ _ _ _ himm =>
      have hb : (slotGet hi b2 hhi + sext32i imm32.toInt32).toNat + 8 ≤ mem.size := by
        subst hb2 himm
        have hb' : word.toUInt8 = 16 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let off := (slotGet hi b2 hhi + sext32i imm32.toInt32).toUSize
      .cont pcNext hi (mem.usetUInt64LE off (slotGet hi b1 hhi) (u64_toUSize_add_le hmemSz hb))
        ctl)
  | .mov => withWord word (fun b1 b2 _ _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi) hhi) mem ctl)
  | .addi => withWord word (fun b1 b2 _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi + sext32i imm32.toInt32) hhi) mem ctl)
  | .andi => withWord word (fun b1 b2 _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi &&& imm32.toUInt64) hhi) mem ctl)
  | .ori => withWord word (fun b1 b2 _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi ||| imm32.toUInt64) hhi) mem ctl)
  | .xori => withWord word (fun b1 b2 _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (slotGet hi b2 hhi ^^^ imm32.toUInt64) hhi) mem ctl)
  | .slli => withWord word (fun b1 b2 b3 b4 _ _ _ =>
      .cont pcNext (slotSet hi b1 (interpSlli (b4 != 0) (slotGet hi b2 hhi) b3) hhi) mem ctl)
  | .srli => withWord word (fun b1 b2 b3 b4 _ _ _ =>
      .cont pcNext (slotSet hi b1 (interpSrli (b4 != 0) (slotGet hi b2 hhi) b3) hhi) mem ctl)
  | .srai => withWord word (fun b1 b2 b3 b4 _ _ _ =>
      .cont pcNext (slotSet hi b1 (interpSrai (b4 != 0) (slotGet hi b2 hhi) b3) hhi) mem ctl)
  | .addzw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      let v := (slotGet hi b2 hhi + slotGet hi b3 hhi) &&& 0xffffffff
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .subzw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      let v := (slotGet hi b2 hhi - slotGet hi b3 hhi) &&& 0xffffffff
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .mulzw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      let v := (slotGet hi b2 hhi * slotGet hi b3 hhi) &&& 0xffffffff
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .sllzw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      let v := (slotGet hi b2 hhi <<< (slotGet hi b3 hhi &&& 31)) &&& 0xffffffff
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .srlzw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      let v := slotGet hi b2 hhi >>> (slotGet hi b3 hhi &&& 31)
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .srazw => withWord word (fun b1 b2 b3 _ _ _ _ =>
      .cont pcNext (slotSet hi b1 (interpAshr32 (slotGet hi b2 hhi) (slotGet hi b3 hhi)) hhi)
        mem ctl)
  | .addizw => withWord word (fun b1 b2 _ _ _ _ imm32 =>
      let v := (slotGet hi b2 hhi + sext32i imm32.toInt32) &&& 0xffffffff
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .jmp => withWord word (fun _ _ _ _ _ _ imm32 =>
      .cont imm32.toUSize hi mem ctl)
  | .beqz => withWord word (fun b1 _ _ _ _ _ imm32 =>
      .cont (if slotGet hi b1 hhi == 0 then imm32.toUSize else pcNext) hi mem ctl)
  | .call => .doCall
  | .ret => .doRet
  | .movi32 => withWord word (fun b1 _ _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 imm32.toUInt64 hhi) mem ctl)
  | .ldconst => withWordEq word (fun b1 _ _ _ _ _ imm32 _ _ _ _ _ _ himm =>
      have hb : imm32.toNat < constIndexLimit ∧ imm32.toNat * 8 + 8 ≤ pp.consts.size := by
        subst himm
        have hb' : word.toUInt8 = 37 := byte_eq_of_opCode hOp
        simpa [OpOk, hb'] using hok
      let v := pp.consts.ugetUInt64LE (imm32.toUSize <<< 3) (const_off_ok hb.1 hb.2)
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .extNarrow => withWord word (fun b1 b2 b3 b4 b5 _ _ =>
      let v := interpExtNarrowRaw (b3 != 0) b4 (b5 != 0) (slotGet hi b2 hhi)
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .cmp => withWord word (fun b1 b2 b3 b4 b5 _ _ =>
      let v := interpCmpU64 b4 (if b5 == 0 then 32 else 0) (slotGet hi b2 hhi) (slotGet hi b3 hhi)
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .cmpi => withWord word (fun b1 b2 b3 _ _ _ imm32 =>
      let c := b3 &&& 15
      let b3hi := b3 >>> 4
      let v := interpCmpU64 c (if b3hi == 0 then 32 else 0)
        (slotGet hi b2 hhi) (interpCmpiImm (b3hi != 0) c imm32)
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .select => withWord word (fun b1 b2 b3 b4 _ _ _ =>
      let v := if slotGet hi b2 hhi != 0 then slotGet hi b3 hhi else slotGet hi b4 hhi
      .cont pcNext (slotSet hi b1 v hhi) mem ctl)
  | .addc => withWord word (fun b1 b2 b3 b4 b5 b6 _ =>
      let va := slotGet hi b3 hhi
      let vb := slotGet hi b4 hhi
      let vc := slotGet hi b5 hhi
      let hi1 := slotSet hi b1 (interpAddcLo (b6 != 0) va vb vc) hhi
      .cont pcNext (slotSet hi1 b2 (interpAddcHi (b6 != 0) va vb vc) (slotSet_size ..)) mem ctl)
  | .subb => withWord word (fun b1 b2 b3 b4 b5 b6 _ =>
      let va := slotGet hi b3 hhi
      let vb := slotGet hi b4 hhi
      let vc := slotGet hi b5 hhi
      let hi1 := slotSet hi b1 (interpSubbLo (b6 != 0) va vb vc) hhi
      .cont pcNext (slotSet hi1 b2 (interpSubbHi va vb vc) (slotSet_size ..)) mem ctl)
  | .umulw => withWord word (fun b1 b2 b3 b4 b5 _ _ =>
      let va := slotGet hi b3 hhi
      let vb := slotGet hi b4 hhi
      let hi1 := slotSet hi b1 (interpMulwLo (b5 != 0) va vb) hhi
      .cont pcNext (slotSet hi1 b2 (interpUmulwHi (b5 != 0) va vb) (slotSet_size ..)) mem ctl)
  | .divRem | .bitUn | .rotl | .rotr | .smulw => .cont pcNext (execSlowCold hi word hhi) mem ctl
  | .trap =>
    False.elim (by have hb' : word.toUInt8 = 50 := byte_eq_of_opCode hOp; simp [OpOk, hb'] at hok)
  | .roAddr => withWord word (fun b1 _ _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (pp.roBase + imm32.toUInt64) hhi) mem ctl)
  | .rwAddr => withWord word (fun b1 _ _ _ _ _ imm32 =>
      .cont pcNext (slotSet hi b1 (pp.rwBase + imm32.toUInt64) hhi) mem ctl)
  | .stackAlloc => withWord word (fun b1 b2 b3 _ _ _ imm32 =>
      let oldSp := ctl.sp
      let p : UInt64 := (oldSp - imm32.toUInt64) &&& alignMask b3
      let hi1 := slotSet hi b2 oldSp hhi
      .cont pcNext (slotSet hi1 b1 p (slotSet_size ..)) mem (setCtlSpCold ctl p))
  | .stackFree => withWord word (fun b1 _ _ _ _ _ _ =>
      .cont pcNext hi mem (setCtlSpCold ctl (slotGet hi b1 hhi)))
  | .fp => .cont pcNext (execSlowCold hi word hhi) mem ctl

@[always_inline] def stepHotOp (pp : Prog)
    (pcNext : USize) (word : UInt64) (hi mem : ByteArray) (ctl : CallCtl)
    (hhi : hi.size = 2048) (hmem : mem.size + 8 < USize.size)
    (hok : OpOk pp word hi mem ctl hhi) : HotOut :=
  stepHotOpAux pp pcNext word hi mem ctl hhi hmem hok (opCodeOfByte word.toUInt8) rfl

theorem stepHotOp_eq_aux {pp pcNext word hi mem ctl hhi hmem hok}
    {op : OpCode} (hOp : opCodeOfByte word.toUInt8 = op) :
    stepHotOp pp pcNext word hi mem ctl hhi hmem hok =
      stepHotOpAux pp pcNext word hi mem ctl hhi hmem hok op hOp := by
  subst hOp
  rfl

theorem stepHotOp_ctl_byte {pp pcNext word hi mem ctl hhi hmem hok} :
    (stepHotOp pp pcNext word hi mem ctl hhi hmem hok = .doCall → word.toUInt8 = 34) ∧
    (stepHotOp pp pcNext word hi mem ctl hhi hmem hok = .doRet → word.toUInt8 = 35) := by
  constructor <;> (
    intro h
    cases hOp : opCodeOfByte word.toUInt8 <;> (
      rw [stepHotOp_eq_aux hOp] at h
      unfold stepHotOpAux at h
      try dsimp only [withWord, withWordEq] at h
      first
        | exact byte_eq_of_opCode hOp
        | cases h
        | (have hb : word.toUInt8 = 50 := byte_eq_of_opCode hOp; simp [OpOk, hb] at hok)))

def StepRes (pp : Prog) (c : State) (out : StepOut) : Prop :=
  ∃ hs : StepOk pp c.pcByte c.hi c.mem c.ctl,
    let word := pp.words.ugetUInt64LE c.pcByte hs.fetchBound
    match stepHotOp pp (c.pcByte + 8) word c.hi c.mem c.ctl hs.hiSize hs.memFit hs.opOk with
    | .cont pc' hi' mem' ctl' => out = .cont pc' hi' mem' ctl'
    | .doCall =>
      ∃ hc : c.ctl.depth.toNat + 1 < maxFastDepth ∧ (word >>> 32).toUInt32.toNat < pp.fns.size,
        out = stepCallCore pp (c.pcByte + 8) c.hi c.mem c.ctl (word >>> 32).toUInt32
          (word >>> 8).toUInt8 (word >>> 16).toUInt8 hs.hiSize hs.ctlInv hc.1 hc.2
    | .doRet =>
      out = stepRetCore c.hi c.mem c.ctl (word >>> 8).toUInt8 hs.hiSize hs.ctlInv

theorem StepRes.det {pp : Prog} {c : State} {o1 o2 : StepOut}
    (h1 : StepRes pp c o1) (h2 : StepRes pp c o2) : o1 = o2 := by
  obtain ⟨hs1, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  dsimp only at h1 h2
  generalize stepHotOp pp (c.pcByte + 8)
    (pp.words.ugetUInt64LE c.pcByte hs1.fetchBound) c.hi c.mem c.ctl
    hs1.hiSize hs1.memFit hs1.opOk = r at h1 h2
  cases r with
  | cont _ _ _ _ | doRet => rw [h1, h2]
  | doCall =>
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    rw [h1, h2]

def doneWp (pp : Prog) (Q : ByteArray → List UInt64 → Prop) (c : State) : Prop :=
  ∃ mem' rets, StepRes pp c (.done mem' rets) ∧ Q mem' rets

def stepWp (pp : Prog) (c : State) (K : State → Prop) : Prop :=
  ∃ pc' hi' mem' ctl', StepRes pp c (.cont pc' hi' mem' ctl') ∧ K ⟨pc', hi', mem', ctl'⟩

def Wp (pp : Prog) (c : State) (Q : ByteArray → List UInt64 → Prop) : Prop :=
  Eventually (stepWp pp) (doneWp pp Q) c

theorem Wp.stepOk {pp : Prog} {c : State} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q) : StepOk pp c.pcByte c.hi c.mem c.ctl := by
  cases h with
  | done hd =>
    obtain ⟨_, _, hsr, _⟩ := hd
    exact hsr.1
  | step hs _ =>
    obtain ⟨_, _, _, _, hsr, _⟩ := hs
    exact hsr.1

theorem Wp.next {pp : Prog} {c : State} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q) {pcByte' : USize} {hi' mem' : ByteArray} {ctl' : CallCtl}
    (hcont : StepRes pp c (.cont pcByte' hi' mem' ctl')) :
    Wp pp ⟨pcByte', hi', mem', ctl'⟩ Q := by
  cases h with
  | done hd =>
    obtain ⟨_, _, hsr, _⟩ := hd
    cases hsr.det hcont
  | step hs hk =>
    obtain ⟨_, _, _, _, hsr, hmid⟩ := hs
    cases hsr.det hcont
    exact hk _ hmid

theorem Wp.mono {pp : Prog} {c : State} {Q₁ Q₂ : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q₁) (hQ : ∀ m r, Q₁ m r → Q₂ m r) : Wp pp c Q₂ :=
  Eventually.mono h (fun _ ⟨mem', rets, hsr, hq⟩ => ⟨mem', rets, hsr, hQ _ _ hq⟩)

structure Cfg where
  pp    : Prog
  state : State

def CfgRel (b a : Cfg) : Prop :=
  a.pp = b.pp ∧ Wp a.pp a.state (fun _ _ => True) ∧
    StepRes a.pp a.state (.cont b.state.pcByte b.state.hi b.state.mem b.state.ctl)

private theorem acc_cfgRel_of_wp (pp : Prog) {c : State} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q) : Acc CfgRel ⟨pp, c⟩ := by
  induction h with
  | done hd =>
    obtain ⟨_, _, hsr, _⟩ := hd
    exact Acc.intro _ (fun _ ⟨_, _, hcont⟩ => by cases hsr.det hcont)
  | step hs _ ih =>
    obtain ⟨_, _, _, _, hsr, hmid⟩ := hs
    exact Acc.intro _ (fun ⟨pp', c'⟩ ⟨hpp, _, hcont⟩ => by
      subst hpp
      cases c'
      cases hsr.det hcont
      exact ih _ hmid)

theorem cfgRel_wf : WellFounded CfgRel :=
  ⟨fun ⟨pp, s⟩ => by
    by_cases h : Wp pp s (fun _ _ => True)
    · exact acc_cfgRel_of_wp pp h
    · exact Acc.intro _ (fun _ ⟨_, h', _⟩ => absurd h' h)⟩

instance : WellFoundedRelation Cfg :=
  ⟨CfgRel, cfgRel_wf⟩

theorem opOk_of_hw {pp : Prog} {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {ctl : CallCtl} (hw : w = pp.words) (hs : StepOk pp pcByte hi mem ctl) :
    OpOk pp (w.ugetUInt64LE pcByte (hw ▸ hs.fetchBound)) hi mem ctl hs.hiSize := by
  subst hw
  exact hs.opOk

theorem stepHotOp_eq_of_pc {pp : Prog} {w : ByteArray} {pcByte pcNext : USize}
    {hi mem : ByteArray} {ctl : CallCtl} (hw : w = pp.words) (hpc : pcByte = pcNext - 8)
    (hs1 : StepOk pp pcByte hi mem ctl) (hs2 : StepOk pp (pcNext - 8) hi mem ctl)
    {out : HotOut}
    (hres : stepHotOp pp pcNext (w.ugetUInt64LE pcByte (hw ▸ hs1.fetchBound)) hi mem ctl
      hs1.hiSize hs1.memFit (opOk_of_hw hw hs1) = out) :
    stepHotOp pp pcNext (w.ugetUInt64LE (pcNext - 8) (hw ▸ hs2.fetchBound)) hi mem ctl
      hs2.hiSize hs2.memFit (opOk_of_hw hw hs2) = out := by
  subst hpc
  exact hres

@[specialize, noinline] def interpCallOfWp
    (pp : Prog) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (ctl : CallCtl)
    {Q : ByteArray → List UInt64 → Prop} (hw : w = pp.words)
    (h : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q)
    (hhot : stepHotOp pp pcNext (w.ugetUInt64LE (pcNext - 8) (hw ▸ h.stepOk.fetchBound))
      hi mem ctl h.stepOk.hiSize h.stepOk.memFit
      (opOk_of_hw hw h.stepOk) = .doCall)
    (k : (pp' : Prog) → (w' : ByteArray) → (pcByte' : USize) → (hi' mem' : ByteArray) →
      (ctl' : CallCtl) → pp' = pp → w' = pp'.words →
      StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') →
      ByteArray × List UInt64) : ByteArray × List UInt64 :=
  have hs := h.stepOk
  let word := w.ugetUInt64LE (pcNext - 8) (hw ▸ hs.fetchBound)
  have hb34 : word.toUInt8 = 34 := stepHotOp_ctl_byte.1 hhot
  have hok : OpOk pp word hi mem ctl hs.hiSize := opOk_of_hw hw hs
  withWordEq word (fun b1 b2 _ _ _ _ imm32 hb1 hb2 _ _ _ _ himm =>
    have hc : ctl.depth.toNat + 1 < maxFastDepth ∧ imm32.toNat < pp.fns.size := by
      subst himm
      simpa [OpOk, hb34] using hok
    match hst : stepCallCore pp pcNext hi mem ctl imm32 b1 b2 hs.hiSize hs.ctlInv hc.1 hc.2 with
    | .cont pc' hi' mem' ctl' =>
      k pp w pc' hi' mem' ctl' rfl hw (by
        subst hw hb1 hb2 himm
        refine ⟨hs, ?_⟩
        dsimp only
        have hhot' : stepHotOp pp (pcNext - 8 + 8)
            (pp.words.ugetUInt64LE (pcNext - 8) hs.fetchBound)
            hi mem ctl hs.hiSize hs.memFit hs.opOk = .doCall := by
          simpa only [usize_sub8_add8] using hhot
        rw [hhot']
        exact ⟨hc, by simpa only [usize_sub8_add8] using hst.symm⟩)
    | .done _ _ => False.elim (stepCallCore_not_done hst))

@[specialize, noinline] def interpRetOfWp
    (pp : Prog) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (ctl : CallCtl)
    {Q : ByteArray → List UInt64 → Prop} (hw : w = pp.words)
    (h : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q)
    (hhot : stepHotOp pp pcNext (w.ugetUInt64LE (pcNext - 8) (hw ▸ h.stepOk.fetchBound))
      hi mem ctl h.stepOk.hiSize h.stepOk.memFit
      (opOk_of_hw hw h.stepOk) = .doRet)
    (k : (pp' : Prog) → (w' : ByteArray) → (pcByte' : USize) → (hi' mem' : ByteArray) →
      (ctl' : CallCtl) → pp' = pp → w' = pp'.words →
      StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') →
      ByteArray × List UInt64) : ByteArray × List UInt64 :=
  have hs := h.stepOk
  let word := w.ugetUInt64LE (pcNext - 8) (hw ▸ hs.fetchBound)
  withWordEq word (fun b1 _ _ _ _ _ _ hb1 _ _ _ _ _ _ =>
    match hst : stepRetCore hi mem ctl b1 hs.hiSize hs.ctlInv with
    | .done mem' rets => (mem', rets)
    | .cont pc' hi' mem' ctl' =>
      k pp w pc' hi' mem' ctl' rfl hw (by
        subst hw hb1
        refine ⟨hs, ?_⟩
        dsimp only
        have hhot' : stepHotOp pp (pcNext - 8 + 8)
            (pp.words.ugetUInt64LE (pcNext - 8) hs.fetchBound)
            hi mem ctl hs.hiSize hs.memFit hs.opOk = .doRet := by
          simpa [usize_sub8_add8] using hhot
        rw [hhot']
        exact hst.symm))

-- 6-register-arg hot loop (`pp`, `w`, `pcByte`, `hi`, `mem`, `ctl`).
def interpOfWpLoop
    (pp : Prog) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (ctl : CallCtl)
    {Q : ByteArray → List UInt64 → Prop}
    (hw : w = pp.words)
    (h : Wp pp ⟨pcByte, hi, mem, ctl⟩ Q) : ByteArray × List UInt64 :=
  have hs := h.stepOk
  let word := ByteArray.ugetUInt64LE w pcByte (hw ▸ hs.fetchBound)
  let pcNext : USize := pcByte + 8
  have hpc : pcByte = pcNext - 8 := (usize_add8_sub8 pcByte).symm
  let kLoop := fun pp' w' pcByte' hi' mem' ctl' hpp' hw'
      (hstep : StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl')) =>
    have hst : StepRes pp ⟨pcByte, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') := hpc.symm ▸ hstep
    interpOfWpLoop pp' w' pcByte' hi' mem' ctl' hw' (hpp' ▸ h.next hst)
  match hres : stepHotOp pp pcNext word hi mem ctl
      hs.hiSize hs.memFit (opOk_of_hw hw hs) with
  | .cont pcByte' hi' mem' ctl' =>
    have hstep : StepRes pp ⟨pcByte, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') := by
      subst hw
      refine ⟨hs, ?_⟩
      dsimp only
      rw [hres]
    interpOfWpLoop pp w pcByte' hi' mem' ctl' hw (h.next hstep)
  | .doCall =>
    have h2 : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q := hpc ▸ h
    interpCallOfWp pp w pcNext hi mem ctl hw h2 (stepHotOp_eq_of_pc hw hpc hs h2.stepOk hres) kLoop
  | .doRet =>
    have h2 : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q := hpc ▸ h
    interpRetOfWp pp w pcNext hi mem ctl hw h2 (stepHotOp_eq_of_pc hw hpc hs h2.stepOk hres) kLoop
termination_by (⟨pp, ⟨pcByte, hi, mem, ctl⟩⟩ : Cfg)
decreasing_by
  all_goals
    first
      | exact ⟨rfl, h.mono (fun _ _ _ => trivial), hstep⟩
      | (subst hpp'; exact ⟨rfl, h.mono (fun _ _ _ => trivial), hst⟩)

def interpOfWp (pp : Prog) (c : State) {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q) : ByteArray × List UInt64 :=
  interpOfWpLoop pp pp.words c.pcByte c.hi c.mem c.ctl rfl h

end Lean.Kernel.LAsm.ByteInterp.Packed
