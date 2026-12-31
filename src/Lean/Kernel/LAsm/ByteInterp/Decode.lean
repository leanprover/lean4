/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Boxed
public import Lean.Kernel.LAsm.ByteInterp.Packed

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

abbrev firstSpareOp : Nat := 64
abbrev isSpareOp (n : Nat) : Prop := firstSpareOp ≤ n

@[inline] def readUInt32LENat (a : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) : UInt32 :=
  a[off].toUInt32 ||| (a[off + 1].toUInt32 <<< 8) |||
    (a[off + 2].toUInt32 <<< 16) ||| (a[off + 3].toUInt32 <<< 24)

@[inline] def readUInt64LENat (a : ByteArray) (off : Nat) (h : off + 8 ≤ a.size) : UInt64 :=
  a[off].toUInt64 ||| (a[off + 1].toUInt64 <<< 8) |||
    (a[off + 2].toUInt64 <<< 16) ||| (a[off + 3].toUInt64 <<< 24) |||
    (a[off + 4].toUInt64 <<< 32) ||| (a[off + 5].toUInt64 <<< 40) |||
    (a[off + 6].toUInt64 <<< 48) ||| (a[off + 7].toUInt64 <<< 56)

@[inline] def encodeAluWidth : AluWidth → UInt8
  | .W32 => 0
  | .W64 => 1

@[inline] def decodeAluWidth : UInt8 → Option AluWidth
  | 0 => some .W32
  | 1 => some .W64
  | _ => none

@[inline] def encodeLaneWidth : LaneWidth → UInt8
  | .W8 => 0
  | .W16 => 1
  | .W32 => 2
  | .W64 => 3

@[inline] def decodeLaneWidth : UInt8 → Option LaneWidth
  | 0 => some .W8
  | 1 => some .W16
  | 2 => some .W32
  | 3 => some .W64
  | _ => none

@[inline] def encodeBool : Bool → UInt8 :=
  Bool.toUInt8

@[inline] def decodeBool : UInt8 → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

@[inline] def encodeFloatFmt : FloatFmt → UInt8
  | .Fp32 => 0
  | .Fp64 => 1

@[inline] def decodeFloatFmt : UInt8 → Option FloatFmt
  | 0 => some .Fp32
  | 1 => some .Fp64
  | _ => none

@[inline] def encodeFCmpOp : FCmpOp → UInt8
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3
  | .gt => 4 | .ge => 5 | .uno => 6

@[inline] def decodeFCmpOp : UInt8 → Option FCmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .lt | 3 => some .le
  | 4 => some .gt | 5 => some .ge | 6 => some .uno
  | _ => none

@[inline] def decodeConst (consts : ByteArray) (idx : UInt32) : Option UInt64 :=
  if _h1 : idx.toNat < Packed.constIndexLimit then
    if h2 : idx.toNat * 8 + 8 ≤ consts.size then
      some (readUInt64LENat consts (idx.toNat * 8) h2)
    else
      none
  else
    none

@[inline] def decodeWordFields (consts : ByteArray) (op b1 b2 b3 b4 b5 b6 : UInt8)
    (imm32 : UInt32) : Option Instr :=
  let s1 : Slot := b1.toUInt16
  let s2 : Slot := b2.toUInt16
  let s3 : Slot := b3.toUInt16
  let s4 : Slot := b4.toUInt16
  let s5 : Slot := b5.toUInt16
  let imm32i : Int32 := imm32.toInt32
  let br (f : UInt32 → HotOp) : Option Instr :=
    if imm32 &&& 7 == 0 then some (.hot (f (imm32 >>> 3))) else none
  match op with
  | 0 => some (.hot (.add s1 s2 s3))
  | 1 => some (.hot (.sub s1 s2 s3))
  | 2 => some (.hot (.mul s1 s2 s3))
  | 3 => some (.hot (.and s1 s2 s3))
  | 4 => some (.hot (.or s1 s2 s3))
  | 5 => some (.hot (.xor s1 s2 s3))
  | 6 => some (.hot (.sll s1 s2 s3))
  | 7 => some (.hot (.srl s1 s2 s3))
  | 8 => some (.hot (.sra s1 s2 s3))
  | 9 => some (.hot (.lbu s1 s2 imm32i))
  | 10 => some (.hot (.lhu s1 s2 imm32i))
  | 11 => some (.hot (.lwu s1 s2 imm32i))
  | 12 => some (.hot (.ld s1 s2 imm32i))
  | 13 => some (.hot (.sb s1 s2 imm32i))
  | 14 => some (.hot (.sh s1 s2 imm32i))
  | 15 => some (.hot (.sw s1 s2 imm32i))
  | 16 => some (.hot (.sd s1 s2 imm32i))
  | 17 => some (.hot (.mov s1 s2))
  | 18 => some (.hot (.addi s1 s2 imm32i))
  | 19 => some (.hot (.andi s1 s2 imm32))
  | 20 => some (.hot (.ori s1 s2 imm32))
  | 21 => some (.hot (.xori s1 s2 imm32))
  | 22 => (decodeAluWidth b4).map (fun w => .hot (.slli s1 s2 b3 w))
  | 23 => (decodeAluWidth b4).map (fun w => .hot (.srli s1 s2 b3 w))
  | 24 => (decodeAluWidth b4).map (fun w => .hot (.srai s1 s2 b3 w))
  | 25 => some (.hot (.addzw s1 s2 s3))
  | 26 => some (.hot (.subzw s1 s2 s3))
  | 27 => some (.hot (.mulzw s1 s2 s3))
  | 28 => some (.hot (.sllzw s1 s2 s3))
  | 29 => some (.hot (.srlzw s1 s2 s3))
  | 30 => some (.hot (.srazw s1 s2 s3))
  | 31 => some (.hot (.addizw s1 s2 imm32i))
  | 32 => br .jmp
  | 33 => br (.beqz s1)
  | 34 => some (.hot (.call imm32 s1 s2))
  | 35 => some (.hot (.ret s1))
  | 36 => some (.hot (.movi s1 imm32.toUInt64))
  | 37 => (decodeConst consts imm32).map (fun c => .hot (.movi s1 c))
  | 38 =>
      (decodeAluWidth b3).bind (fun w =>
        (decodeLaneWidth b4).bind (fun mb =>
          (decodeBool b5).map (fun sg => .hot (.extNarrow s1 s2 w mb sg))))
  | 39 => if b4 < 10 then (decodeAluWidth b5).map (fun w => .hot (.cmp b4 s1 s2 s3 w)) else none
  | 40 =>
      let c := b3 &&& 0x0f
      if c < 10 then (decodeAluWidth (b3 >>> 4)).map (fun w => .hot (.cmpi c s1 s2 imm32 w))
      else none
  | 41 => some (.hot (.select s1 s2 s3 s4))
  | 42 => (decodeAluWidth b6).map (fun w => .hot (.addc s1 s2 s3 s4 s5 w))
  | 43 => (decodeAluWidth b6).map (fun w => .hot (.subb s1 s2 s3 s4 s5 w))
  | 44 => (decodeAluWidth b5).map (fun w => .hot (.umulw s1 s2 s3 s4 w))
  | 45 =>
      if b5 < 4 then (decodeAluWidth b4).map (fun w => .slow (.divRem s1 s2 s3 w b5)) else none
  | 46 =>
      if b4 < 3 then (decodeAluWidth b3).map (fun w => .slow (.bitUn s1 s2 w b4)) else none
  | 47 => (decodeAluWidth b4).map (fun w => .slow (.rotl s1 s2 s3 w))
  | 48 => (decodeAluWidth b4).map (fun w => .slow (.rotr s1 s2 s3 w))
  | 49 => (decodeAluWidth b5).map (fun w => .slow (.smulw s1 s2 s3 s4 w))
  | 50 => some (.slow .trap)
  | 51 => some (.slow (.roAddr s1 imm32))
  | 52 => some (.slow (.rwAddr s1 imm32))
  | 53 => some (.slow (.stackAlloc s1 s2 imm32 b3))
  | 54 => some (.slow (.stackFree s1))
  | 55 => (decodeFloatFmt b5).map (fun f => .fp (.fma f s1 s2 s3 s4))
  | 56 =>
      (decodeFloatFmt b3).bind (fun f =>
        (decodeAluWidth b4).map (fun w => .fp (.fptoui f w s1 s2)))
  | 57 =>
      (decodeFloatFmt b3).bind (fun f =>
        (decodeAluWidth b4).map (fun w => .fp (.fptosi f w s1 s2)))
  | 58 =>
      (decodeAluWidth b3).bind (fun w =>
        (decodeFloatFmt b4).map (fun f => .fp (.uitofp w f s1 s2)))
  | 59 =>
      (decodeAluWidth b3).bind (fun w =>
        (decodeFloatFmt b4).map (fun f => .fp (.sitofp w f s1 s2)))
  | 60 =>
      if b5 < 4 then (decodeFloatFmt b4).map (fun f => .fp (.bin b5 f s1 s2 s3)) else none
  | 61 =>
      if b4 < 3 then (decodeFloatFmt b3).map (fun f => .fp (.un b4 f s1 s2)) else none
  | 62 =>
      (decodeFloatFmt b4).bind (fun f =>
        (decodeFCmpOp b5).map (fun c => .fp (.cmp c f s1 s2 s3)))
  | 63 =>
      (decodeFloatFmt b3).bind (fun src =>
        (decodeFloatFmt b4).map (fun dst => .fp (.cvt src dst s1 s2)))
  | _ => none

def decodeWord (pp : Packed.Prog) (pc : Nat) : Option Instr :=
  let base := pc * 8
  if h : base + 8 ≤ pp.words.size then
    decodeWordFields pp.consts
      (pp.words[base]'(by omega)) (pp.words[base + 1]'(by omega))
      (pp.words[base + 2]'(by omega)) (pp.words[base + 3]'(by omega))
      (pp.words[base + 4]'(by omega)) (pp.words[base + 5]'(by omega))
      (pp.words[base + 6]'(by omega)) (readUInt32LENat pp.words (base + 4) (by omega))
  else
    none

def allIdx (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => if p i then allIdx p n (i + 1) else false

def checkMeta (P : Boxed.Prog) (pp : Packed.Prog) : Bool :=
  decide (P.code.size < codeLimit) && pp.words.size == P.code.size * 8 && pp.fns == P.fns &&
    allIdx (fun i => if h : i < pp.fns.size then (pp.fns[i]'h).numSlots.toNat ≤ 256 else true)
      pp.fns.size 0 &&
    pp.roBase == P.roBase && pp.rwBase == P.rwBase

def checkEncoded (P : Boxed.Prog) (pp : Packed.Prog) : Bool :=
  checkMeta P pp && allIdx (fun i =>
    if h : i < P.code.size then
      match decodeWord pp i with
      | some ins => ins == P.code[i]'h
      | none => false
    else true) P.code.size 0

structure EncodedValid (P : Boxed.Prog) (pp : Packed.Prog) : Prop where
  codeLimitLt : P.code.size < codeLimit
  wordsSize   : pp.words.size = P.code.size * 8
  fnsEq       : pp.fns = P.fns
  slotsLe256  : ∀ (i : Nat) (hi : i < pp.fns.size), (pp.fns[i]'hi).numSlots.toNat ≤ 256
  roBaseEq    : pp.roBase = P.roBase
  rwBaseEq    : pp.rwBase = P.rwBase
  decodeEq    : ∀ (i : Nat) (hi : i < P.code.size), decodeWord pp i = some (P.code[i]'hi)

end Lean.Kernel.LAsm.ByteInterp
