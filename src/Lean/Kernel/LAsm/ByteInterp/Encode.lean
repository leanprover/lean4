/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Decode

open Lean.Kernel.LAsm

-- Unverified 8-byte encoder; output is validated by `checkEncoded`.

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

inductive EncodeError where
  | tooManySlots  (fnIdx numSlots : Nat)
  | codeTooLarge  (codeSize : Nat)
  | constTooLarge (constCount : Nat)
  | invalidInstr  (pc : Nat)
  | checkFailed
  deriving DecidableEq, Repr

abbrev constBucketCount : Nat := 1024

@[inline] def constHash (v : UInt64) : Nat :=
  ((v ^^^ (v >>> 32) ^^^ (v >>> 17)) &&& 1023).toNat

def findInBucket (v : UInt64) : List (UInt64 × UInt32) → Option UInt32
  | [] => none
  | (k, idx) :: rest => if k == v then some idx else findInBucket v rest

@[inline] def pushUInt32LE (a : ByteArray) (v : UInt32) : ByteArray :=
  (((a.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] def pushUInt64LE (a : ByteArray) (v : UInt64) : ByteArray :=
  pushUInt32LE (pushUInt32LE a v.toUInt32) (v >>> 32).toUInt32

@[inline] def pushWord (w : ByteArray) (op b1 b2 b3 : UInt8) (imm32 : UInt32) : ByteArray :=
  pushUInt32LE ((((w.push op).push b1).push b2).push b3) imm32

@[inline] def pushWordB (w : ByteArray) (op b1 b2 b3 b4 b5 b6 b7 : UInt8) : ByteArray :=
  (((((((w.push op).push b1).push b2).push b3).push b4).push b5).push b6).push b7

structure ConstPool where
  consts  : ByteArray
  count   : Nat
  buckets : Array (List (UInt64 × UInt32))

def ConstPool.empty : ConstPool :=
  { consts := ByteArray.empty, count := 0, buckets := Array.replicate constBucketCount [] }

def ConstPool.intern (cp : ConstPool) (v : UInt64) : Except EncodeError (UInt32 × ConstPool) :=
  let h := constHash v
  let bucket := cp.buckets.getD h []
  match findInBucket v bucket with
  | some idx => .ok (idx, cp)
  | none =>
    if cp.count < Packed.constIndexLimit then
      let idx := UInt32.ofNat cp.count
      let buckets' := cp.buckets.setIfInBounds h ((v, idx) :: bucket)
      .ok (idx, { consts := pushUInt64LE cp.consts v, count := cp.count + 1, buckets := buckets' })
    else
      .error (.constTooLarge cp.count)

@[inline] def encodeSlotB (pc : Nat) (s : Slot) : Except EncodeError UInt8 :=
  if s.toNat < 256 then .ok s.toUInt8 else .error (.invalidInstr pc)

@[inline] def encodeTgtB (pc : Nat) (tgt : UInt32) : Except EncodeError UInt32 :=
  if tgt.toNat < codeLimit then .ok (tgt <<< 3) else .error (.invalidInstr pc)

@[inline] def emit2u (pc : Nat) (w : ByteArray) (op : UInt8) (d a : Slot) (imm : UInt32) :
    Except EncodeError ByteArray := do
  .ok (pushWord w op (← encodeSlotB pc d) (← encodeSlotB pc a) 0 imm)

@[inline] def emit2i (pc : Nat) (w : ByteArray) (op : UInt8) (d a : Slot) (imm : Int32) :
    Except EncodeError ByteArray :=
  emit2u pc w op d a imm.toUInt32

@[inline] def encodeCmpiMeta (code : CmpCode) (w : AluWidth) : UInt8 :=
  code ||| (encodeAluWidth w <<< 4)

@[inline] def emit2bb (pc : Nat) (w : ByteArray) (op : UInt8) (d a : Slot) (x y : UInt8) :
    Except EncodeError ByteArray := do
  .ok (pushWordB w op (← encodeSlotB pc d) (← encodeSlotB pc a) x y 0 0 0)

@[inline] def emit3bb (pc : Nat) (w : ByteArray) (op : UInt8) (d a b : Slot) (x y : UInt8) :
    Except EncodeError ByteArray := do
  .ok (pushWordB w op (← encodeSlotB pc d) (← encodeSlotB pc a) (← encodeSlotB pc b) x y 0 0)

@[inline] def emit3 (pc : Nat) (w : ByteArray) (op : UInt8) (d a b : Slot) :
    Except EncodeError ByteArray :=
  emit3bb pc w op d a b 0 0

@[inline] def emit3w (pc : Nat) (w : ByteArray) (op : UInt8) (d a b : Slot) (iw : AluWidth) :
    Except EncodeError ByteArray :=
  emit3bb pc w op d a b (encodeAluWidth iw) 0

@[inline] def emit4b (pc : Nat) (w : ByteArray) (op : UInt8) (a b c d : Slot) (x : UInt8) :
    Except EncodeError ByteArray := do
  .ok (pushWordB w op (← encodeSlotB pc a) (← encodeSlotB pc b)
    (← encodeSlotB pc c) (← encodeSlotB pc d) x 0 0)

@[inline] def emit5w (pc : Nat) (w : ByteArray) (op : UInt8) (d0 d1 a b c : Slot)
    (iw : AluWidth) : Except EncodeError ByteArray := do
  .ok (pushWordB w op (← encodeSlotB pc d0) (← encodeSlotB pc d1) (← encodeSlotB pc a)
    (← encodeSlotB pc b) (← encodeSlotB pc c) (encodeAluWidth iw) 0)

@[inline] def checkTag (pc : Nat) (tag bound : UInt8) (k : Except EncodeError ByteArray) :
    Except EncodeError ByteArray :=
  if tag < bound then k else .error (.invalidInstr pc)

def encodeHot (pc : Nat) (w : ByteArray) (cp : ConstPool) :
    HotOp → Except EncodeError (ByteArray × ConstPool)
  | .movi d imm => do
      let db ← encodeSlotB pc d
      if imm ≤ 0xffffffff then
        .ok (pushWord w 36 db 0 0 imm.toUInt32, cp)
      else
        let (idx, cp') ← cp.intern imm
        .ok (pushWord w 37 db 0 0 idx, cp')
  | op => (·, cp) <$> match op with
      | .add d a b => emit3 pc w 0 d a b
      | .sub d a b => emit3 pc w 1 d a b
      | .mul d a b => emit3 pc w 2 d a b
      | .and d a b => emit3 pc w 3 d a b
      | .or d a b => emit3 pc w 4 d a b
      | .xor d a b => emit3 pc w 5 d a b
      | .sll d a b => emit3 pc w 6 d a b
      | .srl d a b => emit3 pc w 7 d a b
      | .sra d a b => emit3 pc w 8 d a b
      | .lbu d b dp => emit2i pc w 9 d b dp
      | .lhu d b dp => emit2i pc w 10 d b dp
      | .lwu d b dp => emit2i pc w 11 d b dp
      | .ld d b dp => emit2i pc w 12 d b dp
      | .sb v b dp => emit2i pc w 13 v b dp
      | .sh v b dp => emit2i pc w 14 v b dp
      | .sw v b dp => emit2i pc w 15 v b dp
      | .sd v b dp => emit2i pc w 16 v b dp
      | .mov d a => emit2bb pc w 17 d a 0 0
      | .addi d a im => emit2i pc w 18 d a im
      | .andi d a im => emit2u pc w 19 d a im
      | .ori d a im => emit2u pc w 20 d a im
      | .xori d a im => emit2u pc w 21 d a im
      | .slli d a n iw => emit2bb pc w 22 d a n (encodeAluWidth iw)
      | .srli d a n iw => emit2bb pc w 23 d a n (encodeAluWidth iw)
      | .srai d a n iw => emit2bb pc w 24 d a n (encodeAluWidth iw)
      | .addzw d a b => emit3 pc w 25 d a b
      | .subzw d a b => emit3 pc w 26 d a b
      | .mulzw d a b => emit3 pc w 27 d a b
      | .sllzw d a b => emit3 pc w 28 d a b
      | .srlzw d a b => emit3 pc w 29 d a b
      | .srazw d a b => emit3 pc w 30 d a b
      | .addizw d a im => emit2i pc w 31 d a im
      | .jmp tgt => pushWord w 32 0 0 0 <$> encodeTgtB pc tgt
      | .beqz c tgt => do .ok (pushWord w 33 (← encodeSlotB pc c) 0 0 (← encodeTgtB pc tgt))
      | .call fn a r => emit2u pc w 34 a r fn
      | .ret r => (fun rb => pushWordB w 35 rb 0 0 0 0 0 0) <$> encodeSlotB pc r
      | .movi _ _ => .error (.invalidInstr pc)
      | .extNarrow d a iw mb sg => do
          .ok (pushWordB w 38 (← encodeSlotB pc d) (← encodeSlotB pc a)
            (encodeAluWidth iw) (encodeLaneWidth mb) (encodeBool sg) 0 0)
      | .cmp c d a b iw => checkTag pc c 10 (emit3bb pc w 39 d a b c (encodeAluWidth iw))
      | .cmpi c d a im iw => checkTag pc c 10 (do
          .ok (pushWord w 40 (← encodeSlotB pc d) (← encodeSlotB pc a) (encodeCmpiMeta c iw) im))
      | .select d c a b => emit4b pc w 41 d c a b 0
      | .addc d0 d1 a b c iw => emit5w pc w 42 d0 d1 a b c iw
      | .subb d0 d1 a b c iw => emit5w pc w 43 d0 d1 a b c iw
      | .umulw d0 d1 a b iw => emit4b pc w 44 d0 d1 a b (encodeAluWidth iw)

def encodeSlow (pc : Nat) (w : ByteArray) : SlowOp → Except EncodeError ByteArray
  | .divRem d a b iw tag => checkTag pc tag 4 (emit3bb pc w 45 d a b (encodeAluWidth iw) tag)
  | .bitUn d a iw tag => checkTag pc tag 3 (emit2bb pc w 46 d a (encodeAluWidth iw) tag)
  | .rotl d a am iw => emit3w pc w 47 d a am iw
  | .rotr d a am iw => emit3w pc w 48 d a am iw
  | .smulw d0 d1 a b iw => emit4b pc w 49 d0 d1 a b (encodeAluWidth iw)
  | .trap => .ok (pushWordB w 50 0 0 0 0 0 0 0)
  | .roAddr d off => (fun db => pushWord w 51 db 0 0 off) <$> encodeSlotB pc d
  | .rwAddr d off => (fun db => pushWord w 52 db 0 0 off) <$> encodeSlotB pc d
  | .stackAlloc d sv sz lg => do
      .ok (pushWord w 53 (← encodeSlotB pc d) (← encodeSlotB pc sv) lg sz)
  | .stackFree sv => (fun sb => pushWordB w 54 sb 0 0 0 0 0 0) <$> encodeSlotB pc sv

def encodeFp (pc : Nat) (w : ByteArray) : FpOp → Except EncodeError ByteArray
  | .fma f d a b c => emit4b pc w 55 d a b c (encodeFloatFmt f)
  | .fptoui f iw d a => emit2bb pc w 56 d a (encodeFloatFmt f) (encodeAluWidth iw)
  | .fptosi f iw d a => emit2bb pc w 57 d a (encodeFloatFmt f) (encodeAluWidth iw)
  | .uitofp iw f d a => emit2bb pc w 58 d a (encodeAluWidth iw) (encodeFloatFmt f)
  | .sitofp iw f d a => emit2bb pc w 59 d a (encodeAluWidth iw) (encodeFloatFmt f)
  | .bin tag f d a b => checkTag pc tag 4 (emit3bb pc w 60 d a b (encodeFloatFmt f) tag)
  | .un tag f d a => checkTag pc tag 3 (emit2bb pc w 61 d a (encodeFloatFmt f) tag)
  | .cmp c f d a b => emit3bb pc w 62 d a b (encodeFloatFmt f) (encodeFCmpOp c)
  | .cvt src dst d a => emit2bb pc w 63 d a (encodeFloatFmt src) (encodeFloatFmt dst)

def checkFnSlotsLoop (fns : Array FnMeta) (i : Nat) : Except EncodeError Unit :=
  if h : i < fns.size then
    let ns := (fns[i]'h).numSlots.toNat
    if ns ≤ 256 then checkFnSlotsLoop fns (i + 1) else .error (.tooManySlots i ns)
  else
    .ok ()
termination_by fns.size - i

def encodeCodeLoop (code : Array Instr) (pc : Nat) (w : ByteArray) (cp : ConstPool) :
    Except EncodeError (ByteArray × ByteArray) := do
  if h : pc < code.size then
    let (w', cp') ←
      match code[pc]'h with
      | .hot op => encodeHot pc w cp op
      | .slow op => (·, cp) <$> encodeSlow pc w op
      | .fp op => (·, cp) <$> encodeFp pc w op
    encodeCodeLoop code (pc + 1) w' cp'
  else
    .ok (w, cp.consts)
termination_by code.size - pc

def Boxed.Prog.encode (P : Boxed.Prog) : Except EncodeError Packed.Prog := do
  if P.code.size ≥ codeLimit then throw (.codeTooLarge P.code.size)
  checkFnSlotsLoop P.fns 0
  let (words, consts) ←
    encodeCodeLoop P.code 0 (ByteArray.emptyWithCapacity (P.code.size * 8)) ConstPool.empty
  .ok {
    words, consts
    fns := P.fns
    roBase := P.roBase, rwBase := P.rwBase
  }

def Boxed.Prog.encodeChecked (P : Boxed.Prog) : Except EncodeError Packed.Prog := do
  let pp ← P.encode
  if checkEncoded P pp then .ok pp else .error .checkFailed

theorem checkEncoded_of_encodeChecked {P : Boxed.Prog} {pp : Packed.Prog}
    (h : P.encodeChecked = .ok pp) : checkEncoded P pp = true := by
  unfold Boxed.Prog.encodeChecked at h
  dsimp only [bind, Except.bind] at h
  cases hp : P.encode with
  | error _ => rw [hp] at h; cases h
  | ok pp' =>
    rw [hp] at h
    dsimp only at h
    split at h
    · cases h; assumption
    · cases h

end Lean.Kernel.LAsm.ByteInterp

end

section SmokeGuards

open Lean.Kernel.LAsm.ByteInterp

def allOpsCode : Array Instr := #[
  .hot (.add 1 2 3), .hot (.sub 4 5 6), .hot (.mul 7 8 9), .hot (.and 10 11 12),
  .hot (.or 13 14 15), .hot (.xor 16 17 18), .hot (.sll 19 20 21), .hot (.srl 22 23 24),
  .hot (.sra 25 26 27), .hot (.lbu 1 2 (-1)), .hot (.lhu 18 19 (-2)), .hot (.lwu 3 4 16),
  .hot (.ld 5 6 (-2147483648)), .hot (.sb 7 8 (-7)), .hot (.sh 20 21 6), .hot (.sw 9 10 256),
  .hot (.sd 11 12 4096), .hot (.mov 28 29), .hot (.addi 3 4 (-42)), .hot (.andi 5 6 0xff00ff00),
  .hot (.ori 7 8 0x00ff00ff), .hot (.xori 9 10 0x13579bdf), .hot (.slli 11 12 7 .W64),
  .hot (.srli 13 14 5 .W32), .hot (.srai 15 16 3 .W64), .hot (.addzw 1 2 3), .hot (.subzw 4 5 6),
  .hot (.mulzw 7 8 9), .hot (.sllzw 10 11 12), .hot (.srlzw 13 14 15), .hot (.srazw 16 17 18),
  .hot (.addizw 19 20 (-1000)), .hot (.jmp 0), .hot (.beqz 1 2), .hot (.call 0 15 16),
  .hot (.ret 17), .hot (.movi 1 0xdeadbeef), .hot (.movi 2 0x123456789abcdef0),
  .hot (.extNarrow 17 18 .W64 .W16 true), .hot (.cmp 9 19 20 21 .W32),
  .hot (.cmpi 6 22 23 0x80000001 .W64), .hot (.select 24 25 26 27), .hot (.addc 1 2 3 4 5 .W64),
  .hot (.subb 6 7 8 9 10 .W32), .hot (.umulw 11 12 13 14 .W64), .slow (.divRem 1 2 3 .W64 3),
  .slow (.bitUn 4 5 .W32 2), .slow (.rotl 6 7 8 .W64), .slow (.rotr 10 11 12 .W32),
  .slow (.smulw 14 15 16 17 .W64), .slow .trap, .slow (.roAddr 4 0x12345678),
  .slow (.rwAddr 5 0x87654321), .slow (.stackAlloc 6 7 1024 4), .slow (.stackFree 7),
  .fp (.fma .Fp64 2 4 6 8), .fp (.fptoui .Fp64 .W64 18 19), .fp (.fptosi .Fp32 .W32 20 21),
  .fp (.uitofp .W64 .Fp64 22 23), .fp (.sitofp .W32 .Fp32 24 25), .fp (.bin 3 .Fp64 1 3 5),
  .fp (.un 2 .Fp32 9 10), .fp (.cmp .uno .Fp32 11 12 13), .fp (.cvt .Fp32 .Fp64 14 16),
  .hot (.movi 255 0x123456789abcdef0), .hot (.extNarrow 254 255 .W32 .W64 false)
]

def allOpsProg : Boxed.Prog :=
  { code := allOpsCode
    fns := #[{
      entry := 0, codeLen := UInt32.ofNat allOpsCode.size
      arity := 1, retCount := 1, numSlots := 256
    }]
    roBase := 0x1000, rwBase := 0x2000 }

theorem allOpsProg_kernel_check :
    (match Boxed.Prog.encode allOpsProg with
    | .ok pp => checkEncoded allOpsProg pp && pp.consts.size == 8
    | .error _ => false) = true := by
  decide +kernel

theorem smoke_spare_and_errors :
    ((decodeWordFields ByteArray.empty 64 0 0 0 0 0 0 0 == none) &&
      (decodeWordFields ByteArray.empty 255 0 0 0 0 0 0 0 == none) &&
      (decodeFCmpOp 7 == none) &&
      (decodeWordFields ByteArray.empty 32 0 0 0 0 0 0 4 == none) &&
      (match Boxed.Prog.encode { allOpsProg with fns := #[{
          entry := 0, codeLen := 1, arity := 0, retCount := 0, numSlots := 257 }] } with
        | .error (.tooManySlots 0 257) => true
        | _ => false) &&
      ([.hot (.cmp 10 0 1 2 .W64), .hot (.cmpi 10 0 1 0 .W64),
        .hot (.jmp (UInt32.ofNat codeLimit)), .hot (.add 256 0 1),
        .slow (.divRem 0 1 2 .W64 4), .slow (.bitUn 0 1 .W64 3),
        .fp (.bin 4 .Fp64 0 1 2), .fp (.un 3 .Fp64 0 1)].all (fun ins =>
        Boxed.Prog.encode { code := #[ins], fns := #[] } matches .error (.invalidInstr 0)))) =
      true := by
  decide +kernel

end SmokeGuards
