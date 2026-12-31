/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Mem
public import Lean.Kernel.LAsm.ByteInterp.Instr
public import Lean.Kernel.LAsm.ByteInterp.Eventually

open Lean.Kernel.LAsm

-- `.W32` slots are zero-extended (`< 2 ^ 32`); slabs match saved `oldSp`, not frame depth.

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

structure Boxed.Prog where
  code    : Array Instr
  fns     : Array FnMeta
  roBase  : UInt64 := 0
  rwBase  : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

def Instr.wf (P : Boxed.Prog) (curFnIdx : Nat) (fn : FnMeta) : Instr → Bool
  | .hot op =>
      op.wf P.fns curFnIdx fn.entry.toNat fn.codeLen.toNat fn.numSlots.toNat fn.retCount.toNat
  | .slow op => op.wf fn.numSlots.toNat
  | .fp op => op.wf fn.numSlots.toNat

structure FnMeta.Wf (P : Boxed.Prog) (curFnIdx : Nat) (fn : FnMeta) : Prop where
  codeBound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size
  codeLenPos : 0 < fn.codeLen.toNat
  arityLe : fn.arity.toNat ≤ fn.numSlots.toNat
  retCountLe : fn.retCount.toNat ≤ fn.numSlots.toNat
  instrWf : ∀ (pc : Nat), fn.entry.toNat ≤ pc → (hlt : pc < fn.entry.toNat + fn.codeLen.toNat) →
    (P.code[pc]'(Nat.lt_of_lt_of_le hlt codeBound)).wf P curFnIdx fn = true
  termEnd : ∀ (pc : Nat), fn.entry.toNat ≤ pc → (hlt : pc < fn.entry.toNat + fn.codeLen.toNat) →
    pc + 1 = fn.entry.toNat + fn.codeLen.toNat →
    (P.code[pc]'(Nat.lt_of_lt_of_le hlt codeBound)).isTerminator = true

-- `HotOp.wf` also requires `fnIdx < curFnIdx` (acyclic calls).
structure Boxed.Prog.Wf (P : Boxed.Prog) : Prop where
  codeSizeLimit : P.code.size < codeLimit
  fnsSizeLe : P.fns.size ≤ maxFastDepth
  fnsWf : ∀ (i : Nat) (hi : i < P.fns.size), (P.fns[i]'hi).Wf P i

end Lean.Kernel.LAsm.ByteInterp

namespace Lean.Kernel.LAsm.ByteInterp.Boxed

structure SavedFrame where
  pc       : UInt32
  frame    : List UInt64
  retBase  : Slot
  retCount : UInt16
  deriving DecidableEq, Repr, Inhabited

structure State where
  pc       : UInt32
  frame    : List UInt64
  romem    : Mem 64
  m        : Mem 64
  stk      : List SavedFrame
  retCount : UInt16
  sp       : UInt64
  spLo     : UInt64
  spInit   : UInt64
  slabs    : List (BitVec 64 × Nat × UInt64) := []
  deriving Inhabited

def frameGet (f : List UInt64) (s : Slot) : UInt64 :=
  f.getD s.toNat 0

def frameSet (f : List UInt64) (s : Slot) (v : UInt64) : List UInt64 :=
  f.set s.toNat v

def readSlice (f : List UInt64) (base : Nat) : Nat → List UInt64
  | 0 => []
  | k + 1 => f.getD base 0 :: readSlice f (base + 1) k

def writeSlice (f : List UInt64) (base : Nat) : List UInt64 → List UInt64
  | [] => f
  | v :: vs => writeSlice (f.set base v) (base + 1) vs

def initFrame (numSlots : Nat) (args : List UInt64) : List UInt64 :=
  args.take numSlots ++ List.replicate (numSlots - args.length) 0

def State.init (fn : FnMeta) (args : List UInt64) (romem m : Mem 64) (sp spLo : UInt64) : State :=
  { pc := fn.entry
    frame := initFrame fn.numSlots.toNat args
    romem
    m
    stk := []
    retCount := fn.retCount
    sp
    spLo
    spInit := sp
    slabs := [] }

@[inline] def dispAddr (base : UInt64) (disp : Int32) : BitVec 64 :=
  (base + sext32i disp).toBitVec

@[inline] def stackAllocPtr (sp : UInt64) (size : UInt32) (alignLog2 : UInt8) : BitVec 64 :=
  ((sp - size.toUInt64) &&& alignMask alignLog2).toBitVec

def inRange (p : BitVec 64) (n : Nat) (a : BitVec 64) : Bool :=
  decide ((a - p).toNat < n)

def unmapRegion (m : Mem 64) (p : BitVec 64) (n : Nat) : Mem 64 :=
  fun a => if inRange p n a then none else m a

def allUnmapped (m : Mem 64) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → m (p + BitVec.ofNat 64 i) = none

def memLoad (m : Mem 64) (a : BitVec 64) (k : Nat) : Option UInt64 :=
  match m.loadBytes a k with
  | some bs => some (UInt64.ofNat (Nat.ofBytes bs))
  | none => none

def memStore (m : Mem 64) (a : BitVec 64) (v : UInt64) (k : Nat) : Option (Mem 64) :=
  if (m.loadBytes a k).isSome then some (m.storeBytes a (Nat.toBytes k v.toNat)) else none

def stackAllocOk (s : State) (size : UInt32) (alignLog2 : UInt8) : Prop :=
  let pBv := stackAllocPtr s.sp size alignLog2
  let p : UInt64 := UInt64.ofBitVec pBv
  alignLog2 ≤ 12 ∧ size.toNat < 2 ^ 31 ∧ s.sp ≤ s.spInit ∧ size.toUInt64 ≤ s.sp ∧
    0 < p ∧ s.spLo ≤ p ∧ p.toNat + size.toNat ≤ s.spInit.toNat ∧
    allUnmapped (s.romem.union s.m) pBv size.toNat

def stackAllocNextState (s : State) (d saveSlot : Slot) (size : UInt32) (alignLog2 : UInt8)
    (bs : List UInt8) : State :=
  let pBv := stackAllocPtr s.sp size alignLog2
  let p : UInt64 := UInt64.ofBitVec pBv
  { s with
    pc := s.pc + 1
    frame := frameSet (frameSet s.frame saveSlot s.sp) d p
    m := s.m.union (bs.At pBv)
    sp := p
    slabs := (pBv, size.toNat, s.sp) :: s.slabs }

def callNextState (s : State) (callee : FnMeta) (argBase retBase : Slot)
    (tail : List UInt64) : State :=
  let args := readSlice s.frame argBase.toNat callee.arity.toNat
  let sf : SavedFrame := { pc := s.pc + 1, frame := s.frame, retBase, retCount := s.retCount }
  { s with
    pc := callee.entry
    frame := args ++ tail
    stk := sf :: s.stk
    retCount := callee.retCount }

def hotWp (P : Prog) (s : State) (op : HotOp) (K : State → Prop) : Prop :=
  match op with
  | .add d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a + frameGet s.frame b) }
  | .sub d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a - frameGet s.frame b) }
  | .mul d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a * frameGet s.frame b) }
  | .and d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a &&& frameGet s.frame b) }
  | .or d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a ||| frameGet s.frame b) }
  | .xor d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a ^^^ frameGet s.frame b) }
  | .sll d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a <<< (frameGet s.frame b &&& 63)) }
  | .srl d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (frameGet s.frame a >>> (frameGet s.frame b &&& 63)) }
  | .sra d a b =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (interpAshr64 (frameGet s.frame a) (frameGet s.frame b)) }
  | .lbu d base disp =>
      ∃ v, memLoad (s.romem.union s.m) (dispAddr (frameGet s.frame base) disp) 1 = some v ∧
        K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .lhu d base disp =>
      ∃ v, memLoad (s.romem.union s.m) (dispAddr (frameGet s.frame base) disp) 2 = some v ∧
        K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .lwu d base disp =>
      ∃ v, memLoad (s.romem.union s.m) (dispAddr (frameGet s.frame base) disp) 4 = some v ∧
        K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .ld d base disp =>
      ∃ v, memLoad (s.romem.union s.m) (dispAddr (frameGet s.frame base) disp) 8 = some v ∧
        K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .sb v base disp =>
      ∃ m', memStore s.m (dispAddr (frameGet s.frame base) disp) (frameGet s.frame v) 1 = some m' ∧
        K { s with pc := s.pc + 1, m := m' }
  | .sh v base disp =>
      ∃ m', memStore s.m (dispAddr (frameGet s.frame base) disp) (frameGet s.frame v) 2 = some m' ∧
        K { s with pc := s.pc + 1, m := m' }
  | .sw v base disp =>
      ∃ m', memStore s.m (dispAddr (frameGet s.frame base) disp) (frameGet s.frame v) 4 = some m' ∧
        K { s with pc := s.pc + 1, m := m' }
  | .sd v base disp =>
      ∃ m', memStore s.m (dispAddr (frameGet s.frame base) disp) (frameGet s.frame v) 8 = some m' ∧
        K { s with pc := s.pc + 1, m := m' }
  | .mov d a =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (frameGet s.frame a) }
  | .addi d a imm =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (frameGet s.frame a + sext32i imm) }
  | .andi d a imm =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (frameGet s.frame a &&& imm.toUInt64) }
  | .ori d a imm =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (frameGet s.frame a ||| imm.toUInt64) }
  | .xori d a imm =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (frameGet s.frame a ^^^ imm.toUInt64) }
  | .slli d a amt w =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (interpSlli (w == .W64) (frameGet s.frame a) amt) }
  | .srli d a amt w =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (interpSrli (w == .W64) (frameGet s.frame a) amt) }
  | .srai d a amt w =>
      K { s with
        pc := s.pc + 1
        frame := frameSet s.frame d (interpSrai (w == .W64) (frameGet s.frame a) amt) }
  | .addzw d a b =>
      let v := (frameGet s.frame a + frameGet s.frame b) &&& 0xffffffff
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .subzw d a b =>
      let v := (frameGet s.frame a - frameGet s.frame b) &&& 0xffffffff
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .mulzw d a b =>
      let v := (frameGet s.frame a * frameGet s.frame b) &&& 0xffffffff
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .sllzw d a b =>
      let v := (frameGet s.frame a <<< (frameGet s.frame b &&& 31)) &&& 0xffffffff
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .srlzw d a b =>
      let v := frameGet s.frame a >>> (frameGet s.frame b &&& 31)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .srazw d a b =>
      let v := interpAshr32 (frameGet s.frame a) (frameGet s.frame b)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .addizw d a imm =>
      let v := (frameGet s.frame a + sext32i imm) &&& 0xffffffff
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .jmp tgt =>
      K { s with pc := tgt }
  | .beqz c tgt =>
      K { s with pc := if frameGet s.frame c == 0 then tgt else s.pc + 1 }
  | .call fnIdx argBase retBase =>
      ∃ callee, P.fns[fnIdx.toNat]? = some callee ∧
        ∀ tail : List UInt64, tail.length = callee.numSlots.toNat - callee.arity.toNat →
          K (callNextState s callee argBase retBase tail)
  | .ret resBase =>
      let rets := readSlice s.frame resBase.toNat s.retCount.toNat
      match s.stk with
      | [] => False
      | sf :: rest =>
        K { s with
          pc := sf.pc
          frame := writeSlice sf.frame sf.retBase.toNat rets
          stk := rest
          retCount := sf.retCount }
  | .movi d imm =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d imm }
  | .extNarrow d a w b sg =>
      let v := interpExtNarrow w b sg (frameGet s.frame a)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .cmp code d a b w =>
      let v := interpCmpW code w (frameGet s.frame a) (frameGet s.frame b)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .cmpi code d a imm w =>
      let v := interpCmpW code w (frameGet s.frame a) (cmpiImm code w imm)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .select d c a b =>
      let v := if frameGet s.frame c != 0 then frameGet s.frame a else frameGet s.frame b
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .addc d0 d1 a b c w =>
      let r := interpAddc w (frameGet s.frame a) (frameGet s.frame b) (frameGet s.frame c)
      K { s with pc := s.pc + 1, frame := frameSet (frameSet s.frame d0 r.1) d1 r.2 }
  | .subb d0 d1 a b c w =>
      let r := interpSubb w (frameGet s.frame a) (frameGet s.frame b) (frameGet s.frame c)
      K { s with pc := s.pc + 1, frame := frameSet (frameSet s.frame d0 r.1) d1 r.2 }
  | .umulw dlo dhi a b w =>
      let r := interpUmulw w (frameGet s.frame a) (frameGet s.frame b)
      K { s with pc := s.pc + 1, frame := frameSet (frameSet s.frame dlo r.1) dhi r.2 }

def slowWp (P : Prog) (s : State) (op : SlowOp) (K : State → Prop) : Prop :=
  match op with
  | .divRem d a b w tag =>
      let va := frameGet s.frame a
      let vb := frameGet s.frame b
      match tag with
      | 0 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (va / vb) }
      | 1 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (va % vb) }
      | 2 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (interpSdiv w va vb) }
      | 3 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (interpSrem w va vb) }
      | _ => False
  | .bitUn d a w tag =>
      let va := frameGet s.frame a
      match tag with
      | 0 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (interpClz w va) }
      | 1 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (interpCtz w va) }
      | 2 => K { s with pc := s.pc + 1, frame := frameSet s.frame d (interpPopcnt w va) }
      | _ => False
  | .rotl d a amt w =>
      let v := interpRotl w (frameGet s.frame a) (frameGet s.frame amt)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .rotr d a amt w =>
      let v := interpRotr w (frameGet s.frame a) (frameGet s.frame amt)
      K { s with pc := s.pc + 1, frame := frameSet s.frame d v }
  | .smulw dlo dhi a b w =>
      let r := interpSmulw w (frameGet s.frame a) (frameGet s.frame b)
      K { s with pc := s.pc + 1, frame := frameSet (frameSet s.frame dlo r.1) dhi r.2 }
  | .trap => False
  | .roAddr d off =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (P.roBase + off.toUInt64) }
  | .rwAddr d off =>
      K { s with pc := s.pc + 1, frame := frameSet s.frame d (P.rwBase + off.toUInt64) }
  | .stackAlloc d saveSlot size alignLog2 =>
      stackAllocOk s size alignLog2 ∧
        ∀ bs : List UInt8, bs.length = size.toNat →
          K (stackAllocNextState s d saveSlot size alignLog2 bs)
  | .stackFree saveSlot =>
      match s.slabs with
      | [] => False
      | (pBv, sz, oldSp) :: restSlabs =>
        frameGet s.frame saveSlot = oldSp ∧
          K { s with
            pc := s.pc + 1
            m := unmapRegion s.m pBv sz
            sp := oldSp
            slabs := restSlabs }

def interpFp (s : State) (op : FpOp) : State :=
  let v : UInt64 :=
    match op with
    | .fma f _ a b c => floatFma f (frameGet s.frame a) (frameGet s.frame b) (frameGet s.frame c)
    | .fptoui f w _ a => fpToUi f w (frameGet s.frame a)
    | .fptosi f w _ a => fpToSi f w (frameGet s.frame a)
    | .uitofp w f _ a => uiToFp w f (frameGet s.frame a)
    | .sitofp w f _ a => siToFp w f (frameGet s.frame a)
    | .bin tag f _ a b => interpFpBin tag f (frameGet s.frame a) (frameGet s.frame b)
    | .un tag f _ a => interpFpUn tag f (frameGet s.frame a)
    | .cmp c f _ a b => encBool (floatCmp c f (frameGet s.frame a) (frameGet s.frame b))
    | .cvt src dst _ a => floatCvt src dst (frameGet s.frame a)
  match op with
  | .fma _ d .. | .fptoui _ _ d _ | .fptosi _ _ d _ | .uitofp _ _ d _ | .sitofp _ _ d _
  | .bin _ _ d .. | .un _ _ d _ | .cmp _ _ d .. | .cvt _ _ d _ =>
      { s with pc := s.pc + 1, frame := frameSet s.frame d v }

def instrWp (P : Prog) (s : State) (ins : Instr) (K : State → Prop) : Prop :=
  match ins with
  | .hot op => hotWp P s op K
  | .slow op => slowWp P s op K
  | .fp op => K (interpFp s op)

def stepWp (P : Prog) (s : State) (K : State → Prop) : Prop :=
  match P.code[s.pc.toNat]? with
  | some ins => instrWp P s ins K
  | none => False

def doneWp (P : Prog) (Q : Mem 64 → List UInt64 → Prop) (s : State) : Prop :=
  ∃ resBase : Slot, P.code[s.pc.toNat]? = some (.hot (.ret resBase)) ∧ s.stk = [] ∧
    Q s.m (readSlice s.frame resBase.toNat s.retCount.toNat)

def Wp (P : Prog) (s : State) (Q : Mem 64 → List UInt64 → Prop) : Prop :=
  Eventually (stepWp P) (doneWp P Q) s

end Lean.Kernel.LAsm.ByteInterp.Boxed
