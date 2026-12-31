/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.OpInterp
public import Lean.Kernel.LAsm.ByteInterp.Float

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

abbrev Slot := UInt16

inductive HotOp where
  | add (d a b : Slot)
  | sub (d a b : Slot)
  | mul (d a b : Slot)
  | and (d a b : Slot)
  | or (d a b : Slot)
  | xor (d a b : Slot)
  | sll (d a b : Slot)
  | srl (d a b : Slot)
  | sra (d a b : Slot)
  | lbu (d base : Slot) (disp : Int32)
  | lhu (d base : Slot) (disp : Int32)
  | lwu (d base : Slot) (disp : Int32)
  | ld (d base : Slot) (disp : Int32)
  | sb (v base : Slot) (disp : Int32)
  | sh (v base : Slot) (disp : Int32)
  | sw (v base : Slot) (disp : Int32)
  | sd (v base : Slot) (disp : Int32)
  | mov (d a : Slot)
  | addi (d a : Slot) (imm : Int32)
  | andi (d a : Slot) (imm : UInt32)
  | ori (d a : Slot) (imm : UInt32)
  | xori (d a : Slot) (imm : UInt32)
  | slli (d a : Slot) (amt : UInt8) (w : AluWidth)
  | srli (d a : Slot) (amt : UInt8) (w : AluWidth)
  | srai (d a : Slot) (amt : UInt8) (w : AluWidth)
  | addzw (d a b : Slot)
  | subzw (d a b : Slot)
  | mulzw (d a b : Slot)
  | sllzw (d a b : Slot)
  | srlzw (d a b : Slot)
  | srazw (d a b : Slot)
  | addizw (d a : Slot) (imm : Int32)
  | jmp (tgt : UInt32)
  | beqz (c : Slot) (tgt : UInt32)
  | call (fnIdx : UInt32) (argBase retBase : Slot)
  | ret (resBase : Slot)
  | movi (d : Slot) (imm : UInt64)
  | extNarrow (d a : Slot) (w : AluWidth) (b : LaneWidth) (signed : Bool)
  | cmp (code : CmpCode) (d a b : Slot) (w : AluWidth)
  | cmpi (code : CmpCode) (d a : Slot) (imm : UInt32) (w : AluWidth)
  | select (d c a b : Slot)
  | addc (d0 d1 a b c : Slot) (w : AluWidth)
  | subb (d0 d1 a b c : Slot) (w : AluWidth)
  | umulw (dlo dhi a b : Slot) (w : AluWidth)
  deriving DecidableEq, Repr, Inhabited

inductive SlowOp where
  | divRem (d a b : Slot) (w : AluWidth) (tag : UInt8)
  | bitUn (d a : Slot) (w : AluWidth) (tag : UInt8)
  | rotl (d a amt : Slot) (w : AluWidth)
  | rotr (d a amt : Slot) (w : AluWidth)
  | smulw (dlo dhi a b : Slot) (w : AluWidth)
  | trap
  | roAddr (d : Slot) (off : UInt32)
  | rwAddr (d : Slot) (off : UInt32)
  | stackAlloc (d saveSlot : Slot) (size : UInt32) (alignLog2 : UInt8)
  | stackFree (saveSlot : Slot)
  deriving DecidableEq, Repr

instance : Inhabited SlowOp :=
  ⟨.trap⟩

inductive FpOp where
  | fma (f : FloatFmt) (d a b c : Slot)
  | fptoui (f : FloatFmt) (w : AluWidth) (d a : Slot)
  | fptosi (f : FloatFmt) (w : AluWidth) (d a : Slot)
  | uitofp (w : AluWidth) (f : FloatFmt) (d a : Slot)
  | sitofp (w : AluWidth) (f : FloatFmt) (d a : Slot)
  | bin (tag : UInt8) (f : FloatFmt) (d a b : Slot)
  | un (tag : UInt8) (f : FloatFmt) (d a : Slot)
  | cmp (c : FCmpOp) (f : FloatFmt) (d a b : Slot)
  | cvt (src dst : FloatFmt) (d a : Slot)
  deriving DecidableEq, Repr

instance : Inhabited FpOp :=
  ⟨.bin 0 .Fp64 0 0 0⟩

inductive Instr
  | hot (op : HotOp)
  | slow (op : SlowOp)
  | fp (op : FpOp)
  deriving DecidableEq, Repr, Inhabited

def codeLimit : Nat :=
  536870912

def maxFastDepth : Nat :=
  65536

structure FnMeta where
  entry    : UInt32
  codeLen  : UInt32
  arity    : UInt16
  retCount : UInt16
  numSlots : UInt16
  deriving DecidableEq, Repr, Inhabited

def Instr.isTerminator : Instr → Bool
  | .hot (.jmp _) | .hot (.ret _) | .slow .trap => true
  | _ => false

def Instr.tgt? : Instr → Option UInt32
  | .hot (.jmp tgt) | .hot (.beqz _ tgt) => some tgt
  | _ => none

def HotOp.wf (fns : Array FnMeta) (curFnIdx entry codeLen numSlots retCount : Nat) :
    HotOp → Bool
  | .add d a b | .sub d a b | .mul d a b | .and d a b | .or d a b | .xor d a b
  | .sll d a b | .srl d a b | .sra d a b
  | .addzw d a b | .subzw d a b | .mulzw d a b
  | .sllzw d a b | .srlzw d a b | .srazw d a b =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .lbu d a _ | .lhu d a _ | .lwu d a _ | .ld d a _
  | .sb d a _ | .sh d a _ | .sw d a _ | .sd d a _
  | .mov d a | .addi d a _ | .andi d a _ | .ori d a _ | .xori d a _
  | .slli d a _ _ | .srli d a _ _ | .srai d a _ _
  | .addizw d a _ | .extNarrow d a _ _ _ =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots)
  | .jmp tgt =>
      decide (entry ≤ tgt.toNat) && decide (tgt.toNat < entry + codeLen)
  | .beqz c tgt =>
      decide (c.toNat < numSlots) &&
        decide (entry ≤ tgt.toNat) && decide (tgt.toNat < entry + codeLen)
  | .call fnIdx argBase retBase =>
      if h : fnIdx.toNat < fns.size then
        let c := fns[fnIdx.toNat]'h
        decide (fnIdx.toNat < curFnIdx) &&
          decide (argBase.toNat + c.arity.toNat ≤ numSlots) &&
          decide (retBase.toNat + c.retCount.toNat ≤ numSlots)
      else
        false
  | .ret resBase =>
      decide (resBase.toNat + retCount ≤ numSlots)
  | .movi d _ =>
      decide (d.toNat < numSlots)
  | .cmp code d a b _ =>
      decide (code.toNat < 10) && decide (d.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .cmpi code d a _ _ =>
      decide (code.toNat < 10) && decide (d.toNat < numSlots) && decide (a.toNat < numSlots)
  | .select d c a b | .umulw d c a b _ =>
      decide (d.toNat < numSlots) && decide (c.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .addc d0 d1 a b c _ | .subb d0 d1 a b c _ =>
      decide (d0.toNat < numSlots) && decide (d1.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots) && decide (c.toNat < numSlots)

def SlowOp.wf (numSlots : Nat) : SlowOp → Bool
  | .divRem d a b _ tag =>
      decide (tag.toNat < 4) && decide (d.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .bitUn d a _ tag =>
      decide (tag.toNat < 3) && decide (d.toNat < numSlots) && decide (a.toNat < numSlots)
  | .rotl d a amt _ | .rotr d a amt _ =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots) && decide (amt.toNat < numSlots)
  | .smulw dlo dhi a b _ =>
      decide (dlo.toNat < numSlots) && decide (dhi.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .trap => true
  | .roAddr d _ | .rwAddr d _ | .stackFree d =>
      decide (d.toNat < numSlots)
  | .stackAlloc d base _ _ =>
      decide (d.toNat < numSlots) && decide (base.toNat < numSlots)

def FpOp.wf (numSlots : Nat) : FpOp → Bool
  | .fma _ d a b c =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots) &&
        decide (b.toNat < numSlots) && decide (c.toNat < numSlots)
  | .fptoui _ _ d a | .fptosi _ _ d a | .uitofp _ _ d a | .sitofp _ _ d a | .cvt _ _ d a =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots)
  | .bin tag _ d a b =>
      decide (tag.toNat < 4) && decide (d.toNat < numSlots) &&
        decide (a.toNat < numSlots) && decide (b.toNat < numSlots)
  | .un tag _ d a =>
      decide (tag.toNat < 3) && decide (d.toNat < numSlots) && decide (a.toNat < numSlots)
  | .cmp _ _ d a b =>
      decide (d.toNat < numSlots) && decide (a.toNat < numSlots) && decide (b.toNat < numSlots)

def FnMeta.closed (code : Array Instr) (fn : FnMeta) : Bool :=
  if 0 < fn.codeLen.toNat then
    match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
    | some ins => ins.isTerminator
    | none => false
  else
    false

structure CodeSliceAt (code : Array Instr) (base : Nat) (ins : List Instr) : Prop where
  bound : base + ins.length ≤ code.size
  getEq : ∀ (i : Nat) (hi : i < ins.length),
    code[base + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) bound) = ins[i]'hi

end Lean.Kernel.LAsm.ByteInterp
