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
public import Lean.Kernel.LAsm.Mem
import all Lean.Kernel.LAsm.Impl.Ops

open Lean.Kernel.LAsm

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast

namespace Lean.Kernel.LAsm

/-! ### Operations on LAsm variables -/

/-! Syntax first, semantics below. -/

open _root_.BitVec (ofBool intMin)

public section

/-- Operations on LAsm variables, indexed by input and output types -/
structure Op (as ts : List Ty) : Type where
  private mk ::
  private impl : Impl.Op as ts

def Op.const {t : Ty} (c : t.Interp) : Op [] [t] := ⟨.const c⟩
-- arithmetic
def Op.add {w : AluWidth} : Op [w, w] [w] := ⟨.add⟩
def Op.sub {w : AluWidth} : Op [w, w] [w] := ⟨.sub⟩
def Op.mul {w : AluWidth} : Op [w, w] [w] := ⟨.mul⟩
def Op.sdiv {w : AluWidth} : Op [w, w] [w] := ⟨.sdiv⟩
def Op.neg {w : AluWidth} : Op [w] [w] := ⟨.neg⟩
def Op.umulx {w : AluWidth} : Op [w, w] [w, w] := ⟨.umulx⟩
def Op.smulx {w : AluWidth} : Op [w, w] [w, w] := ⟨.smulx⟩
def Op.udiv {w : AluWidth} : Op [w, w] [w] := ⟨.udiv⟩
def Op.srem {w : AluWidth} : Op [w, w] [w] := ⟨.srem⟩
def Op.urem {w : AluWidth} : Op [w, w] [w] := ⟨.urem⟩
def Op.ashr {w : AluWidth} : Op [w, w] [w] := ⟨.ashr⟩
def Op.lshr {w : AluWidth} : Op [w, w] [w] := ⟨.lshr⟩
def Op.shl {w : AluWidth} : Op [w, w] [w] := ⟨.shl⟩
def Op.rotl {w : AluWidth} : Op [w, w] [w] := ⟨.rotl⟩
def Op.rotr {w : AluWidth} : Op [w, w] [w] := ⟨.rotr⟩
-- bitwise
def Op.or {t : Ty} : Op [t, t] [t] := ⟨.or⟩
def Op.xor {t : Ty} : Op [t, t] [t] := ⟨.xor⟩
def Op.and {t : Ty} : Op [t, t] [t] := ⟨.and⟩
-- float arithmetic
def Op.fadd {f : FloatFmt} : Op [f, f] [f] := ⟨.fadd⟩
def Op.fsub {f : FloatFmt} : Op [f, f] [f] := ⟨.fsub⟩
def Op.fmul {f : FloatFmt} : Op [f, f] [f] := ⟨.fmul⟩
def Op.fdiv {f : FloatFmt} : Op [f, f] [f] := ⟨.fdiv⟩
def Op.ffma {f : FloatFmt} : Op [f, f, f] [f] := ⟨.ffma⟩
def Op.fsqrt {f : FloatFmt} : Op [f] [f] := ⟨.fsqrt⟩
def Op.fneg {f : FloatFmt} : Op [f] [f] := ⟨.fneg⟩
def Op.fabs {f : FloatFmt} : Op [f] [f] := ⟨.fabs⟩
-- equality comparisons
def Op.eq {t : Ty} : Op [t, t] [.bool] := ⟨.eq⟩
def Op.ne {t : Ty} : Op [t, t] [.bool] := ⟨.ne⟩
-- integer comparisons
def Op.sle {w : AluWidth} : Op [w, w] [.bool] := ⟨.sle⟩
def Op.slt {w : AluWidth} : Op [w, w] [.bool] := ⟨.slt⟩
def Op.sge {w : AluWidth} : Op [w, w] [.bool] := ⟨.sge⟩
def Op.sgt {w : AluWidth} : Op [w, w] [.bool] := ⟨.sgt⟩
def Op.ule {w : AluWidth} : Op [w, w] [.bool] := ⟨.ule⟩
def Op.ult {w : AluWidth} : Op [w, w] [.bool] := ⟨.ult⟩
def Op.uge {w : AluWidth} : Op [w, w] [.bool] := ⟨.uge⟩
def Op.ugt {w : AluWidth} : Op [w, w] [.bool] := ⟨.ugt⟩
-- float comparisons
def Op.feq {f : FloatFmt} : Op [f, f] [.bool] := ⟨.feq⟩
def Op.fne {f : FloatFmt} : Op [f, f] [.bool] := ⟨.fne⟩
def Op.funo {f : FloatFmt} : Op [f, f] [.bool] := ⟨.funo⟩
def Op.flt {f : FloatFmt} : Op [f, f] [.bool] := ⟨.flt⟩
def Op.fle {f : FloatFmt} : Op [f, f] [.bool] := ⟨.fle⟩
def Op.fgt {f : FloatFmt} : Op [f, f] [.bool] := ⟨.fgt⟩
def Op.fge {f : FloatFmt} : Op [f, f] [.bool] := ⟨.fge⟩
-- float extend / truncate
def Op.exts : Op [FloatFmt.Fp32] [FloatFmt.Fp64] := ⟨.exts⟩
def Op.truncd : Op [FloatFmt.Fp64] [FloatFmt.Fp32] := ⟨.truncd⟩
-- int extend and truncate (narrowing truncates; same-width is identity)
def Op.sext {w₁ w₂ : AluWidth} : Op [w₁] [w₂] := ⟨.sext⟩
def Op.zext {w₁ w₂ : AluWidth} : Op [w₁] [w₂] := ⟨.zext⟩
-- float/int conversions
def Op.ftosi {f : FloatFmt} {w : AluWidth} : Op [f] [w] := ⟨.ftosi⟩
def Op.ftoui {f : FloatFmt} {w : AluWidth} : Op [f] [w] := ⟨.ftoui⟩
def Op.sitof {w : AluWidth} {f : FloatFmt} : Op [w] [f] := ⟨.sitof⟩
def Op.uitof {w : AluWidth} {f : FloatFmt} : Op [w] [f] := ⟨.uitof⟩
-- copy / select
def Op.copy {t : Ty} : Op [t] [t] := ⟨.copy⟩
def Op.select {t : Ty} : Op [.bool, t, t] [t] := ⟨.select⟩
-- bit-counting
def Op.ctz {w : AluWidth} : Op [w] [w] := ⟨.ctz⟩
def Op.clz {w : AluWidth} : Op [w] [w] := ⟨.clz⟩
def Op.popcnt {w : AluWidth} : Op [w] [w] := ⟨.popcnt⟩
-- add with carry / sub with borrow
def Op.addc {w : AluWidth} : Op [w, w, .bool] [w, .bool] := ⟨.addc⟩
def Op.subb {w : AluWidth} : Op [w, w, .bool] [w, .bool] := ⟨.subb⟩

/-! ### Semantics of operations on LAsm variables -/

def Op.Wp {as ts : List Ty} (op : Op as ts) (xs : vars Ty.Interp as)
    (Q : vars Ty.Interp ts → Prop) : Prop :=
  Impl.Op.Wp op.impl xs Q

namespace Op.Wp

theorem const {t : Ty} {c : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (c, ())) : Wp (.const c) () Q := h

theorem add {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a + b, ())) : Wp .add (a, b, ()) Q := h

theorem sub {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a - b, ())) : Wp .sub (a, b, ()) Q := h

theorem mul {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a * b, ())) : Wp .mul (a, b, ()) Q := h

theorem sdiv {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.sdiv b, ())) : Wp .sdiv (a, b, ()) Q := h

theorem neg {w : AluWidth} {a : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (-a, ())) : Wp .neg (a, ()) Q := h

theorem umulx {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w, w] → Prop}
    (h : let v := a.unsigned * b.unsigned
         Q (.ofInt w.bits v, .ofInt w.bits (v >>> w.bits), ())) :
    Wp .umulx (a, b, ()) Q := h

theorem smulx {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w, w] → Prop}
    (h : let v := a.toInt * b.toInt
         Q (.ofInt w.bits v, .ofInt w.bits (v >>> w.bits), ())) :
    Wp .smulx (a, b, ()) Q := h

theorem udiv {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a / b, ())) : Wp .udiv (a, b, ()) Q := h

theorem srem {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.srem b, ())) : Wp .srem (a, b, ()) Q := h

theorem urem {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a % b, ())) : Wp .urem (a, b, ()) Q := h

theorem ashr {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.sshiftRight (b.toNat % w.bits), ())) : Wp .ashr (a, b, ()) Q := h

theorem lshr {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a >>> (b.toNat % w.bits), ())) : Wp .lshr (a, b, ()) Q := h

theorem shl {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a <<< (b.toNat % w.bits), ())) : Wp .shl (a, b, ()) Q := h

theorem rotl {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.rotateLeft b.toNat, ())) : Wp .rotl (a, b, ()) Q := h

theorem rotr {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.rotateRight b.toNat, ())) : Wp .rotr (a, b, ()) Q := h

theorem or {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (a ||| b, ())) : Wp .or (a, b, ()) Q := h

theorem xor {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (a ^^^ b, ())) : Wp .xor (a, b, ()) Q := h

theorem and {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (a &&& b, ())) : Wp .and (a, b, ()) Q := h

theorem fadd {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.add f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))) :
    Wp .fadd (a, b, ()) Q := h

theorem fsub {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.sub f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))) :
    Wp .fsub (a, b, ()) Q := h

theorem fmul {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.mul f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))) :
    Wp .fmul (a, b, ()) Q := h

theorem fdiv {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.div f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))) :
    Wp .fdiv (a, b, ()) Q := h

theorem ffma {f : FloatFmt} {a b c : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.fma f (f.unpack a) (f.unpack b) (f.unpack c)) (fun r => Q (r, ()))) :
    Wp .ffma (a, b, c, ()) Q := h

theorem fsqrt {f : FloatFmt} {a : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : f.packOrQNaN (.sqrt f (f.unpack a)) (fun r => Q (r, ()))) :
    Wp .fsqrt (a, ()) Q := h

theorem fneg {f : FloatFmt} {a : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : Q (a ^^^ intMin f.toAluWidth.bits, ())) : Wp .fneg (a, ()) Q := h

theorem fabs {f : FloatFmt} {a : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [f] → Prop}
    (h : Q (a &&& ~~~intMin f.toAluWidth.bits, ())) : Wp .fabs (a, ()) Q := h

theorem eq {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a = b), ())) : Wp (.eq (t := t)) (a, b, ()) Q := h

theorem ne {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a ≠ b), ())) : Wp (.ne (t := t)) (a, b, ()) Q := h

theorem sle {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a.sle b), ())) : Wp .sle (a, b, ()) Q := h

theorem slt {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a.slt b), ())) : Wp .slt (a, b, ()) Q := h

theorem sge {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (b.sle a), ())) : Wp .sge (a, b, ()) Q := h

theorem sgt {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (b.slt a), ())) : Wp .sgt (a, b, ()) Q := h

theorem ule {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a.ule b), ())) : Wp .ule (a, b, ()) Q := h

theorem ult {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (a.ult b), ())) : Wp .ult (a, b, ()) Q := h

theorem uge {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (b.ule a), ())) : Wp .uge (a, b, ()) Q := h

theorem ugt {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool (b.ult a), ())) : Wp .ugt (a, b, ()) Q := h

theorem feq {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack a).beq (f.unpack b)), ())) : Wp .feq (a, b, ()) Q := h

theorem fne {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool !((f.unpack a).beq (f.unpack b)), ())) : Wp .fne (a, b, ()) Q := h

theorem funo {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack a).isNaN || (f.unpack b).isNaN), ())) : Wp .funo (a, b, ()) Q := h

theorem flt {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack a).lt (f.unpack b)), ())) : Wp .flt (a, b, ()) Q := h

theorem fle {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack a).le (f.unpack b)), ())) : Wp .fle (a, b, ()) Q := h

theorem fgt {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack b).lt (f.unpack a)), ())) : Wp .fgt (a, b, ()) Q := h

theorem fge {f : FloatFmt} {a b : BitVec f.toAluWidth.bits} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (ofBool ((f.unpack b).le (f.unpack a)), ())) : Wp .fge (a, b, ()) Q := h

theorem exts {a : BitVec 32} {Q : vars Ty.Interp [FloatFmt.Fp64] → Prop}
    (h : FloatFmt.Fp64.packOrQNaN ((FloatFmt.Fp32.unpack a).convert .binary64)
      (fun r => Q (r, ()))) : Wp .exts (a, ()) Q := h

theorem truncd {a : BitVec 64} {Q : vars Ty.Interp [FloatFmt.Fp32] → Prop}
    (h : FloatFmt.Fp32.packOrQNaN ((FloatFmt.Fp64.unpack a).convert .binary32)
      (fun r => Q (r, ()))) : Wp .truncd (a, ()) Q := h

theorem sext {w₁ w₂ : AluWidth} {a : BitVec w₁.bits} {Q : vars Ty.Interp [w₂] → Prop}
    (h : Q (a.signExtend w₂.bits, ())) : Wp .sext (a, ()) Q := h

theorem zext {w₁ w₂ : AluWidth} {a : BitVec w₁.bits} {Q : vars Ty.Interp [w₂] → Prop}
    (h : Q (a.zeroExtend w₂.bits, ())) : Wp .zext (a, ()) Q := h

theorem ftosi {f : FloatFmt} {w : AluWidth} {a : BitVec f.toAluWidth.bits}
    {Q : vars Ty.Interp [w] → Prop}
    (h : f.truncTo BitVec.toInt a (fun r => Q (r, ()))) : Wp .ftosi (a, ()) Q := h

theorem ftoui {f : FloatFmt} {w : AluWidth} {a : BitVec f.toAluWidth.bits}
    {Q : vars Ty.Interp [w] → Prop}
    (h : f.truncTo BitVec.unsigned a (fun r => Q (r, ()))) : Wp .ftoui (a, ()) Q := h

theorem sitof {w : AluWidth} {f : FloatFmt} {a : BitVec w.bits}
    {Q : vars Ty.Interp [f] → Prop}
    (h : Q (f.pack (.ofInt f a.toInt), ())) : Wp .sitof (a, ()) Q := h

theorem uitof {w : AluWidth} {f : FloatFmt} {a : BitVec w.bits}
    {Q : vars Ty.Interp [f] → Prop}
    (h : Q (f.pack (.ofInt f a.unsigned), ())) : Wp .uitof (a, ()) Q := h

theorem copy {t : Ty} {a : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (a, ())) : Wp .copy (a, ()) Q := h

theorem select {t : Ty} {c : BitVec 1} {a b : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (if c = ofBool true then a else b, ())) : Wp .select (c, a, b, ()) Q := h

theorem ctz {w : AluWidth} {a : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.ctz, ())) : Wp .ctz (a, ()) Q := h

theorem clz {w : AluWidth} {a : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.clz, ())) : Wp .clz (a, ()) Q := h

theorem popcnt {w : AluWidth} {a : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a.cpop, ())) : Wp .popcnt (a, ()) Q := h

theorem addc {w : AluWidth} {a b : BitVec w.bits} {c : BitVec 1}
    {Q : vars Ty.Interp [w, .bool] → Prop}
    (h : let v := a + b + .ofNat w.bits c.toNat
         Q (v, ofBool (v.unsigned ≠ a.unsigned + b.unsigned + c.unsigned), ())) :
    Wp .addc (a, b, c, ()) Q := h

theorem subb {w : AluWidth} {a b : BitVec w.bits} {c : BitVec 1}
    {Q : vars Ty.Interp [w, .bool] → Prop}
    (h : let v := a - b - .ofNat w.bits c.toNat
         Q (v, ofBool (v.unsigned ≠ a.unsigned - b.unsigned - c.unsigned), ())) :
    Wp .subb (a, b, c, ()) Q := h

/-! ### Basic properties of semantics of these operations -/

theorem mono {as ts : List Ty} {op : Op as ts} {xs : vars Ty.Interp as}
    {Q₁ Q₂ : vars Ty.Interp ts → Prop}
    (h : Wp op xs Q₁) (hQ : ∀ r, Q₁ r → Q₂ r) : Wp op xs Q₂ := by
  have pack_mono {f : FloatFmt} {u} {P₁ P₂ : Ty.Interp f → Prop}
      (hp : f.packOrQNaN u P₁) (hP : ∀ r, P₁ r → P₂ r) : f.packOrQNaN u P₂ := by
    cases u with
    | notANumber => exact fun r hr => hP _ (hp r hr)
    | infinity _ | zero _ | finite _ _ _ _ => exact hP _ hp
  have trunc_mono {f : FloatFmt} {n} {repr : BitVec n → Int} {a} {P₁ P₂ : BitVec n → Prop}
      (ht : f.truncTo repr a P₁) (hP : ∀ r, P₁ r → P₂ r) : f.truncTo repr a P₂ := by
    unfold FloatFmt.truncTo at ht ⊢
    cases hu : f.unpack a <;> rw [hu] at ht
    · exact fun r => hP _ (ht r)
    · exact fun r => hP _ (ht r)
    · exact hP _ ht
    · exact fun r hr => hP _ (ht r hr)
  rcases op with ⟨op⟩
  cases op <;> (repeat rcases xs with ⟨_, xs⟩); try cases xs
  all_goals
    dsimp only [Op.Wp, Impl.Op.Wp] at h ⊢
    first
    | exact hQ _ h
    | exact pack_mono h (fun r hr => hQ (r, ()) hr)
    | exact trunc_mono h (fun r hr => hQ (r, ()) hr)

end Op.Wp

/-! ### Operations on LAsm memory -/

/-- Operations on LAsm memory, indexed by input and output types -/
structure MemOp (as ts : List Ty) : Type where
  private mk ::
  private impl : Impl.MemOp as ts

def MemOp.load {w : AddrWidth} (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) :
    MemOp [w] [dst] :=
  ⟨.load mW dst ext⟩

def MemOp.store {w : AddrWidth} (mW : MemWidth) (src : DataWidth) : MemOp [w, src] [] :=
  ⟨.store mW src⟩

def MemOp.prefetch {w : AddrWidth} (hint : UInt8) : MemOp [w] [] :=
  ⟨.prefetch hint⟩

/-! ### Semantics of operations on LAsm memory -/

def MemOp.Wp {w : AddrWidth} (romem m : Mem w.bits) {as ts : List Ty} (op : MemOp as ts)
    (xs : vars Ty.Interp as) (Q : Mem w.bits → vars Ty.Interp ts → Prop) : Prop :=
  Impl.MemOp.Wp romem m op.impl xs Q

namespace MemOp.Wp

theorem load_mem {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth} {dst : DataWidth}
    {ext : ExtMode} {a : BitVec w.bits} {Q : Mem w.bits → vars Ty.Interp [dst] → Prop}
    {bs : List UInt8}
    (hload : m.loadBytes a mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    Wp romem m (.load mW dst ext) (a, ()) Q :=
  ⟨a.isLt, bs, .inl (by rwa [BitVec.setWidth_eq]), h⟩

theorem load_ro {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth} {dst : DataWidth}
    {ext : ExtMode} {a : BitVec w.bits} {Q : Mem w.bits → vars Ty.Interp [dst] → Prop}
    {bs : List UInt8}
    (hload : romem.loadBytes a mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    Wp romem m (.load mW dst ext) (a, ()) Q :=
  ⟨a.isLt, bs, .inr (by rwa [BitVec.setWidth_eq]), h⟩

theorem store {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth} {src : DataWidth}
    {a : BitVec w.bits} {x : BitVec src.bits} {Q : Mem w.bits → vars Ty.Interp [] → Prop}
    (hok : (m.loadBytes a mW.bytes).isSome)
    (h : Q (m.storeBytes a (Nat.toBytes mW.bytes x.toNat)) ()) :
    Wp romem m (.store mW src) (a, x, ()) Q :=
  ⟨a.isLt, by rwa [BitVec.setWidth_eq], by rwa [BitVec.setWidth_eq]⟩

theorem prefetch {w : AddrWidth} {romem m : Mem w.bits} {hint : UInt8} {a : BitVec w.bits}
    {Q : Mem w.bits → vars Ty.Interp [] → Prop} (h : Q m ()) :
    Wp romem m (.prefetch hint) (a, ()) Q := h

/-! ### Basic properties of semantics of these operations -/

theorem mono {w : AddrWidth} {romem m : Mem w.bits} {as ts : List Ty} {op : MemOp as ts}
    {xs : vars Ty.Interp as} {Q₁ Q₂ : Mem w.bits → vars Ty.Interp ts → Prop}
    (h : Wp romem m op xs Q₁) (hQ : ∀ m' r, Q₁ m' r → Q₂ m' r) : Wp romem m op xs Q₂ := by
  rcases op with ⟨op⟩
  cases op with
  | load => rcases xs with ⟨_, ⟨⟩⟩; exact let ⟨ha, bs, hl, hq⟩ := h; ⟨ha, bs, hl, hQ _ _ hq⟩
  | store => rcases xs with ⟨_, _, ⟨⟩⟩; exact ⟨h.1, h.2.1, hQ _ _ h.2.2⟩
  | prefetch => rcases xs with ⟨_, ⟨⟩⟩; exact hQ _ _ h

end MemOp.Wp

end

end Lean.Kernel.LAsm
