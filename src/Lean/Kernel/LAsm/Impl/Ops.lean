/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import Lean.Kernel.LAsm.Types
import Lean.Kernel.LAsm.BitVec
import Lean.Kernel.LAsm.FloatFmt
import Lean.Kernel.LAsm.Mem

open Lean.Kernel.LAsm

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast

namespace Lean.Kernel.LAsm.Impl

inductive Op: List Ty → List Ty → Type
  | const {t} : t.Interp → Op [] [t]
  -- arithmetic
  | add {w : AluWidth} : Op [w, w] [w]
  | sub {w : AluWidth} : Op [w, w] [w]
  | mul {w : AluWidth} : Op [w, w] [w]
  | sdiv {w : AluWidth} : Op [w, w] [w]
  | neg {w : AluWidth} : Op [w] [w]
  | umulx {w : AluWidth} : Op [w, w] [w, w]
  | smulx {w : AluWidth} : Op [w, w] [w, w]
  | udiv {w : AluWidth} : Op [w, w] [w]
  | srem {w : AluWidth} : Op [w, w] [w]
  | urem {w : AluWidth} : Op [w, w] [w]
  | ashr {w : AluWidth} : Op [w, w] [w]
  | lshr {w : AluWidth} : Op [w, w] [w]
  | shl {w : AluWidth} : Op [w, w] [w]
  | rotl {w : AluWidth} : Op [w, w] [w]
  | rotr {w : AluWidth} : Op [w, w] [w]
  -- bitwise for all base types
  | or {t} : Op [t, t] [t]
  | xor {t} : Op [t, t] [t]
  | and {t} : Op [t, t] [t]
  -- float arithmetic
  | fadd {f : FloatFmt} : Op [f, f] [f]
  | fsub {f : FloatFmt} : Op [f, f] [f]
  | fmul {f : FloatFmt} : Op [f, f] [f]
  | fdiv {f : FloatFmt} : Op [f, f] [f]
  | ffma {f : FloatFmt} : Op [f, f, f] [f]
  | fsqrt {f : FloatFmt} : Op [f] [f]
  | fneg {f : FloatFmt} : Op [f] [f]
  | fabs {f : FloatFmt} : Op [f] [f]
  -- comparisons eq/ne for all types
  | eq {t} : Op [t, t] [.bool]
  | ne {t} : Op [t, t] [.bool]
  -- signed and unsigned int comparisons
  | sle {w : AluWidth} : Op [w, w] [.bool]
  | slt {w : AluWidth} : Op [w, w] [.bool]
  | sge {w : AluWidth} : Op [w, w] [.bool]
  | sgt {w : AluWidth} : Op [w, w] [.bool]
  | ule {w : AluWidth} : Op [w, w] [.bool]
  | ult {w : AluWidth} : Op [w, w] [.bool]
  | uge {w : AluWidth} : Op [w, w] [.bool]
  | ugt {w : AluWidth} : Op [w, w] [.bool]
  -- float comparisons
  | feq {f : FloatFmt} : Op [f, f] [.bool]
  | fne {f : FloatFmt} : Op [f, f] [.bool]
  | funo {f : FloatFmt} : Op [f, f] [.bool]
  | flt {f : FloatFmt} : Op [f, f] [.bool]
  | fle {f : FloatFmt} : Op [f, f] [.bool]
  | fgt {f : FloatFmt} : Op [f, f] [.bool]
  | fge {f : FloatFmt} : Op [f, f] [.bool]
  -- float extend and truncate
  | exts : Op [FloatFmt.Fp32] [FloatFmt.Fp64]
  | truncd : Op [FloatFmt.Fp64] [FloatFmt.Fp32]
  -- int extend and truncate
  | sext {w₁ w₂ : AluWidth} : Op [w₁] [w₂]
  | zext {w₁ w₂ : AluWidth} : Op [w₁] [w₂]
  -- conversions between float and int
  | ftosi {f : FloatFmt} {w : AluWidth} : Op [f] [w]
  | ftoui {f : FloatFmt} {w : AluWidth} : Op [f] [w]
  | sitof {w : AluWidth} {f : FloatFmt} : Op [w] [f]
  | uitof {w : AluWidth} {f : FloatFmt} : Op [w] [f]
  -- copy
  | copy {t} : Op [t] [t]
  -- select
  | select {t} : Op [.bool, t, t] [t]
  -- counting operations
  | ctz {w : AluWidth} : Op [w] [w]
  | clz {w : AluWidth} : Op [w] [w]
  | popcnt {w : AluWidth} : Op [w] [w]
  -- add with carry / sub with borrow
  | addc {w : AluWidth} : Op [w, w, .bool] [w, .bool]
  | subb {w : AluWidth} : Op [w, w, .bool] [w, .bool]
  -- vector ops?

inductive MemOp : List Ty → List Ty → Type
  | load {w : AddrWidth} (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) :
      MemOp [w] [dst]
  | store {w : AddrWidth} (mW : MemWidth) (src : DataWidth) : MemOp [w, src] []
  | prefetch {w : AddrWidth} (hint : UInt8) : MemOp [w] []

def Op.Wp {as ts : List Ty} (op : Op as ts)
    (args : vars Ty.Interp as) (Q : vars Ty.Interp ts → Prop) : Prop :=
  match op, args with
  | .const c, () => Q (c, ())
  | .add, (a, b, ()) => Q (a + b, ())
  | .sub, (a, b, ()) => Q (a - b, ())
  | .mul, (a, b, ()) => Q (a * b, ())
  | .sdiv, (a, b, ()) => Q (a.sdiv b, ())
  | .neg, (a, ()) => Q (-a, ())
  | @Op.umulx w, (a, b, ()) =>
    let v := a.unsigned * b.unsigned
    Q (.ofInt w.bits v, .ofInt w.bits (v >>> w.bits), ())
  | @Op.smulx w, (a, b, ()) =>
    let v := a.toInt * b.toInt
    Q (.ofInt w.bits v, .ofInt w.bits (v >>> w.bits), ())
  | .udiv, (a, b, ()) => Q (a / b, ())
  | .srem, (a, b, ()) => Q (a.srem b, ())
  | .urem, (a, b, ()) => Q (a % b, ())
  | @Op.ashr w, (a, b, ()) => Q (a.sshiftRight (b.toNat % w.bits), ())
  | @Op.lshr w, (a, b, ()) => Q (a >>> (b.toNat % w.bits), ())
  | @Op.shl w, (a, b, ()) => Q (a <<< (b.toNat % w.bits), ())
  | .rotl, (a, b, ()) => Q (a.rotateLeft b.toNat, ())
  | .rotr, (a, b, ()) => Q (a.rotateRight b.toNat, ())
  | .or, (a, b, ()) => Q (a ||| b, ())
  | .xor, (a, b, ()) => Q (a ^^^ b, ())
  | .and, (a, b, ()) => Q (a &&& b, ())
  | @Op.fadd f, (a, b, ()) => f.packOrQNaN (.add f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))
  | @Op.fsub f, (a, b, ()) => f.packOrQNaN (.sub f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))
  | @Op.fmul f, (a, b, ()) => f.packOrQNaN (.mul f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))
  | @Op.fdiv f, (a, b, ()) => f.packOrQNaN (.div f (f.unpack a) (f.unpack b)) (fun r => Q (r, ()))
  | @Op.ffma f, (a, b, c, ()) =>
    f.packOrQNaN (.fma f (f.unpack a) (f.unpack b) (f.unpack c)) (fun r => Q (r, ()))
  | @Op.fsqrt f, (a, ()) => f.packOrQNaN (.sqrt f (f.unpack a)) (fun r => Q (r, ()))
  | .fneg, (a, ()) => Q (a ^^^ BitVec.intMin _, ())
  | .fabs, (a, ()) => Q (a &&& ~~~BitVec.intMin _, ())
  | .eq, (a, b, ()) => Q (.ofBool (a = b), ())
  | .ne, (a, b, ()) => Q (.ofBool (a ≠ b), ())
  | .sle, (a, b, ()) => Q (.ofBool (a.sle b), ())
  | .slt, (a, b, ()) => Q (.ofBool (a.slt b), ())
  | .sge, (a, b, ()) => Q (.ofBool (b.sle a), ())
  | .sgt, (a, b, ()) => Q (.ofBool (b.slt a), ())
  | .ule, (a, b, ()) => Q (.ofBool (a.ule b), ())
  | .ult, (a, b, ()) => Q (.ofBool (a.ult b), ())
  | .uge, (a, b, ()) => Q (.ofBool (b.ule a), ())
  | .ugt, (a, b, ()) => Q (.ofBool (b.ult a), ())
  | @Op.feq f, (a, b, ()) => Q (.ofBool ((f.unpack a).beq (f.unpack b)), ())
  | @Op.fne f, (a, b, ()) => Q (.ofBool !((f.unpack a).beq (f.unpack b)), ())
  | @Op.funo f, (a, b, ()) => Q (.ofBool ((f.unpack a).isNaN || (f.unpack b).isNaN), ())
  | @Op.flt f, (a, b, ()) => Q (.ofBool ((f.unpack a).lt (f.unpack b)), ())
  | @Op.fle f, (a, b, ()) => Q (.ofBool ((f.unpack a).le (f.unpack b)), ())
  | @Op.fgt f, (a, b, ()) => Q (.ofBool ((f.unpack b).lt (f.unpack a)), ())
  | @Op.fge f, (a, b, ()) => Q (.ofBool ((f.unpack b).le (f.unpack a)), ())
  | .exts, (a, ()) =>
    FloatFmt.Fp64.packOrQNaN ((FloatFmt.Fp32.unpack a).convert .binary64) (fun r => Q (r, ()))
  | .truncd, (a, ()) =>
    FloatFmt.Fp32.packOrQNaN ((FloatFmt.Fp64.unpack a).convert .binary32) (fun r => Q (r, ()))
  | @Op.sext _ w₂, (a, ()) => Q (a.signExtend w₂.bits, ())
  | @Op.zext _ w₂, (a, ()) => Q (a.zeroExtend w₂.bits, ())
  | @Op.ftosi f _, (a, ()) => f.truncTo BitVec.toInt a (fun r => Q (r, ()))
  | @Op.ftoui f _, (a, ()) => f.truncTo BitVec.unsigned a (fun r => Q (r, ()))
  | @Op.sitof _ f, (a, ()) => Q (f.pack (.ofInt f a.toInt), ())
  | @Op.uitof _ f, (a, ()) => Q (f.pack (.ofInt f a.unsigned), ())
  | .copy, (a, ()) => Q (a, ())
  | .select, (c, a, b, ()) => Q (if c = .ofBool true then a else b, ())
  | .ctz, (a, ()) => Q (a.ctz, ())
  | .clz, (a, ()) => Q (a.clz, ())
  | .popcnt, (a, ()) => Q (a.cpop, ())
  | .addc, (a, b, c, ()) =>
    let v := a + b + .ofNat _ c.toNat
    Q (v, .ofBool (v.unsigned ≠ a.unsigned + b.unsigned + c.unsigned), ())
  | .subb, (a, b, c, ()) =>
    let v := a - b - .ofNat _ c.toNat
    Q (v, .ofBool (v.unsigned ≠ a.unsigned - b.unsigned - c.unsigned), ())

def MemOp.Wp {w : AddrWidth} {as ts : List Ty} (romem m : Mem w.bits)
    (op : MemOp as ts) (args : vars Ty.Interp as)
    (Q : Mem w.bits → vars Ty.Interp ts → Prop) : Prop :=
  match op, args with
  | .load mW dst ext, (a, ()) =>
    a.toNat < 2 ^ w.bits ∧
      let p := a.setWidth w.bits
      ∃ bs, (m.loadBytes p mW.bytes = some bs ∨ romem.loadBytes p mW.bytes = some bs) ∧
        Q m (ext.extend dst.bits (.ofNat mW.bits (Nat.ofBytes bs)), ())
  | .store mW _, (a, x, ()) =>
    a.toNat < 2 ^ w.bits ∧
      let p := a.setWidth w.bits
      (m.loadBytes p mW.bytes).isSome ∧ Q (m.storeBytes p (Nat.toBytes mW.bytes x.toNat)) ()
  | .prefetch _, (_, ()) => Q m ()

end Lean.Kernel.LAsm.Impl
