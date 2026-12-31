/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.MemCfg.Impl.Semantics
import all Lean.Kernel.LAsm.Impl.Ops
import all Lean.Kernel.LAsm.Ops
import all Lean.Kernel.LAsm.State

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.MemCfg.Impl.Interp

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  | oom
  deriving DecidableEq, Repr

def Res.bind {α β} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel
  | .oom => .oom

def Res.isOk {α} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false
  | .oom => false

def Res.getOk {α} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.bind_eq_ok {α β} {x : Res α} {f : α → Res β} {r}
    (h : x.bind f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h
  | oom => cases h

def dataStart : Nat := 4096
def dataLimit (w : AddrWidth) : Nat := 2 ^ (w.bits - 1)
def stackTop (w : AddrWidth) : BitVec w.bits := BitVec.ofNat w.bits (2 ^ w.bits - 4096)

def Mem.unmapRegion {w : Nat} (m : Mem w) (p : BitVec w) (sz : Nat) : Mem w :=
  (List.range sz).foldl (fun acc i => acc.erase (p + BitVec.ofNat w i)) m

abbrev AnyVal (w : AddrWidth) := Body.State w × (t : List Ty) × vars Ty.Interp t

def AnyVal.get {w : AddrWidth} (t : List Ty) (x : AnyVal w) :
    Res (Body.State w × vars Ty.Interp t) :=
  if h : x.2.1 = t then .ok (x.1, h ▸ x.2.2) else .stuck

theorem AnyVal.get_mk {w : AddrWidth} (state : Body.State w) t v :
    AnyVal.get t ⟨state, t, v⟩ = .ok (state, v) := by
  simp [AnyVal.get]

def bvUmulx {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  let p : BitVec (2 * n) := a.zeroExtend (2 * n) * b.zeroExtend (2 * n)
  (p.extractLsb' 0 n, p.extractLsb' n n)

def bvSmulx {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  let p : BitVec (2 * n) := a.signExtend (2 * n) * b.signExtend (2 * n)
  (p.extractLsb' 0 n, p.extractLsb' n n)

def bvAddc {n : Nat} (a b : BitVec n) (cin : BitVec 1) : BitVec n × BitVec 1 :=
  (a + b + BitVec.zeroExtend n cin,
   BitVec.ofBool (decide (2 ^ n ≤ a.toNat + b.toNat + cin.toNat)))

def bvSubb {n : Nat} (a b : BitVec n) (bin : BitVec 1) : BitVec n × BitVec 1 :=
  (a - b - BitVec.zeroExtend n bin, BitVec.ofBool (a.toNat < b.toNat + bin.toNat))

def f32ToBits (x : Float32) : BitVec 32 :=
  if x.isNaN then 0x7fc00000#32 else x.toBits.toBitVec

def f64ToBits (x : Float) : BitVec 64 :=
  if x.isNaN then 0x7ff8000000000000#64 else x.toBits.toBitVec

end

def interpOp {as ts : List Ty} :
    Impl.Op as ts → vars Ty.Interp as → vars Ty.Interp ts
  | .const c, () => (c, ())
  -- arithmetic
  | .add, (a, b, ()) => (a + b, ())
  | .sub, (a, b, ()) => (a - b, ())
  | .mul, (a, b, ()) => (a * b, ())
  | .sdiv, (a, b, ()) => (BitVec.sdiv a b, ())
  | .neg, (a, ()) => (-a, ())
  | .umulx, (a, b, ()) =>
    let (lo, hi) := bvUmulx a b
    (lo, hi, ())
  | .smulx, (a, b, ()) =>
    let (lo, hi) := bvSmulx a b
    (lo, hi, ())
  | .udiv, (a, b, ()) => (a / b, ())
  | .srem, (a, b, ()) => (BitVec.srem a b, ())
  | .urem, (a, b, ()) => (a % b, ())
  | @Impl.Op.ashr w, (a, b, ()) => (BitVec.sshiftRight a (b.toNat % w.bits), ())
  | @Impl.Op.lshr w, (a, b, ()) => (a >>> (b.toNat % w.bits), ())
  | @Impl.Op.shl w, (a, b, ()) => (a <<< (b.toNat % w.bits), ())
  | @Impl.Op.rotl w, (a, b, ()) => (BitVec.rotateLeft a (b.toNat % w.bits), ())
  | @Impl.Op.rotr w, (a, b, ()) => (BitVec.rotateRight a (b.toNat % w.bits), ())
  -- bitwise for all base types
  | .or, (a, b, ()) => (a ||| b, ())
  | .xor, (a, b, ()) => (a ^^^ b, ())
  | .and, (a, b, ()) => (a &&& b, ())
  -- float arithmetic
  | @Impl.Op.fadd .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) + Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fadd .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) + Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fsub .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) - Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fsub .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) - Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fmul .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) * Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fmul .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) * Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fdiv .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) / Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fdiv .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) / Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.ffma .Fp32, (a, b, c, ()) =>
    (f32ToBits (Float32.fma (Float32.ofBits (UInt32.ofBitVec a))
      (Float32.ofBits (UInt32.ofBitVec b)) (Float32.ofBits (UInt32.ofBitVec c))), ())
  | @Impl.Op.ffma .Fp64, (a, b, c, ()) =>
    (f64ToBits (Float.fma (Float.ofBits (UInt64.ofBitVec a))
      (Float.ofBits (UInt64.ofBitVec b)) (Float.ofBits (UInt64.ofBitVec c))), ())
  | @Impl.Op.fsqrt .Fp32, (a, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a)).sqrt, ())
  | @Impl.Op.fsqrt .Fp64, (a, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a)).sqrt, ())
  | @Impl.Op.fneg .Fp32, (a, ()) => (a ^^^ 0x80000000#32, ())
  | @Impl.Op.fneg .Fp64, (a, ()) => (a ^^^ 0x8000000000000000#64, ())
  | @Impl.Op.fabs .Fp32, (a, ()) => (a &&& 0x7fffffff#32, ())
  | @Impl.Op.fabs .Fp64, (a, ()) => (a &&& 0x7fffffffffffffff#64, ())
  -- comparisons eq/ne for all types
  | .eq, (a, b, ()) => (BitVec.ofBool (a == b), ())
  | .ne, (a, b, ()) => (BitVec.ofBool (a != b), ())
  -- signed and unsigned int comparisons
  | .sle, (a, b, ()) => (BitVec.ofBool (BitVec.sle a b), ())
  | .slt, (a, b, ()) => (BitVec.ofBool (BitVec.slt a b), ())
  | .sge, (a, b, ()) => (BitVec.ofBool (BitVec.sle b a), ())
  | .sgt, (a, b, ()) => (BitVec.ofBool (BitVec.slt b a), ())
  | .ule, (a, b, ()) => (BitVec.ofBool (BitVec.ule a b), ())
  | .ult, (a, b, ()) => (BitVec.ofBool (BitVec.ult a b), ())
  | .uge, (a, b, ()) => (BitVec.ofBool (BitVec.ule b a), ())
  | .ugt, (a, b, ()) => (BitVec.ofBool (BitVec.ult b a), ())
  -- float comparisons
  | @Impl.Op.feq .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec a) == Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.feq .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec a) == Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fne .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec a) != Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fne .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec a) != Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.funo .Fp32, (a, b, ()) =>
    (BitVec.ofBool ((Float32.ofBits (UInt32.ofBitVec a)).isNaN || (Float32.ofBits (UInt32.ofBitVec b)).isNaN), ())
  | @Impl.Op.funo .Fp64, (a, b, ()) =>
    (BitVec.ofBool ((Float.ofBits (UInt64.ofBitVec a)).isNaN || (Float.ofBits (UInt64.ofBitVec b)).isNaN), ())
  | @Impl.Op.flt .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec a) < Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.flt .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec a) < Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fle .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec a) ≤ Float32.ofBits (UInt32.ofBitVec b)), ())
  | @Impl.Op.fle .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec a) ≤ Float.ofBits (UInt64.ofBitVec b)), ())
  | @Impl.Op.fgt .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec b) < Float32.ofBits (UInt32.ofBitVec a)), ())
  | @Impl.Op.fgt .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec b) < Float.ofBits (UInt64.ofBitVec a)), ())
  | @Impl.Op.fge .Fp32, (a, b, ()) =>
    (BitVec.ofBool (Float32.ofBits (UInt32.ofBitVec b) ≤ Float32.ofBits (UInt32.ofBitVec a)), ())
  | @Impl.Op.fge .Fp64, (a, b, ()) =>
    (BitVec.ofBool (Float.ofBits (UInt64.ofBitVec b) ≤ Float.ofBits (UInt64.ofBitVec a)), ())
  -- float extend and truncate
  | .exts, (a, ()) => (f64ToBits (Float32.ofBits (UInt32.ofBitVec a)).toFloat, ())
  | .truncd, (a, ()) => (f32ToBits (Float.ofBits (UInt64.ofBitVec a)).toFloat32, ())
  -- int extend and truncate
  | @Impl.Op.sext _ w₂, (a, ()) => (BitVec.signExtend w₂.bits a, ())
  | @Impl.Op.zext _ w₂, (a, ()) => (BitVec.zeroExtend w₂.bits a, ())
  -- conversions between float and int
  | @Impl.Op.ftosi .Fp32 .W32, (a, ()) =>
    ((Float32.ofBits (UInt32.ofBitVec a)).toInt32.toBitVec, ())
  | @Impl.Op.ftosi .Fp32 .W64, (a, ()) =>
    ((Float32.ofBits (UInt32.ofBitVec a)).toInt64.toBitVec, ())
  | @Impl.Op.ftosi .Fp64 .W32, (a, ()) => ((Float.ofBits (UInt64.ofBitVec a)).toInt32.toBitVec, ())
  | @Impl.Op.ftosi .Fp64 .W64, (a, ()) => ((Float.ofBits (UInt64.ofBitVec a)).toInt64.toBitVec, ())
  | @Impl.Op.ftoui .Fp32 .W32, (a, ()) =>
    ((Float32.ofBits (UInt32.ofBitVec a)).toUInt32.toBitVec, ())
  | @Impl.Op.ftoui .Fp32 .W64, (a, ()) =>
    ((Float32.ofBits (UInt32.ofBitVec a)).toUInt64.toBitVec, ())
  | @Impl.Op.ftoui .Fp64 .W32, (a, ()) => ((Float.ofBits (UInt64.ofBitVec a)).toUInt32.toBitVec, ())
  | @Impl.Op.ftoui .Fp64 .W64, (a, ()) => ((Float.ofBits (UInt64.ofBitVec a)).toUInt64.toBitVec, ())
  | @Impl.Op.sitof .W32 .Fp32, (a, ()) => (f32ToBits (Int32.ofBitVec a).toFloat32, ())
  | @Impl.Op.sitof .W64 .Fp32, (a, ()) => (f32ToBits (Int64.ofBitVec a).toFloat32, ())
  | @Impl.Op.sitof .W32 .Fp64, (a, ()) => (f64ToBits (Int32.ofBitVec a).toFloat, ())
  | @Impl.Op.sitof .W64 .Fp64, (a, ()) => (f64ToBits (Int64.ofBitVec a).toFloat, ())
  | @Impl.Op.uitof .W32 .Fp32, (a, ()) => (f32ToBits (UInt32.ofBitVec a).toFloat32, ())
  | @Impl.Op.uitof .W64 .Fp32, (a, ()) => (f32ToBits (UInt64.ofBitVec a).toFloat32, ())
  | @Impl.Op.uitof .W32 .Fp64, (a, ()) => (f64ToBits (UInt32.ofBitVec a).toFloat, ())
  | @Impl.Op.uitof .W64 .Fp64, (a, ()) => (f64ToBits (UInt64.ofBitVec a).toFloat, ())
  -- copy & select
  | .copy, (a, ()) => (a, ())
  | .select, (c, a, b, ()) => (if c == 1#1 then a else b, ())
  -- counting operations
  | .ctz, (a, ()) => (BitVec.ctz a, ())
  | .clz, (a, ()) => (BitVec.clz a, ())
  | .popcnt, (a, ()) => (BitVec.cpop a, ())
  -- add with carry / sub with borrow
  | .addc, (a, b, cin, ()) =>
    let (s, c) := bvAddc a b cin
    (s, c, ())
  | .subb, (a, b, bin, ()) =>
    let (d, c) := bvSubb a b bin
    (d, c, ())

def interpMemOp {w : AddrWidth} {as ts : List Ty} (env : Body.Env w)
    (state : Body.State w) :
    Impl.MemOp as ts → vars Ty.Interp as → Body.State w × Option (vars Ty.Interp ts)
  | .load mW dst ext, (a, ()) =>
    if a.toNat < 2 ^ w.bits then
      let addr := a.setWidth w.bits
      match state.mem.loadBytes addr mW.bytes <|> env.ro.loadBytes addr mW.bytes with
      | none => (state, .none)
      | some bs => (state, .some (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ()))
    else (state, .none)
  | .store mW _, (a, v, ()) =>
    if a.toNat < 2 ^ w.bits then
      let addr := a.setWidth w.bits
      match state.mem.loadBytes addr mW.bytes with
      | none => (state, .none)
      | some _ => (⟨state.mem.storeBytes addr (Nat.toBytes mW.bytes v.toNat)⟩, .some ())
    else (state, .none)
  | .prefetch _, (_, ()) => (state, .some ())

public section

def Op.interp {as ts : List Ty} (op : Op as ts) (xs : vars Ty.Interp as) : vars Ty.Interp ts :=
  interpOp op.impl xs

def MemOp.interp {w : AddrWidth} {as ts : List Ty} (env : Body.Env w) (state : Body.State w)
    (op : MemOp as ts) (xs : vars Ty.Interp as) : Body.State w × Option (vars Ty.Interp ts) :=
  interpMemOp env state op.impl xs

end

@[expose] public section

abbrev FnValRes (w : AddrWidth) (argts : List Ty) (t_r : List Ty) : Type :=
  Nat → Body.Env w → BitVec w.bits → Body.State w → vars Ty.Interp argts →
    Res (Body.State w × vars Ty.Interp t_r)
abbrev LabelVal (w : AddrWidth) (ts : List Ty) : Type :=
  Body.Env w → BitVec w.bits → Body.State w → vars Ty.Interp ts → Res (AnyVal w)

abbrev InterpVar (w : AddrWidth) : Var := ⟨Ty.Interp, LabelVal w, FnValRes w⟩

def Body.interp {w : AddrWidth} :
    Nat → {t : List Ty} → Body.Env w → BitVec w.bits → Body.State w →
      Body (InterpVar w) t → Res (AnyVal w)
  | 0, _, _, _, _, _ => .outOfFuel
  | _ + 1, t, _, _, state, .ret v => .ok ⟨state, t, evalArgs v⟩
  | fuel + 1, _, env, sp, state, .call f x k =>
    (f fuel env sp state (evalArgs x)).bind fun (state', r) => interp fuel env sp state' (k r)
  | fuel + 1, _, env, sp, state, .letin args op k =>
    interp fuel env sp state (k (Op.interp op (evalArgs args)))
  | fuel + 1, _, env, sp, state, .memop args op k =>
    match MemOp.interp env state op (evalArgs args) with
    | (_, .none) => .stuck
    | (state', .some x) => interp fuel env sp state' (k x)
  | fuel + 1, _, env, sp, state, .ite c e_t e_f =>
    if c.eval == 1#1 then interp fuel env sp state e_t else interp fuel env sp state e_f
  | _ + 1, _, env, sp, state, .goto arg l => l env sp state (evalArgs arg)
  | fuel + 1, _, env, sp, state, .loop init body after =>
    interp fuel env sp state
      (body (fun env' sp' state' a => interp fuel env' sp' state' (.loop (varArgs a) body after))
            (fun env' sp' state' b => interp fuel env' sp' state' (after b))
            (evalArgs init))
  | _ + 1, _, _, _, _, .unreach => .stuck

def FuncDef.interp {w : AddrWidth} {argts t_r} :
    FuncDef w (InterpVar w) argts t_r → FnValRes w argts t_r
  | .stackalloc size alignment k => fun fuel env sp state args =>
    let align := alignment.bytes
    if size == 0 then
      FuncDef.interp (k (BitVec.ofNat w.bits align)) fuel env sp state args
    else if sp.toNat ≥ dataLimit w + size + align then
      let raw := sp.toNat - size
      let pNat := (raw / align) * align
      let p := BitVec.ofNat w.bits pNat
      let bs := List.replicate size 0
      (FuncDef.interp (k p) fuel env p (state.withMem (state.mem.storeBytes p bs)) args).bind
        fun (state', r) => .ok (state'.withMem (Mem.unmapRegion state'.mem p size), r)
    else .oom
  | .body b => fun fuel env sp state args =>
    (Body.interp fuel env sp state (b args)).bind (AnyVal.get t_r)

def alignUp (addr alignment : Nat) : Nat :=
  if alignment == 0 then addr else ((addr + alignment - 1) / alignment) * alignment

def ByteArrayExpr.staticSize {var : Var} : ByteArrayExpr var → Nat
  | .literal bs => bs.size
  | .uninit n => n

def ByteArrayExpr.eval {var : Var} : ByteArrayExpr var → ByteArray
  | .literal bs => bs
  | .uninit n => ⟨Array.replicate n 0⟩

def allocDataStep {var : Var} (w : AddrWidth) (alignment : Align) (init : ByteArrayExpr var)
    (addr : Nat) : Res (BitVec w.bits × List UInt8 × Nat) :=
  let bs := (ByteArrayExpr.eval init).toList
  let aligned := alignUp addr alignment.bytes
  if aligned + bs.length ≤ dataLimit w then
    .ok (BitVec.ofNat w.bits aligned, bs, aligned + bs.length)
  else .oom

@[no_expose] def Module.interp {w : AddrWidth} {sig} (state : Module.State w) (addr : Nat) :
    Module w (InterpVar w) sig → Res (Module.State w × Nat × fns (FnValRes w) sig)
  | .letro alignment init k =>
    (allocDataStep w alignment init addr).bind
      (fun (a, bs, addr') => interp ⟨state.mem, state.romem.storeBytes a bs⟩ addr' (k a))
  | .letmem alignment init k =>
    (allocDataStep w alignment init addr).bind
      (fun (a, bs, addr') => interp ⟨state.mem.storeBytes a bs, state.romem⟩ addr' (k a))
  | .letfn _ f k =>
    interp state addr (k (FuncDef.interp f))
  | .ret funcs => .ok (state, addr, funcs)

abbrev FitVar : Var := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => Nat⟩

def varsUnit : (l : List Ty) → vars (fun _ => Unit) l
  | [] => ()
  | _ :: ts => ((), varsUnit ts)

def Body.maxStack {t : List Ty} : Body FitVar t → Nat
  | .ret _ => 0
  | .call f _ k => max f (Body.maxStack (k (varsUnit _)))
  | .letin _ _ k => Body.maxStack (k (varsUnit _))
  | .memop _ _ k => Body.maxStack (k (varsUnit _))
  | .ite _ e_t e_f => max (Body.maxStack e_t) (Body.maxStack e_f)
  | .goto _ _ => 0
  | .loop _ body after =>
    max (Body.maxStack (body () () (varsUnit _))) (Body.maxStack (after (varsUnit _)))
  | .unreach => 0

def FuncDef.maxStack {w : AddrWidth} {argts t_r} : FuncDef w FitVar argts t_r → Nat
  | .stackalloc size alignment k =>
    (if size == 0 then 0 else size + alignment.bytes) + FuncDef.maxStack (k ())
  | .body b => Body.maxStack (b (varsUnit _))

def Module.staticBounds {w : AddrWidth} (addr : Nat) {sig} :
    Module w FitVar sig → Nat × fns (fun _ _ => Nat) sig
  | .letro alignment init k | .letmem alignment init k =>
    Module.staticBounds (alignUp addr alignment.bytes + ByteArrayExpr.staticSize init) (k ())
  | .letfn _ f k => Module.staticBounds addr (k (FuncDef.maxStack f))
  | .ret fs => (addr, fs)

def Module.allocFitsCall {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) : Bool :=
  let (endAddr, stacks) := Module.staticBounds dataStart (mod FitVar)
  decide (endAddr ≤ dataLimit w ∧ dataLimit w + fns.get stacks idx ≤ (stackTop w).toNat)

def Module.allocFits {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (bs₁ bs₂ bs₃ : ByteArray) : Bool :=
  let (endAddr, stacks) := Module.staticBounds dataStart (mod FitVar)
  decide (endAddr + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit w ∧
    dataLimit w + fns.get stacks idx ≤ (stackTop w).toNat)

abbrev byteArrayFnSig (w : AddrWidth) : FnTy :=
  ([w, w, w, w, w, w], [AluWidth.W64])

abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

def callInterpFuel {w : AddrWidth} (fuel : Nat) {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) : Res ByteArrayRetTy :=
  (Module.interp Module.State.empty dataStart (mod (InterpVar w))).bind
    fun (state₀, addr₀, funcs) =>
  if addr₀ + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit w then
    let addr₁ := BitVec.ofNat w.bits addr₀
    let mem₁ := state₀.initState.mem.storeBytes addr₁ bs₁.toList
    let addr₂ := BitVec.ofNat w.bits (addr₀ + bs₁.size)
    let mem₂ := mem₁.storeBytes addr₂ bs₂.toList
    let addr₃ := BitVec.ofNat w.bits (addr₀ + bs₁.size + bs₂.size)
    let mem₃ := mem₂.storeBytes addr₃ bs₃.toList
    let args := (addr₁, BitVec.ofNat w.bits bs₁.size,
                 addr₂, BitVec.ofNat w.bits bs₂.size,
                 addr₃, BitVec.ofNat w.bits bs₃.size, ())
    let f : FnValRes w (byteArrayFnSig w).1 (byteArrayFnSig w).2 := hi ▸ fns.get funcs idx
    (f fuel state₀.initEnv (stackTop w) (state₀.initState.withMem mem₃) args).bind
      (fun (state', val, ()) =>
        match state'.mem.loadBytes addr₁ bs₁.size, state'.mem.loadBytes addr₂ bs₂.size,
          state'.mem.loadBytes addr₃ bs₃.size with
        | some l₁, some l₂, some l₃ => .ok (⟨⟨l₁⟩⟩, ⟨⟨l₂⟩⟩, ⟨⟨l₃⟩⟩, val)
        | _, _, _ => .stuck)
  else .oom

def evalFuel {w : AddrWidth} (fuel : Nat) {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1) : Res (vars Ty.Interp sig[idx].2) :=
  (Module.interp Module.State.empty dataStart (mod (InterpVar w))).bind fun (state₀, _, funcs) =>
    (fns.get funcs idx fuel state₀.initEnv (stackTop w) state₀.initState xs).bind
      fun (_, r) => .ok r

def findFuelRel (P : Nat → Bool) (a b : Nat) : Prop :=
  P b = false ∧ a = b + 1

theorem findFuel_acc (P : Nat → Bool) {k} (hk : P k = true) :
    ∀ d, d ≤ k → Acc (findFuelRel P) (k - d) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact .intro _ fun _ ⟨hfalse, _⟩ => by rw [Nat.sub_zero, hk] at hfalse; cases hfalse
  | succ d ih =>
    intro hd
    exact .intro _ fun m ⟨_, hstep⟩ => by
      have : m = k - d := by omega
      subst this
      exact ih (by omega)

def findFuelAux (P : Nat → Bool) (n : Nat) (h : Acc (findFuelRel P) n) :
    {k // P k = true} :=
  h.recC fun n _ ih =>
    match hp : P n with
    | true => ⟨n, hp⟩
    | false => ih (n + 1) ⟨hp, rfl⟩

def findFuel (P : Nat → Bool) (h : ∃ k, P k = true) : {k // P k = true} :=
  findFuelAux P 0 (let ⟨k, hk⟩ := h; Nat.sub_self k ▸ findFuel_acc P hk k (Nat.le_refl k))

end

end Lean.Kernel.LAsm.MemCfg.Impl.Interp
