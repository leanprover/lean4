/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import all Lean.Compiler.IR.BytecodeLoop
import all Lean.Compiler.IR.BytecodeLower

/-!
The evaluation of constants. The body of a constant is almost always a sequence of allocations, calls
and loads of other constants, and its value is cached. `evalBody` runs such a body without bytecode.
As an example, it evaluates

  let x_1 : tagged := 5; let x_2 : obj := c; inc x_2; let x_3 : obj := ctor_0 x_1 x_2; ret x_3

The variable `x_i` lives in the slot `i - 1` of a frame on the value stack, as in bytecode. A body
with an instruction outside `canEval` goes through bytecode.
-/

namespace Lean.IR.BytecodeConst

open BytecodeLoop.Raw
open BytecodeLower (objAddr slot fieldOffset scalarSize)

set_option autoImplicit false

/-! The C++ functions that evaluate calls, on the arguments in the `n` words at `args` -/

@[extern "lean_bc_eval_load"]
opaque evalLoad (fp : UInt64) (fn mod : @& Name) (ty : @& IRType) : UInt64
@[extern "lean_bc_eval_call"] opaque evalCall (fn mod : @& Name) (args n : UInt64) : UInt64
@[extern "lean_bc_eval_pap"] opaque evalPap (fn mod : @& Name) (args n : UInt64) : UInt64

set_option compiler.exportBorrowAnnotation true in
/-- whether `evalBody` covers `b` -/
@[export lean_bc_can_eval]
partial def canEval (b : @& FnBody) : Bool :=
  match b with
  | .vdecl _ ty e b =>
    !(ty matches .struct .. | .union ..) &&
      (match e with
      | .lit _ | .ctor .. | .fap .. | .pap .. => true
      | .box ty _ => ty.isScalar
      | _ => false) && canEval b
  | .inc _ _ _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b => canEval b
  | .ret _ => true
  | _ => false

@[inline] def var (fp : UInt64) (x : VarId) : UInt64 := ld64 fp (fp + (slot x).toUInt64)

@[inline] def arg (fp : UInt64) : @& Arg → UInt64
  | .var x => var fp x
  | .erased => 1

/-- stores `args` from the argument `i` on in the words from `a` on -/
def storeArgs (fp a : UInt64) (args : @& Array Arg) (i : Nat := 0) : UInt64 :=
  if h : i < args.size then storeArgs (st64 fp a (arg fp args[i])) (a + 8) args (i + 1) else fp

/-- a new reference to the object `a` of the declaration -/
@[inline] def obj {α : Type} (fp : UInt64) (a : @& α) : UInt64 :=
  let v := objAddr a
  after (incN fp v 1) v

def evalLit (fp : UInt64) (ty : @& IRType) (v : @& LitVal) : UInt64 :=
  match v with
  | .num n =>
    match ty with
    | .float => (Float.ofNat n).toBits
    | .float32 => (Float32.ofNat n).toBits.toUInt64
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => n.toUInt64
    | _ => obj fp n
  | .str s => obj fp s
  | .byteArray b => obj fp b
  | .float bits => bits
  | .float32 bits => bits.toUInt64

/-- the value of `e : ty`; the words from `top` on are free -/
def evalExpr (fp top : UInt64) (ty : @& IRType) (e : @& Expr) : UInt64 :=
  match e with
  | .lit v => evalLit fp ty v
  | .ctor c args =>
    if c.isScalar then 2 * c.cidx.toUInt64 + 1
    else
      let o := allocCtor fp c.cidx.toUInt64 c.size.toUInt64 (scalarSize c).toUInt64
      after (storeArgs fp (o + 8) args) o
  | .fap fn args mod =>
    if args.isEmpty then evalLoad fp fn mod ty
    else evalCall fn mod (after (storeArgs fp top args) top) args.size.toUInt64
  | .pap fn args mod => evalPap fn mod (after (storeArgs fp top args) top) args.size.toUInt64
  | .box ty x =>
    let v := var fp x
    match ty with
    | .float => boxF64 fp v
    | .float32 => boxF32 fp v
    | .uint64 | .usize => boxUInt64 fp v
    | _ => 2 * v + 1
  | _ => unreachable fp

set_option compiler.exportBorrowAnnotation true in
/-- the value of the body `b` in the frame `fp`; the words from `top` on are free -/
@[export lean_bc_eval_const]
partial def evalBody (fp top : UInt64) (b : @& FnBody) : UInt64 :=
  match b with
  | .vdecl x ty e b => evalBody (st64 fp (fp + (slot x).toUInt64) (evalExpr fp top ty e)) top b
  | .inc x n _ _ b => evalBody (incN fp (var fp x) n.toUInt64) top b
  | .uset x i y b => evalBody (st64 fp (var fp x + (fieldOffset i).toUInt64) (var fp y)) top b
  | .sset x i off y ty b =>
    let a := var fp x + (fieldOffset i + off.toUInt32).toUInt64
    let v := var fp y
    let fp := match ty with
      | .uint8 => st8 fp a v
      | .uint16 => st16 fp a v
      | .uint32 | .float32 => st32 fp a v
      | _ => st64 fp a v
    evalBody fp top b
  | .ret a => arg fp a
  | _ => unreachable fp

end Lean.IR.BytecodeConst
