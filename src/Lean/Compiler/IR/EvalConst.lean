/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import all Lean.Compiler.IR.Machine

/-!
The evaluation of constants. The body of a constant is almost always a sequence of allocations, calls
and loads of other constants, and its value is cached. `evalBody` runs such a body without bytecode.
As an example, it evaluates

  let x_1 : tagged := 5; let x_2 : obj := c; inc x_2; let x_3 : obj := ctor_0 x_1 x_2; ret x_3

A body with an instruction outside `canEvalBody` goes through bytecode.
-/

namespace Lean.IR.EvalConst

set_option autoImplicit false

/-! C++ evaluation of constants, calls and closures. The `n` arguments are the variables from `x` on. A
result of an object type is a reference. -/

@[extern "lean_bc_eval_load"]
opaque evalLoad (fn mod : @& Name) (ty : @& IRType) : BaseIO Scalar
@[extern "lean_bc_eval_call"]
opaque evalCall (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : StackFrameM Scalar
@[extern "lean_bc_eval_pap"]
opaque evalPap (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : StackFrameM Obj

/-- whether `evalBody` covers `b` -/
partial def canEvalBody (b : @& FnBody) : Bool :=
  match b with
  | .vdecl _ _ (.fap _ args _) b | .vdecl _ _ (.pap _ args _) b =>
    args.size ≤ Stack.maxVars && canEvalBody b
  | .vdecl _ _ (.lit _) b | .vdecl _ _ (.ctor ..) b | .inc _ _ _ _ b | .uset _ _ _ b
  | .sset _ _ _ _ _ b => canEvalBody b
  | .vdecl _ _ (.box ty _) b => ty.isScalar && canEvalBody b
  | .ret _ => true
  | _ => false

set_option compiler.exportBorrowAnnotation true in
/-- the number of variables of `d` plus one if `evalBody` covers the body of `d`, and its frame and the
arguments of its calls fit in the headroom of a value stack; otherwise `0` -/
@[export lean_bc_can_eval]
def canEval (d : @& Decl) : UInt32 :=
  match d with
  | .fdecl _ _ _ b info =>
    if info.maxVar ≤ Stack.maxVars && canEvalBody b then info.maxVar.toUInt32 + 1 else 0
  | .extern .. => 0

@[inline] def argObj : @& Arg → StackFrameM Obj
  | .var x => getObj x
  | .erased => return .erased

/-- the content of the slot of an argument of any type -/
@[inline] def argBits (a : @& Arg) : StackFrameM Scalar := return ⟨(← argObj a).bits⟩

/-- `x := e` for `e : ty`; the variables from `top` on are free -/
def assign (top x : @& VarId) (ty : @& IRType) (e : @& Expr) : StackFrameM Unit := do
  match e with
  | .lit v =>
    let (v, isObj) := v.bits ty
    if isObj then (Obj.ofBits v).inc 1
    setScalar x ⟨v⟩
  | .ctor c args =>
    if c.isScalar then setObj x (Scalar.box ⟨c.cidx.toUInt64⟩)
    else
      let o ← Obj.allocCtor c.cidx.toUInt64 c.size.toUInt64 c.scalarSize.toUInt64
      args.size.forM fun i _ => do o.setField i (← argObj args[i])
      setObj x o
  | .fap fn args mod =>
    if args.isEmpty then setScalar x (← evalLoad fn mod ty)
    else
      setCallArgs args
      setScalar x (← evalCall fn mod top args.size)
  | .pap fn args mod =>
    setCallArgs args
    setObj x (← evalPap fn mod top args.size)
  | .box ty y =>
    let v ← getScalar y
    match ty with
    | .float => setObj x (← Obj.boxFloat v)
    | .float32 => setObj x (← Obj.boxFloat32 v)
    | .uint64 | .usize => setObj x (← Obj.boxUInt64 v)
    | _ => setObj x v.box
  | _ => unreachable! -- see `canEvalBody`
where
  setCallArgs (args : @& Array Arg) : StackFrameM Unit :=
    args.size.forM fun i _ => do setScalar ⟨top.idx + i⟩ (← argBits args[i])

set_option compiler.exportBorrowAnnotation true in
/-- the value of the body `b`; the variables from `top` on are free -/
@[export lean_bc_eval_const]
partial def evalBody (top : @& VarId) (b : @& FnBody) : StackFrameM Scalar := do
  match b with
  | .vdecl x ty e b =>
    assign top x ty e
    evalBody top b
  | .inc x n _ _ b =>
    (← getObj x).inc n.toUInt64
    evalBody top b
  | .uset x i y b =>
    (← getObj x).store .b8 (Obj.fieldOffset i).toUSize (← getScalar y)
    evalBody top b
  | .sset x i off y ty b =>
    (← getObj x).store ty.width (Obj.fieldOffset i + off.toUInt32).toUSize (← getScalar y)
    evalBody top b
  | .ret a => argBits a
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
