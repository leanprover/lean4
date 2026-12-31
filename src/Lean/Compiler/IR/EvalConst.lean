/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import Lean.Compiler.IR.Machine

/-!
# Evaluation of constants without bytecode

A *constant* is a declaration without parameters, for example
```
def x : tobj :=
  let x_1 : tagged := 1;
  let x_2 : tagged := 2;
  let x_3 : tobj := ctor_0[Prod.mk] x_1 x_2;
  ret x_3
```
The interpreter evaluates a constant once and stores its value. This module executes the body
directly from its λRC syntax tree. For a body that runs only once, this is faster than lowering.

This module supports only bodies that consist of a sequence of simple instructions, as in the
example. `canEval` checks this before the evaluation starts. The interpreter lowers all other
constants to bytecode.
-/

namespace Lean.IR.EvalConst

set_option autoImplicit false

/-!
## Other declarations

If the body refers to another declaration, C++ finds this declaration by its name.
-/

/-- The value of the constant `fn` of type `ty`. An object is borrowed. -/
@[extern "lean_bc_eval_load"]
opaque evalLoad (fn mod : @& Name) (ty : @& IRType) : BaseIO Scalar
/--
Calls `fn` with `n` arguments. The arguments are in consecutive stack slots after the variables of
the constant, and `top` is the variable that belongs to the first of these stack slots.
-/
@[extern "lean_bc_eval_call"]
opaque evalCall (fn mod : @& Name) (top : @& VarId) (n : @& Nat) : StackFrameM Scalar
/-- Applies `fn` partially to `n` arguments, which are in the same place as for `evalCall`. -/
@[extern "lean_bc_eval_pap"]
opaque evalPap (fn mod : @& Name) (top : @& VarId) (n : @& Nat) : StackFrameM Obj

/--
Whether `evalBody` supports all instructions of `b`. The arguments of a call must have at most
`Stack.maxFrame` bytes, as for calls from bytecode.
-/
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
/--
The parameter `top` for `evalBody`, if `evalBody` supports `d`. This is the largest number of a
variable in `d` plus 1. If `evalBody` does not support `d`, the result is 0.
-/
@[export lean_bc_can_eval]
def canEval (d : @& Decl) : UInt32 :=
  match d with
  | .fdecl _ _ _ b info =>
    if info.maxVar ≤ Stack.maxVars && canEvalBody b then info.maxVar.toUInt32 + 1 else 0
  | .extern .. => 0

@[inline] def argObj : @& Arg → StackFrameM Obj
  | .var x => getObj x
  | .erased => return .erased

/-- The bits of an argument, which can be a scalar or an object. -/
@[inline] def argBits (a : @& Arg) : StackFrameM Scalar := return ⟨(← argObj a).bits⟩

/-- Executes `let x : ty := e`. The parameter `top` is the one of `evalBody`. -/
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
      args.size.forM fun i _ => do o.setField i.toUSize (← argObj args[i])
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
/--
Evaluates the body `b`. `top` is the variable after the last variable of `b`. In the introduction,
the last variable of `x` is `x_3`, so `top` is `x_4`.

The arguments of a call go to consecutive stack slots, starting with the stack slot of `top`. The
stack frame of a called bytecode function starts there too, so its arguments are already in the
correct place.
-/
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
    (← getObj x).store .bits64 (Obj.fieldOffset i.toUSize) (← getScalar y)
    evalBody top b
  | .sset x i off y ty b =>
    (← getObj x).store ty.width (Obj.fieldOffset i.toUSize + off.toUSize) (← getScalar y)
    evalBody top b
  | .ret a => argBits a
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
