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
# Direct evaluation of constants

A constant is a declaration without parameters. The interpreter caches the result, so the cost of
lowering the body to bytecode can fall on a single evaluation. Many constants just build a value
from literals, constructors and calls, without control flow. We evaluate such bodies directly on
the value stack.

We check the whole body before starting. If the check fails, the interpreter can run the body as
bytecode without repeating any effects.
-/

namespace Lean.IR.EvalConst

set_option autoImplicit false

/-!
## References to other declarations

C++ resolves names in the active interpreter's environment. For an object constant, `evalLoad`
returns a borrowed reference. For a full or partial application C++ reads `n` slots starting at
variable `x`. The evaluator puts these arguments just past the locals, where a bytecode callee can
use them as the first slots of its frame.
-/

@[extern "lean_bc_eval_load"]
opaque evalLoad (fn mod : @& Name) (ty : @& IRType) : BaseIO Scalar
@[extern "lean_bc_eval_call"]
opaque evalCall (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : StackFrameM Scalar
@[extern "lean_bc_eval_pap"]
opaque evalPap (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : StackFrameM Obj

/--
Whether `evalBody` supports each instruction in `b`. A call or partial application takes at most
`Stack.maxVars` arguments, so that they fit past the frame.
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
Returns the first variable index past the locals if the body and the frame allow direct
evaluation. Even an empty frame gives index one, leaving zero to signal failure.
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

/-- Raw argument bits for a call or return. Here `Scalar` can carry an object too. -/
@[inline] def argBits (a : @& Arg) : StackFrameM Scalar := return ⟨(← argObj a).bits⟩

/-- Executes `let x : ty := e`. The arguments of a call go to the slots from `top` on. -/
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
/--
The value of the body `b`. `top` is the result of `canEval`. The caller must reserve the slots
before `top` on the value stack, so that the frame of a callee starts at the slot of `top`.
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
    (← getObj x).store .b8 (Obj.fieldOffset i).toUSize (← getScalar y)
    evalBody top b
  | .sset x i off y ty b =>
    (← getObj x).store ty.width (Obj.fieldOffset i + off.toUInt32).toUSize (← getScalar y)
    evalBody top b
  | .ret a => argBits a
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
