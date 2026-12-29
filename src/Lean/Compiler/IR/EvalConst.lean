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
opaque evalCall (s : Stack) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : BaseIO Scalar
@[extern "lean_bc_eval_pap"]
opaque evalPap (s : Stack) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : BaseIO Obj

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
/-- whether `evalBody` covers the body of `d`, and its frame and the arguments of its calls fit in the
headroom of a value stack -/
@[export lean_bc_can_eval]
def canEval (d : @& Decl) : Bool :=
  match d with
  | .fdecl _ _ _ b info => info.maxVar ≤ Stack.maxVars && canEvalBody b
  | .extern .. => false

@[inline] def argObj (s : Stack) : @& Arg → BaseIO Obj
  | .var x => s.getObj x
  | .erased => return .erased

/-- the content of the slot of an argument of any type -/
@[inline] def argBits (s : Stack) (a : @& Arg) : BaseIO Scalar := return ⟨(← argObj s a).bits⟩

/-- `f i args[i]` for each argument from `i` on -/
@[specialize] def forArgs (args : @& Array Arg) (f : Nat → @& Arg → BaseIO Unit) (i : Nat := 0) :
    BaseIO Unit := do
  if h : i < args.size then
    f i args[i]
    forArgs args f (i + 1)

/-- `x := e` for `e : ty`; the variables from `top` on are free -/
def assign (s : Stack) (top x : @& VarId) (ty : @& IRType) (e : @& Expr) : BaseIO Unit := do
  match e with
  | .lit v =>
    let (v, isObj) := v.bits ty
    if isObj then Obj.inc ⟨v⟩ 1
    s.set x ⟨v⟩
  | .ctor c args =>
    if c.isScalar then s.setObj x (Scalar.box ⟨c.cidx.toUInt64⟩)
    else
      let o ← Obj.allocCtor c.cidx.toUInt64 c.size.toUInt64 c.scalarSize.toUInt64
      forArgs args fun i a => do o.setField i (← argObj s a)
      s.setObj x o
  | .fap fn args mod =>
    if args.isEmpty then s.set x (← evalLoad fn mod ty)
    else
      setCallArgs args
      s.set x (← evalCall s fn mod top args.size)
  | .pap fn args mod =>
    setCallArgs args
    s.setObj x (← evalPap s fn mod top args.size)
  | .box ty y =>
    let v ← s.get y
    match ty with
    | .float => s.setObj x (← Obj.boxFloat v)
    | .float32 => s.setObj x (← Obj.boxFloat32 v)
    | .uint64 | .usize => s.setObj x (← Obj.boxUInt64 v)
    | _ => s.setObj x v.box
  | _ => unreachable! -- see `canEvalBody`
where
  setCallArgs (args : @& Array Arg) : BaseIO Unit :=
    forArgs args fun i a => do s.set ⟨top.idx + i⟩ (← argBits s a)

set_option compiler.exportBorrowAnnotation true in
/-- the value of the body `b`; the variables from `top` on are free -/
@[export lean_bc_eval_const]
partial def evalBody (s : Stack) (top : @& VarId) (b : @& FnBody) : BaseIO Scalar := do
  match b with
  | .vdecl x ty e b =>
    assign s top x ty e
    evalBody s top b
  | .inc x n _ _ b =>
    (← s.getObj x).inc n.toUInt64
    evalBody s top b
  | .uset x i y b =>
    (← s.getObj x).store .b8 (Obj.fieldOffset i).toUInt64 (← s.get y)
    evalBody s top b
  | .sset x i off y ty b =>
    let w : Width := match ty with
      | .uint8 => .b1
      | .uint16 => .b2
      | .uint32 | .float32 => .b4
      | _ => .b8
    (← s.getObj x).store w (Obj.fieldOffset i + off.toUInt32).toUInt64 (← s.get y)
    evalBody s top b
  | .ret a => argBits s a
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
