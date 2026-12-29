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

/-! C++ evaluation of constants, calls and closures. The `n` arguments are the variables from `x` on. -/

@[extern "lean_bc_eval_load"]
opaque evalLoad (f : Frame) (fn mod : @& Name) (ty : @& IRType) : Word
@[extern "lean_bc_eval_call"]
opaque evalCall (f : Frame) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : Word
@[extern "lean_bc_eval_pap"]
opaque evalPap (f : Frame) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : Word

/-- whether `evalBody` covers `b` -/
partial def canEvalBody (b : @& FnBody) : Bool :=
  match b with
  | .vdecl _ _ (.fap _ args _) b | .vdecl _ _ (.pap _ args _) b =>
    args.size ≤ Frame.maxVars && canEvalBody b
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
  | .fdecl _ _ _ b info => info.maxVar ≤ Frame.maxVars && canEvalBody b
  | .extern .. => false

@[inline] def arg (f : Frame) : @& Arg → Word
  | .var x => f.get x
  | .erased => Frame.boxScalar 0

/-- `store i args[i]` for each argument from `i` on -/
@[specialize] def storeArgs (f : Frame) (args : @& Array Arg) (store : Frame → Nat → Word → Frame)
    (i : Nat := 0) : Frame :=
  if h : i < args.size then storeArgs (store f i (arg f args[i])) args store (i + 1) else f

/-- `x := e` for `e : ty`; the variables from `top` on are free -/
def assign (f : Frame) (top x : @& VarId) (ty : @& IRType) (e : @& Expr) : Frame :=
  let storeCallArgs (args : @& Array Arg) := storeArgs f args fun f i v => f.set ⟨top.idx + i⟩ v
  let setResult (r : Frame × Word) := r.1.set x r.2
  match e with
  | .lit v =>
    let (v, isObj) := v.word ty
    (if isObj then f.inc v 1 else f).set x v
  | .ctor c args =>
    if c.isScalar then f.set x (Frame.boxScalar c.cidx.toUInt64)
    else
      let (f, o) := f.allocCtor c.cidx.toUInt64 c.size.toUInt64 c.scalarSize.toUInt64
      (storeArgs f args fun f i v => f.setField o i v).set x o
  | .fap fn args mod =>
    if args.isEmpty then f.set x (evalLoad f fn mod ty)
    else let f := storeCallArgs args; f.set x (evalCall f fn mod top args.size)
  | .pap fn args mod => let f := storeCallArgs args; f.set x (evalPap f fn mod top args.size)
  | .box ty y =>
    let v := f.get y
    match ty with
    | .float => setResult (f.boxFloat v)
    | .float32 => setResult (f.boxFloat32 v)
    | .uint64 | .usize => setResult (f.boxUInt64 v)
    | _ => f.set x (Frame.boxScalar v.bits)
  | _ => unreachable! -- see `canEvalBody`

set_option compiler.exportBorrowAnnotation true in
/-- the value of the body `b`; the variables from `top` on are free -/
@[export lean_bc_eval_const]
partial def evalBody (f : Frame) (top : @& VarId) (b : @& FnBody) : Word :=
  match b with
  | .vdecl x ty e b => evalBody (assign f top x ty e) top b
  | .inc x n _ _ b => evalBody (f.inc (f.get x) n.toUInt64) top b
  | .uset x i y b => evalBody (f.setField (f.get x) i (f.get y)) top b
  | .sset x i off y ty b =>
    let w : Width := match ty with
      | .uint8 => .b1
      | .uint16 => .b2
      | .uint32 | .float32 => .b4
      | _ => .b8
    evalBody (f.store w (f.get x) (Frame.fieldOffset i + off.toUInt32).toUInt64 (f.get y)) top b
  | .ret a => arg f a
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
