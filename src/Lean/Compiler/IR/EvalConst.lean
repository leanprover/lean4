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
opaque evalLoad (h : Heap) (fn mod : @& Name) (ty : @& IRType) : Res Scalar
@[extern "lean_bc_eval_call"]
opaque evalCall (s : Stack) (h : Heap) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : Res Scalar
@[extern "lean_bc_eval_pap"]
opaque evalPap (s : Stack) (h : Heap) (fn mod : @& Name) (x : @& VarId) (n : @& Nat) : Res Obj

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

@[inline] def argObj (s : Stack) : @& Arg → Obj
  | .var x => s.getObj x
  | .erased => .erased

/-- the content of the slot of an argument of any type -/
@[inline] def argBits (s : Stack) (a : @& Arg) : Scalar := ⟨(argObj s a).bits⟩

/-- `store _ i args[i]` for each argument from `i` on, starting with `a` -/
@[specialize] def forArgs {α : Type} (args : @& Array Arg) (store : α → Nat → @& Arg → α) (a : α)
    (i : Nat := 0) : α :=
  if h : i < args.size then forArgs args store (store a i args[i]) (i + 1) else a

/-- the stack and the heap after an instruction -/
structure State where
  stack : Stack
  heap : Heap
  deriving Inhabited

/-- `x := e` for `e : ty`; the variables from `top` on are free -/
def assign (s : Stack) (h : Heap) (top x : @& VarId) (ty : @& IRType) (e : @& Expr) : State :=
  let setCallArgs (args : @& Array Arg) :=
    forArgs args (fun (s : Stack) i a => s.set ⟨top.idx + i⟩ (argBits s a)) s
  let set (s : Stack) (r : Res Scalar) : State := ⟨s.set x r.val, r.heap⟩
  let setObj (s : Stack) (r : Res Obj) : State := ⟨s.setObj x r.val, r.heap⟩
  match e with
  | .lit v =>
    let (v, isObj) := v.bits ty
    ⟨s.set x ⟨v⟩, if isObj then h.inc ⟨v⟩ 1 else h⟩
  | .ctor c args =>
    if c.isScalar then ⟨s.setObj x (Scalar.box ⟨c.cidx.toUInt64⟩), h⟩
    else
      let ⟨o, h⟩ := h.allocCtor c.cidx.toUInt64 c.size.toUInt64 c.scalarSize.toUInt64
      setObj s ⟨o, forArgs args (fun h i a => h.setField o i (argObj s a)) h⟩
  | .fap fn args mod =>
    if args.isEmpty then set s (evalLoad h fn mod ty)
    else let s := setCallArgs args; set s (evalCall s h fn mod top args.size)
  | .pap fn args mod => let s := setCallArgs args; setObj s (evalPap s h fn mod top args.size)
  | .box ty y =>
    let v := s.get y
    match ty with
    | .float => setObj s (h.boxFloat v)
    | .float32 => setObj s (h.boxFloat32 v)
    | .uint64 | .usize => setObj s (h.boxUInt64 v)
    | _ => ⟨s.setObj x v.box, h⟩
  | _ => unreachable! -- see `canEvalBody`

set_option compiler.exportBorrowAnnotation true in
/-- the value of the body `b`; the variables from `top` on are free -/
@[export lean_bc_eval_const]
partial def evalBody (s : Stack) (h : Heap) (top : @& VarId) (b : @& FnBody) : Res Scalar :=
  match b with
  | .vdecl x ty e b => let ⟨s, h⟩ := assign s h top x ty e; evalBody s h top b
  | .inc x n _ _ b => evalBody s (h.inc (s.getObj x) n.toUInt64) top b
  | .uset x i y b =>
    evalBody s (h.store .b8 (s.getObj x) (Heap.fieldOffset i).toUInt64 (s.get y)) top b
  | .sset x i off y ty b =>
    let w : Width := match ty with
      | .uint8 => .b1
      | .uint16 => .b2
      | .uint32 | .float32 => .b4
      | _ => .b8
    let off := (Heap.fieldOffset i + off.toUInt32).toUInt64
    evalBody s (h.store w (s.getObj x) off (s.get y)) top b
  | .ret a => ⟨argBits s a, h⟩
  | _ => unreachable! -- see `canEvalBody`

end Lean.IR.EvalConst
