/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Init.Data.UInt.Basic
import all Lean.Compiler.IR.Machine
import Init.Data.Float
import Init.Data.Hashable
meta import Init.Meta
meta import Init.Data.ToString.Macro
meta import Init.Data.String.Defs

/-!
The loop of the bytecode interpreter, see `src/library/ir_bytecode.h`. `step` defines the meaning of
each op over the primitives of a `Machine`, and `run` iterates `step` on the `Machine` of raw
memory.

As an example, the instruction `load64 A B C` with the operands `A = 16`, `B = 8` and `C = 24` loads
the 8-byte scalar at byte offset 24 of the object in slot 8 into slot 16, then continues with the
next instruction: `step s` is `k (next (setSlot s 16 (load s .b8 (slot s 8) 24)) 3)`.
-/

namespace Lean.Compiler.Bytecode.Loop

open IR (Stack Heap Obj Res Width)

set_option autoImplicit false

/--
The ops of the bytecode. `step` gives the operands of each op. The last ops are the constructors of
`Prim` in the same order.
-/
public inductive Op where
  | link | mov | movi | movk | load64 | load32 | load16 | load8 | store64 | store32 | store16
  | store8 | proj_inc | alloc_ctor | set_tag | reset | inc | inc_n | inc_ref | inc_ref_n | dec
  | dec_ref | del | is_shared | box | unbox | unbox8 | unbox16 | jmp | br_eq | br_tag_eq | ret
  | reti | unreachable | check_memory | tailcall | pcall1 | pcall2 | pcall3 | pcall4 | pcall5
  | pcall6 | pcall7 | pcall8 | pcall_n | papply_1 | papply_2 | papply_3 | papply_4 | apply_n
  | alloc_closure | set_ctx | ldconst | site_call | jmp_mov1 | jmp_mov2 | jmp_mov3 | jmp_mov4
  | jmp_mov5 | jmp_mov6 | jmp_mov7 | jmp_mov8 | tailcall_mov1 | tailcall_mov2 | tailcall_mov3
  | tailcall_mov4 | tailcall_mov5 | tailcall_mov6 | tailcall_mov7 | tailcall_mov8 | ctor1 | ctor2
  | ctor3 | ctor4 | ctor5 | ctor6 | ctor7 | ctor8 | reuse1 | reuse2 | reuse3 | reuse4 | reuse5
  | reuse6 | reuse7 | reuse8 | reuse_n | box_float | unbox_float | box_float32 | unbox_float32
  | ncall0_u64 | ncall0_u32 | ncall0_u16 | ncall0_u8 | ncall1_u64 | ncall1_u32 | ncall1_u16
  | ncall1_u8 | ncall2_u64 | ncall2_u32 | ncall2_u16 | ncall2_u8 | ncall3_u64 | ncall3_u32
  | ncall3_u16 | ncall3_u8 | ncall4_u64 | ncall4_u32 | ncall4_u16 | ncall4_u8 | ncall5_u64
  | ncall5_u32 | ncall5_u16 | ncall5_u8 | ncall6_u64 | ncall6_u32 | ncall6_u16 | ncall6_u8
  | ncall7_u64 | ncall7_u32 | ncall7_u16 | ncall7_u8 | ncall8_u64 | ncall8_u32 | ncall8_u16
  | ncall8_u8 | ncall9_u64 | ncall9_u32 | ncall9_u16 | ncall9_u8 | ncall10_u64 | ncall10_u32
  | ncall10_u16 | ncall10_u8 | ncall11_u64 | ncall11_u32 | ncall11_u16 | ncall11_u8 | ncall12_u64
  | ncall12_u32 | ncall12_u16 | ncall12_u8
  | natAdd | natSub | natDecEq | natDecLt | natDecLe | uint32Add
  | uint32Sub | uint32DecEq | uint32DecLt | uint32ToNat | uint64DecEq | uint64DecLt | unboxUInt64
  | boxUInt64 | arrayGetSize | arrayGetBorrowed | arrayFGetBorrowed | stringLength | natMul | natMod
  | intDecEq | uint32Mul | uint32ShiftRight | uint32DecLe | uint64Add | uint64Mul | uint64Xor
  | uint64ShiftRight | uint64ToUSize | usizeOfNat | arrayUGetBorrowed | arrayUSet | arraySet
  | arraySwap | uint64Sub | uint64LAnd | uint64LOr
  | uint64ShiftLeft | uint64DecLe | uint64MixHash | uint32LAnd | uint32LOr | uint32Xor
  | uint32ShiftLeft | uint8DecEq | uint8DecLt | uint8DecLe | floatAdd | floatSub | floatMul
  | floatDiv | floatDecLt | floatDecLe | arrayFGet | arrayUGet | arrayFSet | usizeToNat | intAdd
  | intSub | intMul | intDecLt | byteArrayFGet | byteArrayUGet | stringGetFast | stringNextFast
  | uint8Add | uint8Sub | arrayEnsureExclusive | arrayFSetExclusiveNoDec | arrayUSetExclusiveNoDec
  deriving Inhabited

/-- the functions of `lean.h` that have an op -/
public inductive Prim where
  | natAdd | natSub | natDecEq | natDecLt | natDecLe | uint32Add | uint32Sub | uint32DecEq
  | uint32DecLt | uint32ToNat | uint64DecEq | uint64DecLt | unboxUInt64 | boxUInt64 | arrayGetSize
  | arrayGetBorrowed | arrayFGetBorrowed | stringLength | natMul | natMod | intDecEq | uint32Mul
  | uint32ShiftRight | uint32DecLe | uint64Add | uint64Mul | uint64Xor | uint64ShiftRight
  | uint64ToUSize | usizeOfNat | arrayUGetBorrowed | arrayUSet | arraySet | arraySwap | uint64Sub
  | uint64LAnd | uint64LOr | uint64ShiftLeft
  | uint64DecLe | uint64MixHash | uint32LAnd | uint32LOr | uint32Xor | uint32ShiftLeft | uint8DecEq
  | uint8DecLt | uint8DecLe | floatAdd | floatSub | floatMul | floatDiv | floatDecLt | floatDecLe
  | arrayFGet | arrayUGet | arrayFSet | usizeToNat | intAdd | intSub | intMul | intDecLt
  | byteArrayFGet | byteArrayUGet | stringGetFast | stringNextFast | uint8Add | uint8Sub
  | arrayEnsureExclusive | arrayFSetExclusiveNoDec | arrayUSetExclusiveNoDec

@[inline] public def Prim.arity : Prim → Nat
  | .uint32ToNat | .unboxUInt64 | .boxUInt64 | .arrayGetSize | .stringLength | .uint64ToUSize
  | .usizeOfNat | .usizeToNat | .arrayEnsureExclusive => 1
  | .arrayGetBorrowed | .arrayUSet | .arraySet | .arraySwap | .arrayFSet
  | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec => 3
  | _ => 2

/-- a number of arguments or fields -/
inductive Arity where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

/--
The machine that bytecode runs on. A state `s : σ` has the current instruction, the frame of the
current function with 8-byte slots at byte offsets, the constant pool of the current function, the
return records of the bytecode calls since the last entry from C, and a heap of Lean objects. A
state is valid until its first transition. `n` is the number of operands of the current instruction.
-/
class Machine (σ : Type) where
  op : σ → Op
  /-- operand `i` of the current instruction -/
  opnd : σ → Nat → UInt64
  /-- continues with the next instruction -/
  next : σ → (n : Nat) → σ
  /-- continues with the branch target in operand `i` -/
  jump : σ → (i : Nat) → σ
  slot : σ → (off : UInt64) → UInt64
  setSlot : σ → (off v : UInt64) → σ
  /-- the parallel move of the slot of operand `m + i` to the slot of operand `i`, for `i < m` -/
  moveSlots : σ → (m : Nat) → σ
  const : σ → (i : UInt64) → UInt64
  /-- the scalar of width `w` at byte offset `off` of the object `o` -/
  load : σ → (w : Width) → (o off : UInt64) → UInt64
  store : σ → (w : Width) → (o off v : UInt64) → σ
  inc : σ → (o m : UInt64) → σ
  incRef : σ → (o m : UInt64) → σ
  dec : σ → (o : UInt64) → σ
  decRef : σ → (o : UInt64) → σ
  del : σ → (o : UInt64) → σ
  isExclusive : σ → (o : UInt64) → Bool
  tag : σ → (o : UInt64) → UInt64
  setTag : σ → (o t : UInt64) → σ
  allocCtor : σ → (tag fields scalars : UInt64) → σ × UInt64
  /-- releases the first `m` fields of the exclusive object `o` -/
  releaseFields : σ → (o m : UInt64) → σ
  allocClosure : σ → (fn arity fixed : UInt64) → σ × UInt64
  /-- stores the fixed arguments of a closure of a bytecode function in `o`: the boxed index `i` of
  the function, its declaration, and the environment and options of the interpreter -/
  setCtx : σ → (o i : UInt64) → σ
  boxFloat : σ → (bits : UInt64) → (single : Bool) → σ × UInt64
  unboxFloat : σ → (o : UInt64) → (single : Bool) → UInt64
  /-- the application of the closure `f` to `m` arguments in the slots from `off` on -/
  applyN : σ → (f m off : UInt64) → σ × UInt64
  /-- the application of the closure `f` to the arguments `args i` for `i < m` -/
  apply : σ → (f : UInt64) → (m : Arity) → (args : Nat → UInt64) → σ × UInt64
  /-- whether `papply_m` can enter the bytecode of its closure -/
  canApplyFast : σ → (m : Arity) → Bool
  applyFast : σ → (m : Arity) → σ
  /-- the call of the call site `c`, evaluated in C++ -/
  siteCall : σ → (c : UInt64) → σ × UInt64
  /--
  the native function `f` on the objects or integers `args i` for `i < m`; the result is an integer of
  width `w` or, for `.b8`, an object
  -/
  ncall : σ → (f : UInt64) → (m : Arity) → (w : Width) → (args : Nat → UInt64) → σ × UInt64
  /-- whether the constant site `i` holds its value, see `ldconst` -/
  isConstLoaded : σ → (i : UInt64) → Bool
  loadedConst : σ → (i : UInt64) → UInt64
  /-- the value of the constant site `c`, evaluated in C++ -/
  loadConst : σ → (c : UInt64) → σ × UInt64
  /-- the argument `i` of the next `pushCall` -/
  setArg : σ → (i : Nat) → (v : UInt64) → σ
  /-- the first `m` arguments of the next `pushCall`, from the slots from `off` on -/
  setArgs : σ → (off m : UInt64) → σ
  /-- a call of `fn` that returns into the slot of operand 0 -/
  pushCall : σ → (fn : UInt64) → (n : Nat) → σ
  tailCall : σ → (fn : UInt64) → σ
  /-- whether there is no return record -/
  isBase : σ → Bool
  popCall : σ → (v : UInt64) → σ
  /-- creates the bytecode of the current function, whose only instruction is `link`, and enters it -/
  link : σ → σ
  /-- throws an exception if the process exceeds its memory limit -/
  checkMemory : σ → σ
  unreachable : σ → σ × UInt64
  /-- the `lean.h` function `p` on the arguments `args i` for `i < p.arity` -/
  prim : σ → (p : Prim) → (args : Nat → UInt64) → σ × UInt64

open Machine

/-
`foldN` and the definitions up to `step` are `macro_inline`, so that they have no compiled code of
their own. Their bodies let-bind each state or value that they use twice. `slotFrom` is
`inline`: its callers apply it partially, and `macro_inline` turns a partial application into a
closure.
-/

/-- `f (m - 1) (… (f 0 a))` for `m ≤ 8` -/
@[macro_inline] def foldN {α : Type} (m : Arity) (f : Nat → α → α) (a : α) : α :=
  match m with
  | .a1 => f 0 a
  | .a2 => f 1 (f 0 a)
  | .a3 => f 2 (f 1 (f 0 a))
  | .a4 => f 3 (f 2 (f 1 (f 0 a)))
  | .a5 => f 4 (f 3 (f 2 (f 1 (f 0 a))))
  | .a6 => f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a)))))
  | .a7 => f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a))))))
  | .a8 => f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a)))))))
  | _ => a

variable {σ : Type} [Machine σ] {α : Type}

@[macro_inline] def slotOf (s : σ) (i : Nat) : UInt64 := let s := s; slot s (opnd s i)
@[macro_inline] def setSlotOf (s : σ) (i : Nat) (v : UInt64) : σ :=
  let s := s; setSlot s (opnd s i) v
/-- the slot of operand `i₀ + i` -/
@[inline] def slotFrom (s : σ) (i₀ i : Nat) : UInt64 := slotOf s (i₀ + i)
/-- `A := v`, then the next instruction -/
@[macro_inline] def put (s : σ) (n : Nat) (v : UInt64) : σ := next (setSlotOf s 0 v) n
/-- `A := r.2` in the state `r.1`, then the next instruction -/
@[macro_inline] def setA (n : Nat) (r : σ × UInt64) : σ := let r := r; put r.1 n r.2
@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1
@[macro_inline] def branch (s : σ) (c : Bool) (k : σ → α) : α :=
  let s := s; if c then k (jump s 2) else k (next s 3)

@[macro_inline] def ret (s : σ) (v : UInt64) (k : σ → α) (done : σ × UInt64 → α) : α :=
  let s := s; let v := v
  if isBase s then done (s, v) else k (popCall s v)

@[macro_inline] def setArgOf (i : Nat) (s : σ) : σ := let s := s; setArg s i (slotOf s (1 + i))
/-- `pcallm A X0 … F` -/
@[macro_inline] def pcall (s : σ) (m : Arity) : σ :=
  let s := s
  let s := foldN m setArgOf s
  pushCall s (opnd s (1 + m.toNat)) (2 + m.toNat)

/-- `papply_m A B X0 …` -/
@[macro_inline] def papply (s : σ) (m : Arity) (k : σ → α) : α :=
  let s := s
  if canApplyFast s m then k (applyFast s m)
  else k (setA (2 + m.toNat) (apply s (slotOf s 1) m (slotFrom s 2)))

@[macro_inline] def setField (o : UInt64) (i₀ i : Nat) (s : σ) : σ :=
  let s := s
  store s .b8 o (8 + 8 * i.toUInt64) (slotOf s (i₀ + i))

/-- `ctorm A B C X0 …` and `reusem A B C D X0 …`: the fields of `o` from the operands `i₀ + i` -/
@[macro_inline] def setFields (s : σ) (m : Arity) (i₀ : Nat) (o : UInt64) : σ :=
  let o := o
  next (setSlotOf (foldN m (setField o i₀) s) 0 o) (i₀ + m.toNat)

@[macro_inline] def ctor (s : σ) (m : Arity) : σ :=
  let s := s
  let (s, o) := allocCtor s (opnd s 1) m.toNat.toUInt64 (opnd s 2)
  setFields s m 3 o

/-- the object of `reusem A B C D X0 …` and `reuse_n A B C D E`: the object `B`, with the tag in the low
byte of `C` if `C` has the bit 8, or a new object if `B` is a scalar -/
@[macro_inline] def reuseCell (s : σ) (m : UInt64) (k : σ → UInt64 → α) : α :=
  let s := s
  let o := slotOf s 1
  let c := opnd s 2
  if isScalar o then
    let (s, o) := allocCtor s (c &&& 255) m (opnd s 3)
    k s o
  else if c >>> 8 != 0 then k (setTag s o c) o
  else k s o

@[macro_inline] def reuse (s : σ) (m : Arity) (k : σ → α) : α :=
  reuseCell s m.toNat.toUInt64 fun s o => k (setFields s m 4 o)

/-- `jmp_movm A1 … B1 … L` and `tailcall_movm A1 … B1 … F` -/
@[macro_inline] def jmpMov (s : σ) (m : Arity) : σ :=
  let s := s; jump (moveSlots s m.toNat) (2 * m.toNat)
@[macro_inline] def tailcallMov (s : σ) (m : Arity) : σ :=
  let s := s; tailCall (moveSlots s m.toNat) (opnd s (2 * m.toNat))

/-- `ncallm_w A X0 … F` -/
@[macro_inline] def ncallOp (s : σ) (m : Arity) (w : Width) : σ :=
  let s := s
  setA (2 + m.toNat) (ncall s (const s (opnd s (1 + m.toNat))) m w (slotFrom s 1))

/-- `p A X0 …` -/
@[macro_inline] def primOp (s : σ) (p : Prim) : σ :=
  let s := s; setA (1 + p.arity) (prim s p (slotFrom s 1))

/-- one instruction: `k` of the next state, or `done` of the last state and the value that the
bytecode returns to C -/
@[macro_inline] def step (s : σ) (k : σ → α) (done : σ × UInt64 → α) : α :=
  let s := s
  match op s with
  | .mov => k <| put s 2 (slotOf s 1)
  | .movi => k <| put s 2 (opnd s 1)
  | .movk => k <| put s 2 (const s (opnd s 1))
  | .load64 => k <| put s 3 (load s .b8 (slotOf s 1) (opnd s 2))
  | .load32 => k <| put s 3 (load s .b4 (slotOf s 1) (opnd s 2))
  | .load16 => k <| put s 3 (load s .b2 (slotOf s 1) (opnd s 2))
  | .load8 => k <| put s 3 (load s .b1 (slotOf s 1) (opnd s 2))
  | .store64 => k <| next (store s .b8 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store32 => k <| next (store s .b4 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store16 => k <| next (store s .b2 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store8 => k <| next (store s .b1 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .proj_inc =>
    let o := load s .b8 (slotOf s 1) (opnd s 2)
    k <| put (inc s o 1) 3 o
  | .alloc_ctor => k <| setA 4 (allocCtor s (opnd s 1) (opnd s 2) (opnd s 3))
  | .set_tag => k <| next (setTag s (slotOf s 0) (opnd s 1)) 2
  | .reset =>
    let o := slotOf s 1
    if isExclusive s o then k <| put (releaseFields s o (opnd s 2)) 3 o
    else k <| put (decRef s o) 3 Obj.erased.bits
  | .inc => k <| next (inc s (slotOf s 0) 1) 1
  | .inc_n => k <| next (inc s (slotOf s 0) (opnd s 1)) 2
  | .inc_ref => k <| next (incRef s (slotOf s 0) 1) 1
  | .inc_ref_n => k <| next (incRef s (slotOf s 0) (opnd s 1)) 2
  | .dec => k <| next (dec s (slotOf s 0)) 1
  | .dec_ref => k <| next (decRef s (slotOf s 0)) 1
  | .del => k <| next (del s (slotOf s 0)) 1
  | .is_shared => k <| put s 2 (Bool.toUInt64 !(isExclusive s (slotOf s 1)))
  | .box => k <| put s 2 (IR.Scalar.box ⟨slotOf s 1⟩).bits
  | .unbox => k <| put s 2 (slotOf s 1 >>> 1).toUInt32.toUInt64
  | .unbox8 => k <| put s 2 (slotOf s 1 >>> 1).toUInt8.toUInt64
  | .unbox16 => k <| put s 2 (slotOf s 1 >>> 1).toUInt16.toUInt64
  | .jmp => k <| jump s 0
  | .br_eq => branch s (slotOf s 0 == opnd s 1) k
  | .br_tag_eq => branch s (tag s (slotOf s 0) == opnd s 1) k
  | .ret => ret s (slotOf s 0) k done
  | .reti => ret s (opnd s 0) k done
  | .unreachable => done (unreachable s)
  | .check_memory => k <| next (checkMemory s) 0
  | .tailcall => k <| tailCall s (opnd s 0)
  | .pcall1 => k <| pcall s .a1 | .pcall2 => k <| pcall s .a2 | .pcall3 => k <| pcall s .a3
  | .pcall4 => k <| pcall s .a4 | .pcall5 => k <| pcall s .a5 | .pcall6 => k <| pcall s .a6
  | .pcall7 => k <| pcall s .a7 | .pcall8 => k <| pcall s .a8
  | .pcall_n =>
    let s := setArgs s (opnd s 1) (opnd s 2)
    k <| pushCall s (opnd s 3) 4
  | .apply_n => k <| setA 4 (applyN s (slotOf s 1) (opnd s 2) (opnd s 3))
  | .papply_1 => papply s .a1 k | .papply_2 => papply s .a2 k
  | .papply_3 => papply s .a3 k | .papply_4 => papply s .a4 k
  | .alloc_closure => k <| setA 4 (allocClosure s (const s (opnd s 3)) (opnd s 1) (opnd s 2))
  | .set_ctx => k <| next (setCtx s (slotOf s 0) (opnd s 1)) 2
  | .ldconst =>
    if isConstLoaded s (opnd s 1) then k <| put s 3 (loadedConst s (opnd s 1))
    else k <| setA 3 (loadConst s (const s (opnd s 2)))
  | .link => k <| link s
  | .site_call => k <| setA 2 (siteCall s (const s (opnd s 1)))
  | .jmp_mov1 => k <| jmpMov s .a1 | .jmp_mov2 => k <| jmpMov s .a2 | .jmp_mov3 => k <| jmpMov s .a3
  | .jmp_mov4 => k <| jmpMov s .a4 | .jmp_mov5 => k <| jmpMov s .a5 | .jmp_mov6 => k <| jmpMov s .a6
  | .jmp_mov7 => k <| jmpMov s .a7 | .jmp_mov8 => k <| jmpMov s .a8
  | .tailcall_mov1 => k <| tailcallMov s .a1 | .tailcall_mov2 => k <| tailcallMov s .a2
  | .tailcall_mov3 => k <| tailcallMov s .a3 | .tailcall_mov4 => k <| tailcallMov s .a4
  | .tailcall_mov5 => k <| tailcallMov s .a5 | .tailcall_mov6 => k <| tailcallMov s .a6
  | .tailcall_mov7 => k <| tailcallMov s .a7 | .tailcall_mov8 => k <| tailcallMov s .a8
  | .ctor1 => k <| ctor s .a1 | .ctor2 => k <| ctor s .a2 | .ctor3 => k <| ctor s .a3
  | .ctor4 => k <| ctor s .a4 | .ctor5 => k <| ctor s .a5 | .ctor6 => k <| ctor s .a6
  | .ctor7 => k <| ctor s .a7 | .ctor8 => k <| ctor s .a8
  | .reuse1 => reuse s .a1 k | .reuse2 => reuse s .a2 k | .reuse3 => reuse s .a3 k
  | .reuse4 => reuse s .a4 k | .reuse5 => reuse s .a5 k | .reuse6 => reuse s .a6 k
  | .reuse7 => reuse s .a7 k | .reuse8 => reuse s .a8 k
  | .reuse_n => reuseCell s (opnd s 4) fun s o => k <| put s 5 o
  | .box_float => k <| setA 2 (boxFloat s (slotOf s 1) false)
  | .unbox_float => k <| put s 2 (unboxFloat s (slotOf s 1) false)
  | .box_float32 => k <| setA 2 (boxFloat s (slotOf s 1) true)
  | .unbox_float32 => k <| put s 2 (unboxFloat s (slotOf s 1) true)
  | .ncall0_u64 => k <| ncallOp s .a0 .b8 | .ncall0_u32 => k <| ncallOp s .a0 .b4
  | .ncall0_u16 => k <| ncallOp s .a0 .b2 | .ncall0_u8 => k <| ncallOp s .a0 .b1
  | .ncall1_u64 => k <| ncallOp s .a1 .b8 | .ncall1_u32 => k <| ncallOp s .a1 .b4
  | .ncall1_u16 => k <| ncallOp s .a1 .b2 | .ncall1_u8 => k <| ncallOp s .a1 .b1
  | .ncall2_u64 => k <| ncallOp s .a2 .b8 | .ncall2_u32 => k <| ncallOp s .a2 .b4
  | .ncall2_u16 => k <| ncallOp s .a2 .b2 | .ncall2_u8 => k <| ncallOp s .a2 .b1
  | .ncall3_u64 => k <| ncallOp s .a3 .b8 | .ncall3_u32 => k <| ncallOp s .a3 .b4
  | .ncall3_u16 => k <| ncallOp s .a3 .b2 | .ncall3_u8 => k <| ncallOp s .a3 .b1
  | .ncall4_u64 => k <| ncallOp s .a4 .b8 | .ncall4_u32 => k <| ncallOp s .a4 .b4
  | .ncall4_u16 => k <| ncallOp s .a4 .b2 | .ncall4_u8 => k <| ncallOp s .a4 .b1
  | .ncall5_u64 => k <| ncallOp s .a5 .b8 | .ncall5_u32 => k <| ncallOp s .a5 .b4
  | .ncall5_u16 => k <| ncallOp s .a5 .b2 | .ncall5_u8 => k <| ncallOp s .a5 .b1
  | .ncall6_u64 => k <| ncallOp s .a6 .b8 | .ncall6_u32 => k <| ncallOp s .a6 .b4
  | .ncall6_u16 => k <| ncallOp s .a6 .b2 | .ncall6_u8 => k <| ncallOp s .a6 .b1
  | .ncall7_u64 => k <| ncallOp s .a7 .b8 | .ncall7_u32 => k <| ncallOp s .a7 .b4
  | .ncall7_u16 => k <| ncallOp s .a7 .b2 | .ncall7_u8 => k <| ncallOp s .a7 .b1
  | .ncall8_u64 => k <| ncallOp s .a8 .b8 | .ncall8_u32 => k <| ncallOp s .a8 .b4
  | .ncall8_u16 => k <| ncallOp s .a8 .b2 | .ncall8_u8 => k <| ncallOp s .a8 .b1
  | .ncall9_u64 => k <| ncallOp s .a9 .b8 | .ncall9_u32 => k <| ncallOp s .a9 .b4
  | .ncall9_u16 => k <| ncallOp s .a9 .b2 | .ncall9_u8 => k <| ncallOp s .a9 .b1
  | .ncall10_u64 => k <| ncallOp s .a10 .b8 | .ncall10_u32 => k <| ncallOp s .a10 .b4
  | .ncall10_u16 => k <| ncallOp s .a10 .b2 | .ncall10_u8 => k <| ncallOp s .a10 .b1
  | .ncall11_u64 => k <| ncallOp s .a11 .b8 | .ncall11_u32 => k <| ncallOp s .a11 .b4
  | .ncall11_u16 => k <| ncallOp s .a11 .b2 | .ncall11_u8 => k <| ncallOp s .a11 .b1
  | .ncall12_u64 => k <| ncallOp s .a12 .b8 | .ncall12_u32 => k <| ncallOp s .a12 .b4
  | .ncall12_u16 => k <| ncallOp s .a12 .b2 | .ncall12_u8 => k <| ncallOp s .a12 .b1
  | .natAdd => k <| primOp s .natAdd | .natSub => k <| primOp s .natSub
  | .natDecEq => k <| primOp s .natDecEq | .natDecLt => k <| primOp s .natDecLt
  | .natDecLe => k <| primOp s .natDecLe | .uint32Add => k <| primOp s .uint32Add
  | .uint32Sub => k <| primOp s .uint32Sub | .uint32DecEq => k <| primOp s .uint32DecEq
  | .uint32DecLt => k <| primOp s .uint32DecLt | .uint32ToNat => k <| primOp s .uint32ToNat
  | .uint64DecEq => k <| primOp s .uint64DecEq | .uint64DecLt => k <| primOp s .uint64DecLt
  | .unboxUInt64 => k <| primOp s .unboxUInt64 | .boxUInt64 => k <| primOp s .boxUInt64
  | .arrayGetSize => k <| primOp s .arrayGetSize
  | .arrayGetBorrowed => k <| primOp s .arrayGetBorrowed
  | .arrayFGetBorrowed => k <| primOp s .arrayFGetBorrowed
  | .stringLength => k <| primOp s .stringLength | .natMul => k <| primOp s .natMul
  | .natMod => k <| primOp s .natMod | .intDecEq => k <| primOp s .intDecEq
  | .uint32Mul => k <| primOp s .uint32Mul | .uint32ShiftRight => k <| primOp s .uint32ShiftRight
  | .uint32DecLe => k <| primOp s .uint32DecLe | .uint64Add => k <| primOp s .uint64Add
  | .uint64Mul => k <| primOp s .uint64Mul | .uint64Xor => k <| primOp s .uint64Xor
  | .uint64ShiftRight => k <| primOp s .uint64ShiftRight
  | .uint64ToUSize => k <| primOp s .uint64ToUSize
  | .usizeOfNat => k <| primOp s .usizeOfNat
  | .arrayUGetBorrowed => k <| primOp s .arrayUGetBorrowed | .arrayUSet => k <| primOp s .arrayUSet
  | .arraySet => k <| primOp s .arraySet | .arraySwap => k <| primOp s .arraySwap
  | .uint64Sub => k <| primOp s .uint64Sub
  | .uint64LAnd => k <| primOp s .uint64LAnd | .uint64LOr => k <| primOp s .uint64LOr
  | .uint64ShiftLeft => k <| primOp s .uint64ShiftLeft | .uint64DecLe => k <| primOp s .uint64DecLe
  | .uint64MixHash => k <| primOp s .uint64MixHash | .uint32LAnd => k <| primOp s .uint32LAnd
  | .uint32LOr => k <| primOp s .uint32LOr | .uint32Xor => k <| primOp s .uint32Xor
  | .uint32ShiftLeft => k <| primOp s .uint32ShiftLeft | .uint8DecEq => k <| primOp s .uint8DecEq
  | .uint8DecLt => k <| primOp s .uint8DecLt | .uint8DecLe => k <| primOp s .uint8DecLe
  | .floatAdd => k <| primOp s .floatAdd | .floatSub => k <| primOp s .floatSub
  | .floatMul => k <| primOp s .floatMul | .floatDiv => k <| primOp s .floatDiv
  | .floatDecLt => k <| primOp s .floatDecLt | .floatDecLe => k <| primOp s .floatDecLe
  | .arrayFGet => k <| primOp s .arrayFGet | .arrayUGet => k <| primOp s .arrayUGet
  | .arrayFSet => k <| primOp s .arrayFSet | .usizeToNat => k <| primOp s .usizeToNat
  | .intAdd => k <| primOp s .intAdd | .intSub => k <| primOp s .intSub
  | .intMul => k <| primOp s .intMul | .intDecLt => k <| primOp s .intDecLt
  | .byteArrayFGet => k <| primOp s .byteArrayFGet | .byteArrayUGet => k <| primOp s .byteArrayUGet
  | .stringGetFast => k <| primOp s .stringGetFast
  | .stringNextFast => k <| primOp s .stringNextFast | .uint8Add => k <| primOp s .uint8Add
  | .uint8Sub => k <| primOp s .uint8Sub
  | .arrayEnsureExclusive => k <| primOp s .arrayEnsureExclusive
  | .arrayFSetExclusiveNoDec => k <| primOp s .arrayFSetExclusiveNoDec
  | .arrayUSetExclusiveNoDec => k <| primOp s .arrayUSetExclusiveNoDec

/-! The sizes of frames, instructions and `bc_rt`, see `layoutMatches` -/

/-- The size of the return record of a call: the caller's `fp` and `kp`, the address of the next
instruction and the address of the result slot. It is in the last bytes of the caller's frame. -/
public abbrev record : UInt64 := 32
/-- the binary logarithm of the size of a `bc_rt`, whose code is at offset 0 -/
abbrev rtLogSize : UInt64 := 5
/-- the offset of the constant pool in a `bc_rt` -/
abbrev rtConstsOff : UInt64 := 8
/-- the offset of the op `link` in a `bc_rt` -/
abbrev rtLinkOff : UInt64 := 16
/-- the offset of the declaration in a `bc_rt` -/
abbrev rtDeclOff : UInt64 := 24
/-- the number of fixed arguments of a closure before the arguments of its bytecode function -/
public abbrev closureFixed : UInt64 := 4

/-- whether the constants of `src/library/ir_bytecode.h` are the ones above; a frame and the arguments
of a call after it fit between the start of the headroom and the inaccessible last `guard` bytes of a
value stack -/
@[export lean_bc_layout_matches]
def layoutMatches (headroom guard rt consts link decl fixed : UInt64) : Bool :=
  headroom == Stack.headroom && rt == 1 <<< rtLogSize && consts == rtConstsOff &&
    link == rtLinkOff && decl == rtDeclOff && fixed == closureFixed &&
    2 * Stack.maxFrame ≤ headroom - guard

/-! The machine of raw memory. A state holds the stack, the heap, the current instruction and constant
pool, and the frame that the current entry from C started with. -/

namespace Raw

/-- `c_fn f a b : T := "code"` declares `f (a b : UInt64) : T` as the inline C expression `code`. A
parameter `s` has the type `Stack`, a parameter `h` the type `Heap`, and the default of `T` is
`UInt64`. -/
local syntax (docComment)? "c_fn " ident ident* (" : " ident)? " := " str : command
local macro_rules
  | `($[$doc]? c_fn $f $as* $[: $t]? := $code) => do
    let params ← as.mapM fun a => match a.getId with
      | `s => `(bracketedBinder| ($a : Stack))
      | `h => `(bracketedBinder| ($a : Heap))
      | _ => `(bracketedBinder| ($a : UInt64))
    let t := t.getD (mkIdent ``UInt64)
    `($[$doc]? @[extern $(mkIdent `c):ident inline $code] opaque $f $params* : $t)

@[extern c inline "*(uint16_t *)(#1)"] opaque readOp (ip : UInt64) : Op
c_fn code32 a := "(uint64_t)*(uint32_t *)(#1)"
c_fn jumpAt a := "(uint64_t)((char *)(#1) + 4 * (ptrdiff_t)*(int32_t *)(#1))"
/-- `h`, after the operation that returned `r` -/
c_fn after h r : Heap := "((void)#2, lean_box(0))"
/-- `s` with its frame at `fp` -/
c_fn moveTo s fp : Stack := "((void)#1, #2)"
c_fn moves s ip m : Stack :=
  "({ uint64_t * f_ = (uint64_t *)#1; const uint32_t * o_ = (const uint32_t *)(#2 + 4); \
    uint64_t v_[8]; \
    for (unsigned i_ = 0; i_ < #3; i_++) v_[i_] = *(uint64_t *)((char *)f_ + o_[#3 + i_]); \
    for (unsigned i_ = 0; i_ < #3; i_++) *(uint64_t *)((char *)f_ + o_[i_]) = v_[i_]; #1; })"
/-- whether `decRef` can free `o`; also true if `o` is shared between threads or persistent -/
@[extern c inline "lean_internal_get_rc((lean_object *)#2) <= 1"]
opaque mayFree (h : Heap) (o : UInt64) : Bool
/-- stores `i`, `decl` and the words 4 and 5 of the stack header `hdr` as the fixed arguments of `o` -/
c_fn setCtx h o i decl hdr : Heap :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#2); \
    uint64_t * h_ = (uint64_t *)#5; \
    lean_inc((lean_object *)#4); lean_inc((lean_object *)h_[4]); lean_inc((lean_object *)h_[5]); \
    x_[0] = (lean_object *)#3; x_[1] = (lean_object *)#4; \
    x_[2] = (lean_object *)h_[4]; x_[3] = (lean_object *)h_[5]; lean_box(0); })"
c_fn applyN s h f m off :=
  "(uint64_t)lean_apply_n((lean_object *)#3, #4, (lean_object **)(#1 + #5))"
c_fn apply1 h f a0 := "(uint64_t)lean_apply_1((lean_object *)#2, (lean_object *)#3)"
c_fn apply2 h f a0 a1 :=
  "(uint64_t)lean_apply_2((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn apply3 h f a0 a1 a2 :=
  "(uint64_t)lean_apply_3((lean_object *)#2, (lean_object *)#3, (lean_object *)#4, \
    (lean_object *)#5)"
c_fn apply4 h f a0 a1 a2 a3 :=
  "(uint64_t)lean_apply_4((lean_object *)#2, (lean_object *)#3, (lean_object *)#4, \
    (lean_object *)#5, (lean_object *)#6)"
c_fn closureArity h f := "(uint64_t)lean_closure_arity((lean_object *)#2)"
c_fn closureNumFixed h f := "(uint64_t)lean_closure_num_fixed((lean_object *)#2)"
c_fn closureFun h f := "(uint64_t)lean_closure_fun((lean_object *)#2)"
c_fn closureArgs h f := "(uint64_t)lean_closure_arg_cptr((lean_object *)#2)"
/-- the entry `arity ≤ 16` of `bc_cstub_table` -/
c_fn cstub arity := "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"
c_fn freeObject h o : Heap := "(lean_free_object((lean_object *)#2), lean_box(0))"
/-- copies the `n` words at `src` to `dst` -/
c_fn copyWords s dst src n : Stack := "(__builtin_memcpy((void *)#2, (void *)#3, 8 * #4), #1)"
/-- increments the reference counts of the `n` objects at `a` -/
c_fn incWords h a n : Heap :=
  "({ for (size_t i_ = 0; i_ < #3; i_++) lean_inc(((lean_object **)#2)[i_]); lean_box(0); })"
c_fn siteCall s h c :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); bc_site_call((void *)#3, (uint64_t *)#1); })"
c_fn loadConst h c := "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#2); })"
/--
`c_ncall m` declares `ncallm h w f a0 a1 …`, the call of the native function `f` with `m` objects. The
result is an integer of `w` bytes or, for `w = 8`, an object. An argument can also be an integer that
is zero-extended to 64 bits, see `Lower.maxUnboxedArgs`. As an example, the code of `ncall2`
for `w = 1` is

  (uint64_t)((uint8_t (*)(lean_object *, lean_object *))f)((lean_object *)a0, (lean_object *)a1)
-/
local macro "c_ncall " m:num : command => do
  let m := m.getNat
  let types := if m == 0 then "void" else ", ".intercalate (List.replicate m "lean_object *")
  let args := ", ".intercalate ((List.range m).map fun i => s!"(lean_object *)#{i + 4}")
  let call (result : String) := s!"(uint64_t)(({result} (*)({types}))#3)({args})"
  let code := "(#2 == 1 ? " ++ call "uint8_t" ++ " : #2 == 2 ? " ++ call "uint16_t" ++
    " : #2 == 4 ? " ++ call "uint32_t" ++ " : " ++ call "uint64_t" ++ ")"
  let as := (Array.range m).map fun i => mkIdent (.mkSimple s!"a{i}")
  let as := #[mkIdent `w, mkIdent `f] ++ as
  let code := Syntax.mkStrLit code
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(@[extern $(mkIdent `c):ident inline $code] opaque $f (h : Heap) ($as* : UInt64) : UInt64)
c_ncall 0
c_ncall 1
c_ncall 2
c_ncall 3
c_ncall 4
c_ncall 5
c_ncall 6
c_ncall 7
c_ncall 8
c_ncall 9
c_ncall 10
c_ncall 11
c_ncall 12
c_fn link s rt : Stack :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); #1; })"
c_fn checkMemory h : Heap :=
  "({ extern void bc_check_memory(void); bc_check_memory(); lean_box(0); })"
/-- the size of a stack minus 1; the stack is aligned to its size -/
c_fn stackMask s := "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"
/-- the address of the header of the stack -/
@[inline] def header (s : Stack) : UInt64 := s.fp &&& ~~~stackMask s
/-- the word `i` of the header of the stack, see `ir_bytecode.h` -/
@[inline] def headerWord (s : Stack) (i : UInt64) : UInt64 := s.ld64 (header s + 8 * i)
/-- throws a stack space exception if the offset `cfp &&& mask` is greater than `mask - headroom` -/
c_fn checkStackAt s cfp mask headroom : Stack :=
  "({ if (__builtin_expect((#2 & #3) > #3 - #4, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } #1; })"
/-- throws a stack space exception if a frame at `cfp` overflows the stack -/
@[inline] def checkStack (s : Stack) (cfp : UInt64) : Stack :=
  checkStackAt s cfp (stackMask s) Stack.headroom
/-- throws a stack space exception if the native stack pointer is below `limit` -/
c_fn checkNativeStack h limit : Heap :=
  "({ if (__builtin_expect((uint64_t)__builtin_frame_address(0) < #2, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
c_fn unreachable h :=
  "({ extern void bc_unreachable(void) __attribute__((noreturn)); bc_unreachable(); (uint64_t)0; })"
/-- the address `bc_rt_table + off` -/
c_fn rtTableAt off := "({ extern char * bc_rt_table; (uint64_t)(bc_rt_table + #1); })"
c_fn ldAcquire a := "__atomic_load_n((uint64_t *)(#1), __ATOMIC_ACQUIRE)"
@[inline] def rtOf (i : UInt64) : UInt64 := rtTableAt (i <<< rtLogSize)
@[inline] def rtCode (rt : UInt64) : UInt64 := ldAcquire rt
@[inline] def rtConsts (rt : UInt64) : UInt64 := ldAcquire (rt + rtConstsOff)

c_fn natAdd h a0 a1 := "(uint64_t)lean_nat_add((lean_object *)#2, (lean_object *)#3)"
c_fn natSub h a0 a1 := "(uint64_t)lean_nat_sub((lean_object *)#2, (lean_object *)#3)"
c_fn natDecEq h a0 a1 := "(uint64_t)lean_nat_dec_eq((lean_object *)#2, (lean_object *)#3)"
c_fn natDecLt h a0 a1 := "(uint64_t)lean_nat_dec_lt((lean_object *)#2, (lean_object *)#3)"
c_fn natDecLe h a0 a1 := "(uint64_t)lean_nat_dec_le((lean_object *)#2, (lean_object *)#3)"
c_fn uint32ToNat h a0 := "(uint64_t)lean_uint32_to_nat((uint32_t)#2)"
c_fn unboxUInt64 h a0 := "(uint64_t)lean_unbox_uint64((lean_object *)#2)"
c_fn boxUInt64 h a0 := "(uint64_t)lean_box_uint64(#2)"
c_fn arrayGetSize h a0 := "(uint64_t)lean_array_get_size((lean_object *)#2)"
/-- whether the natural number `i` is an index of the array `a` -/
@[extern c inline "lean_is_scalar((lean_object *)#3) && \
  lean_unbox((lean_object *)#3) < lean_array_size((lean_object *)#2)"]
opaque inBounds (h : Heap) (a i : UInt64) : Bool
c_fn arrayGetBorrowed h a0 a1 a2 :=
  "(uint64_t)lean_array_get_borrowed((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayFGetBorrowed h a0 a1 :=
  "(uint64_t)lean_array_fget_borrowed((lean_object *)#2, (lean_object *)#3)"
c_fn stringLength h a0 := "(uint64_t)lean_string_length((lean_object *)#2)"
c_fn natMul h a0 a1 := "(uint64_t)lean_nat_mul((lean_object *)#2, (lean_object *)#3)"
c_fn natMod h a0 a1 := "(uint64_t)lean_nat_mod((lean_object *)#2, (lean_object *)#3)"
c_fn intDecEq h a0 a1 := "(uint64_t)lean_int_dec_eq((lean_object *)#2, (lean_object *)#3)"
c_fn usizeOfNat h a0 := "(uint64_t)lean_usize_of_nat((lean_object *)#2)"
c_fn arrayUGetBorrowed h a0 a1 :=
  "(uint64_t)lean_array_uget_borrowed((lean_object *)#2, (size_t)#3)"
c_fn arrayUSet h a0 a1 a2 :=
  "(uint64_t)lean_array_uset((lean_object *)#2, (size_t)#3, (lean_object *)#4)"
c_fn arraySet h a0 a1 a2 :=
  "(uint64_t)lean_array_set((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arraySwap h a0 a1 a2 :=
  "(uint64_t)lean_array_swap((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayFGet h a0 a1 := "(uint64_t)lean_array_fget((lean_object *)#2, (lean_object *)#3)"
c_fn arrayUGet h a0 a1 := "(uint64_t)lean_array_uget((lean_object *)#2, (size_t)#3)"
c_fn arrayFSet h a0 a1 a2 :=
  "(uint64_t)lean_array_fset((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayEnsureExclusive h a0 := "(uint64_t)lean_ensure_exclusive_array((lean_object *)#2)"
c_fn arrayFSetExclusiveNoDec h a0 a1 a2 :=
  "(uint64_t)lean_array_fset_exclusive_no_dec((lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4)"
c_fn arrayUSetExclusiveNoDec h a0 a1 a2 :=
  "(uint64_t)lean_array_uset_exclusive_no_dec((lean_object *)#2, (size_t)#3, (lean_object *)#4)"
c_fn usizeToNat h a0 := "(uint64_t)lean_usize_to_nat((size_t)#2)"
c_fn intAdd h a0 a1 := "(uint64_t)lean_int_add((lean_object *)#2, (lean_object *)#3)"
c_fn intSub h a0 a1 := "(uint64_t)lean_int_sub((lean_object *)#2, (lean_object *)#3)"
c_fn intMul h a0 a1 := "(uint64_t)lean_int_mul((lean_object *)#2, (lean_object *)#3)"
c_fn intDecLt h a0 a1 := "(uint64_t)lean_int_dec_lt((lean_object *)#2, (lean_object *)#3)"
c_fn byteArrayFGet h a0 a1 :=
  "(uint64_t)lean_byte_array_fget((lean_object *)#2, (lean_object *)#3)"
c_fn byteArrayUGet h a0 a1 := "(uint64_t)lean_byte_array_uget((lean_object *)#2, (size_t)#3)"
c_fn stringGetFast h a0 a1 :=
  "(uint64_t)lean_string_utf8_get_fast((lean_object *)#2, (lean_object *)#3)"
c_fn stringNextFast h a0 a1 :=
  "(uint64_t)lean_string_utf8_next_fast((lean_object *)#2, (lean_object *)#3)"

/-- `base` is the frame of the current entry from C, where the return records end. -/
structure Regs where
  stack : Stack
  heap : Heap
  ip : UInt64
  kp : UInt64
  base : UInt64

@[inline] def Regs.opnd (s : Regs) (i : Nat) : UInt64 := code32 (s.ip + 4 * (1 + i.toUInt64))
@[inline] def Regs.withStack (s : Regs) (stack : Stack) : Regs := { s with stack }
@[inline] def Regs.withHeap (s : Regs) (heap : Heap) : Regs := { s with heap }
@[inline] def Regs.withObj (s : Regs) (r : Res Obj) : Regs × UInt64 := (s.withHeap r.heap, r.val.bits)
/-- `r` and the state after the operation on the heap that returned it -/
@[inline] def Regs.withResult (s : Regs) (r : UInt64) : Regs × UInt64 :=
  (s.withHeap (after s.heap r), r)
/-- continues with the first instruction of `rt` on `stack` -/
@[inline] def Regs.enter (s : Regs) (stack : Stack) (rt : UInt64) : Regs :=
  { s with stack, ip := rtCode rt, kp := rtConsts rt }
/-- the constant `i` of the current function; the constant 0 is the size of its frame -/
@[inline] def Regs.const (s : Regs) (i : UInt64) : UInt64 := s.heap.ld64 (s.kp + 8 * i)
/-- the end of the current frame, where the frame of a callee starts -/
@[inline] def Regs.frameEnd (s : Regs) : UInt64 := s.stack.fp + s.const 0
/-- stores the end of the current frame in the stack header, before an operation on the heap that can
run other code of the interpreter -/
@[inline] def Regs.sync (s : Regs) : Regs :=
  let stack := s.stack.st64 (header s.stack) s.frameEnd
  { s with stack, heap := after s.heap stack.fp }
/-- the heap after `decRef s o` -/
@[inline] def Regs.decRef (s : Regs) (o : UInt64) : Heap :=
  (if mayFree s.heap o then s.sync.heap else s.heap).decRef ⟨o⟩
/-- Enters `rt` on the frame at `s.frameEnd`. The return record returns to the instruction after the
current one, which has `n` operands, and its result goes to operand 0. -/
@[inline] def Regs.call (s : Regs) (rt : UInt64) (n : Nat) : Regs :=
  let cfp := s.frameEnd
  let fp := s.stack.fp
  let r := cfp - record
  let stack := checkStack s.stack cfp
  let stack := stack.st64 r fp
  let stack := stack.st64 (r + 8) s.kp
  let stack := stack.st64 (r + 16) (s.ip + 4 * (1 + n.toUInt64))
  let stack := stack.st64 (r + 24) (fp + s.opnd 0)
  s.enter (moveTo stack cfp) rt

/--
The `bc_rt` of the closure `f` that `papply_m` applies if the op can enter its bytecode, else `0`. The
op can enter it if `f` is a closure of a bytecode function for the current environment and options
(words 4 and 5 of the stack header), misses `m` arguments and has an arity of at most 16. The
fixed arguments of `f` are `[index, decl, env, opts, args...]`, see `bc_call_closure`.
-/
@[inline] def papplyRt (s : Stack) (h : Heap) (f m : UInt64) : UInt64 :=
  if isScalar f then 0 else
    let ar := closureArity h f
    let xs := closureArgs h f
    if ar != closureNumFixed h f + m || ar > 16 || closureFun h f != cstub ar ||
        h.ld64 (xs + 16) != headerWord s 4 || h.ld64 (xs + 24) != headerWord s 5 then 0
    else
      let rt := rtOf (h.ld64 xs >>> 1)
      if h.ld64 (xs + 8) == h.ld64 (rt + rtDeclOff) then rt else 0

/-- `papply_m A B X0 …` for a closure `f` in the slot `B` with `papplyRt ≠ 0`. The callee gets the
arguments of `f` and `X0 …`. The closure is consumed as by `lean_apply_m`. No `dec` frees an object: the
environment and the options of the interpreter are those of `f`, and the environment refers to the
declaration. -/
@[inline] def Regs.applyFast (s : Regs) (m : Arity) : Regs :=
  let h := s.heap
  let f := s.stack.slot (s.opnd 1)
  let xs := closureArgs h f
  let rt := rtOf (h.ld64 xs >>> 1)
  let cfp := s.frameEnd
  let n := closureNumFixed h f - closureFixed
  let args := xs + 8 * closureFixed
  let stack := copyWords s.stack cfp args n
  let stack := foldN m (a := stack) fun i stack =>
    stack.st64 (cfp + 8 * (n + i.toUInt64)) (stack.slot (s.opnd (2 + i)))
  let h := after h stack.fp
  let h := if h.isExclusive ⟨f⟩ then
      let h := h.dec ⟨h.ld64 (xs + 8)⟩
      let h := h.dec ⟨h.ld64 (xs + 16)⟩
      freeObject (h.dec ⟨h.ld64 (xs + 24)⟩) f
    else (incWords h args n).decRef ⟨f⟩
  Regs.call { s with stack, heap := h } rt (2 + m.toNat)

@[inline] instance : Machine Regs where
  op s := readOp s.ip
  opnd := Regs.opnd
  next s n := { s with ip := s.ip + 4 * (1 + n.toUInt64) }
  jump s i := { s with ip := jumpAt (s.ip + 4 * (1 + i.toUInt64)) }
  slot s off := s.stack.slot off
  setSlot s off v := s.withStack (s.stack.setSlot off v)
  moveSlots s m := s.withStack (moves s.stack s.ip m.toUInt64)
  const := Regs.const
  load s w o off := (s.heap.load w ⟨o⟩ off).bits
  store s w o off v := s.withHeap (s.heap.store w ⟨o⟩ off ⟨v⟩)
  inc s o m := s.withHeap (s.heap.inc ⟨o⟩ m)
  incRef s o m := s.withHeap (s.heap.incRef ⟨o⟩ m)
  dec s o := s.withHeap (if isScalar o then s.heap else s.decRef o)
  decRef s o := s.withHeap (s.decRef o)
  del s o := s.withHeap (s.heap.del ⟨o⟩)
  isExclusive s o := s.heap.isExclusive ⟨o⟩
  tag s o := s.heap.tag ⟨o⟩
  setTag s o t := s.withHeap (s.heap.setTag ⟨o⟩ t)
  allocCtor s t m sz := s.withObj (s.heap.allocCtor t m sz)
  releaseFields s o m := let s := s.sync; s.withHeap (s.heap.releaseFields ⟨o⟩ m)
  allocClosure s f ar m := s.withObj (s.heap.allocClosure f ar m)
  setCtx s o i :=
    s.withHeap (Raw.setCtx s.heap o i (s.heap.ld64 (rtOf (i >>> 1) + rtDeclOff)) (header s.stack))
  boxFloat s v single := s.withObj (if single then s.heap.boxFloat32 ⟨v⟩ else s.heap.boxFloat ⟨v⟩)
  unboxFloat s o single :=
    (if single then s.heap.unboxFloat32 ⟨o⟩ else s.heap.unboxFloat ⟨o⟩).bits
  applyN s f m off := let s := s.sync; s.withResult (Raw.applyN s.stack s.heap f m off)
  apply s f m x :=
    let s := s.sync
    s.withResult <| match m with
      | .a1 => apply1 s.heap f (x 0) | .a2 => apply2 s.heap f (x 0) (x 1)
      | .a3 => apply3 s.heap f (x 0) (x 1) (x 2) | _ => apply4 s.heap f (x 0) (x 1) (x 2) (x 3)
  canApplyFast s m := papplyRt s.stack s.heap (s.stack.slot (s.opnd 1)) m.toNat.toUInt64 != 0
  applyFast := Regs.applyFast
  siteCall s c := let s := s.sync; s.withResult (Raw.siteCall s.stack s.heap c)
  ncall s f m w x :=
    let s := s.sync
    let w := match w with
      | .b8 => 8 | .b4 => 4 | .b2 => 2 | .b1 => 1
    s.withResult <| match m with
      | .a0 => ncall0 s.heap w f
      | .a1 => ncall1 s.heap w f (x 0)
      | .a2 => ncall2 s.heap w f (x 0) (x 1)
      | .a3 => ncall3 s.heap w f (x 0) (x 1) (x 2)
      | .a4 => ncall4 s.heap w f (x 0) (x 1) (x 2) (x 3)
      | .a5 => ncall5 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4)
      | .a6 => ncall6 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      | .a7 => ncall7 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
      | .a8 => ncall8 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
      | .a9 => ncall9 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
      | .a10 => ncall10 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
      | .a11 => ncall11 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)
      | .a12 => ncall12 s.heap w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)
        (x 11)
  isConstLoaded s i :=
    i < headerWord s.stack 3 && s.heap.ld64 (headerWord s.stack 1 + 16 * i) == headerWord s.stack 6
  loadedConst s i := s.heap.ld64 (headerWord s.stack 1 + 16 * i + 8)
  loadConst s c := let s := s.sync; s.withResult (Raw.loadConst s.heap c)
  setArg s i v := s.withStack (s.stack.st64 (s.frameEnd + 8 * i.toUInt64) v)
  setArgs s off m := s.withStack (copyWords s.stack s.frameEnd (s.stack.fp + off) m)
  pushCall s fn n := s.call (rtOf fn) n
  tailCall s fn := s.enter s.stack (rtOf fn)
  isBase s := s.stack.fp == s.base
  popCall s v :=
    let r := s.stack.fp - record
    let stack := s.stack.st64 (s.stack.ld64 (r + 24)) v
    { s with
      stack := moveTo stack (stack.ld64 r), ip := stack.ld64 (r + 16), kp := stack.ld64 (r + 8) }
  link s := let rt := s.ip - rtLinkOff; s.enter (Raw.link s.stack rt) rt
  checkMemory s := s.withHeap (Raw.checkMemory s.heap)
  unreachable s := s.withResult (Raw.unreachable s.heap)
  prim s p x :=
    let u8 i := (x i).toUInt8
    let u32 i := (x i).toUInt32
    let f i := Float.ofBits (x i)
    let h := s.heap
    -- the heap for functions that can run other code: they release an object or panic
    let synced (_ : Unit) := s.sync.heap
    s.withResult <| match p with
      | .natAdd => Raw.natAdd h (x 0) (x 1) | .natSub => Raw.natSub h (x 0) (x 1)
      | .natDecEq => Raw.natDecEq h (x 0) (x 1) | .natDecLt => Raw.natDecLt h (x 0) (x 1)
      | .natDecLe => Raw.natDecLe h (x 0) (x 1) | .uint32Add => (u32 0 + u32 1).toUInt64
      | .uint32Sub => (u32 0 - u32 1).toUInt64 | .uint32DecEq => Bool.toUInt64 (u32 0 == u32 1)
      | .uint32DecLt => Bool.toUInt64 (u32 0 < u32 1) | .uint32ToNat => Raw.uint32ToNat h (x 0)
      | .uint64DecEq => Bool.toUInt64 (x 0 == x 1) | .uint64DecLt => Bool.toUInt64 (x 0 < x 1)
      | .unboxUInt64 => Raw.unboxUInt64 h (x 0) | .boxUInt64 => Raw.boxUInt64 h (x 0)
      | .arrayGetSize => Raw.arrayGetSize h (x 0)
      | .arrayGetBorrowed =>
        let h := if inBounds h (x 1) (x 2) then h else synced ()
        Raw.arrayGetBorrowed h (x 0) (x 1) (x 2)
      | .arrayFGetBorrowed => Raw.arrayFGetBorrowed h (x 0) (x 1)
      | .stringLength => Raw.stringLength h (x 0) | .natMul => Raw.natMul h (x 0) (x 1)
      | .natMod => Raw.natMod h (x 0) (x 1) | .intDecEq => Raw.intDecEq h (x 0) (x 1)
      | .uint32Mul => (u32 0 * u32 1).toUInt64 | .uint32ShiftRight => (u32 0 >>> u32 1).toUInt64
      | .uint32DecLe => Bool.toUInt64 (u32 0 ≤ u32 1)
      | .uint64Add => x 0 + x 1 | .uint64Mul => x 0 * x 1
      | .uint64Xor => x 0 ^^^ x 1 | .uint64ShiftRight => x 0 >>> x 1
      | .uint64ToUSize => x 0 | .usizeOfNat => Raw.usizeOfNat h (x 0)
      | .arrayUGetBorrowed => Raw.arrayUGetBorrowed h (x 0) (x 1)
      | .arrayUSet => Raw.arrayUSet (synced ()) (x 0) (x 1) (x 2)
      | .arraySet => Raw.arraySet (synced ()) (x 0) (x 1) (x 2)
      | .arraySwap => Raw.arraySwap (synced ()) (x 0) (x 1) (x 2)
      | .uint64Sub => x 0 - x 1 | .uint64LAnd => x 0 &&& x 1 | .uint64LOr => x 0 ||| x 1
      | .uint64ShiftLeft => x 0 <<< x 1 | .uint64DecLe => Bool.toUInt64 (x 0 ≤ x 1)
      | .uint64MixHash => mixHash (x 0) (x 1) | .uint32LAnd => (u32 0 &&& u32 1).toUInt64
      | .uint32LOr => (u32 0 ||| u32 1).toUInt64 | .uint32Xor => (u32 0 ^^^ u32 1).toUInt64
      | .uint32ShiftLeft => (u32 0 <<< u32 1).toUInt64 | .uint8DecEq => Bool.toUInt64 (u8 0 == u8 1)
      | .uint8DecLt => Bool.toUInt64 (u8 0 < u8 1) | .uint8DecLe => Bool.toUInt64 (u8 0 ≤ u8 1)
      | .floatAdd => (f 0 + f 1).toBits | .floatSub => (f 0 - f 1).toBits
      | .floatMul => (f 0 * f 1).toBits | .floatDiv => (f 0 / f 1).toBits
      | .floatDecLt => Bool.toUInt64 (f 0 < f 1) | .floatDecLe => Bool.toUInt64 (f 0 ≤ f 1)
      | .arrayFGet => Raw.arrayFGet h (x 0) (x 1) | .arrayUGet => Raw.arrayUGet h (x 0) (x 1)
      | .arrayFSet => Raw.arrayFSet (synced ()) (x 0) (x 1) (x 2)
      | .usizeToNat => Raw.usizeToNat h (x 0) | .intAdd => Raw.intAdd h (x 0) (x 1)
      | .intSub => Raw.intSub h (x 0) (x 1) | .intMul => Raw.intMul h (x 0) (x 1)
      | .intDecLt => Raw.intDecLt h (x 0) (x 1)
      | .byteArrayFGet => Raw.byteArrayFGet h (x 0) (x 1)
      | .byteArrayUGet => Raw.byteArrayUGet h (x 0) (x 1)
      | .stringGetFast => Raw.stringGetFast h (x 0) (x 1)
      | .stringNextFast => Raw.stringNextFast h (x 0) (x 1) | .uint8Add => (u8 0 + u8 1).toUInt64
      | .uint8Sub => (u8 0 - u8 1).toUInt64
      | .arrayEnsureExclusive => Raw.arrayEnsureExclusive (synced ()) (x 0)
      | .arrayFSetExclusiveNoDec => Raw.arrayFSetExclusiveNoDec h (x 0) (x 1) (x 2)
      | .arrayUSetExclusiveNoDec => Raw.arrayUSetExclusiveNoDec h (x 0) (x 1) (x 2)

@[export lean_bc_run]
partial def run (stack : Stack) (heap : Heap) (ip kp base : UInt64) : Res UInt64 :=
  step (σ := Regs) ⟨stack, heap, ip, kp, base⟩ (fun s => run s.stack s.heap s.ip s.kp s.base)
    fun (s, v) => ⟨v, s.heap⟩

/-- a call from C of the function of `rt` on the frame of `s` -/
@[export lean_bc_enter]
def enterFromC (s : Stack) (h : Heap) (rt : UInt64) : Res UInt64 :=
  let s := checkStack s s.fp
  run s (checkNativeStack h (headerWord s 2)) (rtCode rt) (rtConsts rt) s.fp

end Raw

end Lean.Compiler.Bytecode.Loop
