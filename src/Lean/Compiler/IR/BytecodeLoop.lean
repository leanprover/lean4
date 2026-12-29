/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Init.Data.UInt.Basic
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

namespace Lean.IR.BytecodeLoop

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
  | uint64ShiftRight | uint64ToUSize | usizeAdd | usizeSub | usizeLAnd | usizeDecLt | usizeOfNat
  | arrayUGetBorrowed | arrayUSet | arraySet | arraySwap | usizeMul | usizeLOr | usizeXor
  | usizeShiftLeft | usizeShiftRight | usizeDecEq | usizeDecLe | uint64Sub | uint64LAnd | uint64LOr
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
  | uint64ToUSize | usizeAdd | usizeSub | usizeLAnd | usizeDecLt | usizeOfNat | arrayUGetBorrowed
  | arrayUSet | arraySet | arraySwap | usizeMul | usizeLOr | usizeXor | usizeShiftLeft
  | usizeShiftRight | usizeDecEq | usizeDecLe | uint64Sub | uint64LAnd | uint64LOr | uint64ShiftLeft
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

/-- the width of a scalar in bytes -/
inductive Width where
  | b1 | b2 | b4 | b8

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
  unreachable : σ → UInt64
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
@[macro_inline] def box (v : UInt64) : UInt64 := (v <<< 1) ||| 1
@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1
@[macro_inline] def branch (s : σ) (c : Bool) (k : σ → α) : α :=
  let s := s; if c then k (jump s 2) else k (next s 3)

@[macro_inline] def ret (s : σ) (v : UInt64) (k : σ → α) (done : UInt64 → α) : α :=
  let s := s; let v := v
  if isBase s then done v else k (popCall s v)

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

/-- the object of `reusem A B C D X0 …`: the object `B`, or a new one if `B` is a scalar -/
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

/-- one instruction: `k` of the next state, or `done` of the value that the bytecode returns to C -/
@[macro_inline] def step (s : σ) (k : σ → α) (done : UInt64 → α) : α :=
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
    else k <| put (decRef s o) 3 (box 0)
  | .inc => k <| next (inc s (slotOf s 0) 1) 1
  | .inc_n => k <| next (inc s (slotOf s 0) (opnd s 1)) 2
  | .inc_ref => k <| next (incRef s (slotOf s 0) 1) 1
  | .inc_ref_n => k <| next (incRef s (slotOf s 0) (opnd s 1)) 2
  | .dec => k <| next (dec s (slotOf s 0)) 1
  | .dec_ref => k <| next (decRef s (slotOf s 0)) 1
  | .del => k <| next (del s (slotOf s 0)) 1
  | .is_shared => k <| put s 2 (Bool.toUInt64 !(isExclusive s (slotOf s 1)))
  | .box => k <| put s 2 (box (slotOf s 1))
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
  | .uint64ToUSize => k <| primOp s .uint64ToUSize | .usizeAdd => k <| primOp s .usizeAdd
  | .usizeSub => k <| primOp s .usizeSub | .usizeLAnd => k <| primOp s .usizeLAnd
  | .usizeDecLt => k <| primOp s .usizeDecLt | .usizeOfNat => k <| primOp s .usizeOfNat
  | .arrayUGetBorrowed => k <| primOp s .arrayUGetBorrowed | .arrayUSet => k <| primOp s .arrayUSet
  | .arraySet => k <| primOp s .arraySet | .arraySwap => k <| primOp s .arraySwap
  | .usizeMul => k <| primOp s .usizeMul | .usizeLOr => k <| primOp s .usizeLOr
  | .usizeXor => k <| primOp s .usizeXor | .usizeShiftLeft => k <| primOp s .usizeShiftLeft
  | .usizeShiftRight => k <| primOp s .usizeShiftRight | .usizeDecEq => k <| primOp s .usizeDecEq
  | .usizeDecLe => k <| primOp s .usizeDecLe | .uint64Sub => k <| primOp s .uint64Sub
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

/-- a frame that starts in the last `stackHeadroom` bytes of its value stack overflows the stack -/
public abbrev stackHeadroom : UInt64 := 0x1000000
/-- the largest frame -/
public abbrev maxFrame : UInt64 := 0x700000
/-- the largest number of variables of a function -/
public abbrev maxVars : Nat := (maxFrame / 8).toNat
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
  headroom == stackHeadroom && rt == 1 <<< rtLogSize && consts == rtConstsOff &&
    link == rtLinkOff && decl == rtDeclOff && fixed == closureFixed &&
    2 * maxFrame ≤ headroom - guard

/-! The machine of raw memory. A state holds the frame, the current instruction and constant pool,
and the frame that the current entry from C started with; the memory is implicit. The frame pointer
`fp` orders the effects: an effect takes `fp` and returns `fp` or a result, see `Regs.withResult`, and
each load from a slot or an object takes `fp`. -/

namespace Raw

/-- `c_fn f a b := "code"` declares `f (a b : UInt64) : UInt64` as the inline C expression `code` -/
local macro doc:(docComment)? "c_fn " f:ident as:ident* " := " code:str : command =>
  `($[$doc]? @[extern $(mkIdent `c):ident inline $code] opaque $f ($as* : UInt64) : UInt64)

@[extern c inline "*(uint16_t *)(#1)"] opaque readOp (ip : UInt64) : Op
c_fn code32 a := "(uint64_t)*(uint32_t *)(#1)"
c_fn jumpAt a := "(uint64_t)((char *)(#1) + 4 * (ptrdiff_t)*(int32_t *)(#1))"
c_fn ld64 fp a := "*(uint64_t *)(#2)"
c_fn ld32 fp a := "(uint64_t)*(uint32_t *)(#2)"
c_fn ld16 fp a := "(uint64_t)*(uint16_t *)(#2)"
c_fn ld8 fp a := "(uint64_t)*(uint8_t *)(#2)"
c_fn st64 fp a v := "(*(uint64_t *)(#2) = #3, #1)"
c_fn st32 fp a v := "(*(uint32_t *)(#2) = (uint32_t)#3, #1)"
c_fn st16 fp a v := "(*(uint16_t *)(#2) = (uint16_t)#3, #1)"
c_fn st8 fp a v := "(*(uint8_t *)(#2) = (uint8_t)#3, #1)"
/-- `x`, after the effects that returned `fp` -/
c_fn after fp x := "((void)#1, #2)"
c_fn moves fp ip m :=
  "({ uint64_t * f_ = (uint64_t *)#1; const uint32_t * o_ = (const uint32_t *)(#2 + 4); \
    uint64_t v_[8]; \
    for (unsigned i_ = 0; i_ < #3; i_++) v_[i_] = *(uint64_t *)((char *)f_ + o_[#3 + i_]); \
    for (unsigned i_ = 0; i_ < #3; i_++) *(uint64_t *)((char *)f_ + o_[i_]) = v_[i_]; #1; })"
c_fn incN fp o m := "(lean_inc_n((lean_object *)#2, #3), #1)"
c_fn incRefN fp o m := "(lean_inc_ref_n((lean_object *)#2, #3), #1)"
c_fn dec fp o := "(lean_dec((lean_object *)#2), #1)"
c_fn decRef fp o := "(lean_dec_ref((lean_object *)#2), #1)"
c_fn del fp o := "(lean_del_object((lean_object *)#2), #1)"
/-- whether `decRef` can free `o` -/
@[extern c inline "lean_internal_get_rc((lean_object *)#2) <= 1"] opaque mayFree (fp o : UInt64) : Bool
@[extern c inline "lean_is_exclusive((lean_object *)#2)"] opaque isExclusive (fp o : UInt64) : Bool
c_fn objTag fp o := "(uint64_t)lean_obj_tag((lean_object *)#2)"
c_fn setTag fp o t := "(lean_ctor_set_tag((lean_object *)#2, (uint8_t)#3), #1)"
c_fn allocCtor fp tag m sz := "(uint64_t)lean_alloc_ctor(#2, #3, #4)"
c_fn releaseFields fp o m :=
  "({ for (unsigned i_ = 0; i_ < #3; i_++) lean_ctor_release((lean_object *)#2, i_); #1; })"
c_fn allocClosure fp f ar m := "(uint64_t)lean_alloc_closure((void *)#2, #3, #4)"
/-- stores `i`, `decl` and the words 4 and 5 of the value stack header `h` as the fixed arguments of `o` -/
c_fn setCtx fp o i decl h :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#2); \
    uint64_t * h_ = (uint64_t *)#5; \
    lean_inc((lean_object *)#4); lean_inc((lean_object *)h_[4]); lean_inc((lean_object *)h_[5]); \
    x_[0] = (lean_object *)#3; x_[1] = (lean_object *)#4; \
    x_[2] = (lean_object *)h_[4]; x_[3] = (lean_object *)h_[5]; #1; })"
c_fn boxF64 fp v := "({ double d_; __builtin_memcpy(&d_, &#2, 8); (uint64_t)lean_box_float(d_); })"
c_fn boxF32 fp v :=
  "({ float f_; uint32_t u_ = (uint32_t)#2; __builtin_memcpy(&f_, &u_, 4); \
    (uint64_t)lean_box_float32(f_); })"
c_fn unboxF64 fp o :=
  "({ double d_ = lean_unbox_float((lean_object *)#2); uint64_t v_; \
    __builtin_memcpy(&v_, &d_, 8); v_; })"
c_fn unboxF32 fp o :=
  "({ float f_ = lean_unbox_float32((lean_object *)#2); uint32_t u_; \
    __builtin_memcpy(&u_, &f_, 4); (uint64_t)u_; })"
c_fn applyN fp f m off := "(uint64_t)lean_apply_n((lean_object *)#2, #3, (lean_object **)(#1 + #4))"
c_fn apply1 fp f a0 := "(uint64_t)lean_apply_1((lean_object *)#2, (lean_object *)#3)"
c_fn apply2 fp f a0 a1 :=
  "(uint64_t)lean_apply_2((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn apply3 fp f a0 a1 a2 :=
  "(uint64_t)lean_apply_3((lean_object *)#2, (lean_object *)#3, (lean_object *)#4, \
    (lean_object *)#5)"
c_fn apply4 fp f a0 a1 a2 a3 :=
  "(uint64_t)lean_apply_4((lean_object *)#2, (lean_object *)#3, (lean_object *)#4, \
    (lean_object *)#5, (lean_object *)#6)"
c_fn closureArity fp f := "(uint64_t)lean_closure_arity((lean_object *)#2)"
c_fn closureNumFixed fp f := "(uint64_t)lean_closure_num_fixed((lean_object *)#2)"
c_fn closureFun fp f := "(uint64_t)lean_closure_fun((lean_object *)#2)"
c_fn closureArgs fp f := "(uint64_t)lean_closure_arg_cptr((lean_object *)#2)"
/-- the entry `arity ≤ 16` of `bc_cstub_table` -/
c_fn cstub arity := "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"
c_fn freeObject fp o := "(lean_free_object((lean_object *)#2), #1)"
/-- copies the `n` words at `src` to `dst` -/
c_fn copyWords fp dst src n := "(__builtin_memcpy((void *)#2, (void *)#3, 8 * #4), #1)"
/-- increments the reference counts of the `n` objects at `a` -/
c_fn incWords fp a n :=
  "({ for (size_t i_ = 0; i_ < #3; i_++) lean_inc(((lean_object **)#2)[i_]); #1; })"
c_fn siteCall fp c :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); bc_site_call((void *)#2, (uint64_t *)#1); })"
c_fn loadConst fp c := "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#2); })"
/--
`c_ncall m` declares `ncallm fp w f a0 a1 …`, the call of the native function `f` with `m` objects. The
result is an integer of `w` bytes or, for `w = 8`, an object. Integer arguments must be zero-extended
to 64 bits. As an example, the code of `ncall2` for `w = 1` is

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
  let as := #[mkIdent `fp, mkIdent `w, mkIdent `f] ++ as
  let code := Syntax.mkStrLit code
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(@[extern $(mkIdent `c):ident inline $code] opaque $f ($as* : UInt64) : UInt64)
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
c_fn link fp rt :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); #1; })"
c_fn checkMemory fp := "({ extern void bc_check_memory(void); bc_check_memory(); #1; })"
/-- the size of a value stack minus 1; the stack is aligned to its size -/
c_fn stackMask fp := "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"
/-- the header of the value stack of `fp` -/
@[inline] def header (fp : UInt64) : UInt64 := fp &&& ~~~stackMask fp
/-- throws a stack space exception if the offset `cfp &&& mask` is greater than `mask - headroom` -/
c_fn checkStackAt fp cfp mask headroom :=
  "({ if (__builtin_expect((#2 & #3) > #3 - #4, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } #1; })"
/-- throws a stack space exception if a frame at `cfp` overflows the value stack -/
@[inline] def checkStack (fp cfp : UInt64) : UInt64 := checkStackAt fp cfp (stackMask fp) stackHeadroom
/-- throws a stack space exception if the native stack pointer is below `limit` -/
c_fn checkNativeStack fp limit :=
  "({ if (__builtin_expect((uint64_t)__builtin_frame_address(0) < #2, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } #1; })"
c_fn unreachable fp :=
  "({ extern void bc_unreachable(void) __attribute__((noreturn)); bc_unreachable(); (uint64_t)0; })"
/-- the address `bc_rt_table + off` -/
c_fn rtTableAt off := "({ extern char * bc_rt_table; (uint64_t)(bc_rt_table + #1); })"
c_fn ldAcquire a := "__atomic_load_n((uint64_t *)(#1), __ATOMIC_ACQUIRE)"
@[inline] def rtOf (i : UInt64) : UInt64 := rtTableAt (i <<< rtLogSize)
@[inline] def rtCode (rt : UInt64) : UInt64 := ldAcquire rt
@[inline] def rtConsts (rt : UInt64) : UInt64 := ldAcquire (rt + rtConstsOff)

c_fn natAdd fp a0 a1 := "(uint64_t)lean_nat_add((lean_object *)#2, (lean_object *)#3)"
c_fn natSub fp a0 a1 := "(uint64_t)lean_nat_sub((lean_object *)#2, (lean_object *)#3)"
c_fn natDecEq fp a0 a1 := "(uint64_t)lean_nat_dec_eq((lean_object *)#2, (lean_object *)#3)"
c_fn natDecLt fp a0 a1 := "(uint64_t)lean_nat_dec_lt((lean_object *)#2, (lean_object *)#3)"
c_fn natDecLe fp a0 a1 := "(uint64_t)lean_nat_dec_le((lean_object *)#2, (lean_object *)#3)"
c_fn uint32ToNat fp a0 := "(uint64_t)lean_uint32_to_nat((uint32_t)#2)"
c_fn unboxUInt64 fp a0 := "(uint64_t)lean_unbox_uint64((lean_object *)#2)"
c_fn boxUInt64 fp a0 := "(uint64_t)lean_box_uint64(#2)"
c_fn arrayGetSize fp a0 := "(uint64_t)lean_array_get_size((lean_object *)#2)"
/-- whether the natural number `i` is an index of the array `a` -/
@[extern c inline "lean_is_scalar((lean_object *)#3) && \
  lean_unbox((lean_object *)#3) < lean_array_size((lean_object *)#2)"]
opaque inBounds (fp a i : UInt64) : Bool
c_fn arrayGetBorrowed fp a0 a1 a2 :=
  "(uint64_t)lean_array_get_borrowed((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayFGetBorrowed fp a0 a1 :=
  "(uint64_t)lean_array_fget_borrowed((lean_object *)#2, (lean_object *)#3)"
c_fn stringLength fp a0 := "(uint64_t)lean_string_length((lean_object *)#2)"
c_fn natMul fp a0 a1 := "(uint64_t)lean_nat_mul((lean_object *)#2, (lean_object *)#3)"
c_fn natMod fp a0 a1 := "(uint64_t)lean_nat_mod((lean_object *)#2, (lean_object *)#3)"
c_fn intDecEq fp a0 a1 := "(uint64_t)lean_int_dec_eq((lean_object *)#2, (lean_object *)#3)"
c_fn usizeOfNat fp a0 := "(uint64_t)lean_usize_of_nat((lean_object *)#2)"
c_fn arrayUGetBorrowed fp a0 a1 :=
  "(uint64_t)lean_array_uget_borrowed((lean_object *)#2, (size_t)#3)"
c_fn arrayUSet fp a0 a1 a2 :=
  "(uint64_t)lean_array_uset((lean_object *)#2, (size_t)#3, (lean_object *)#4)"
c_fn arraySet fp a0 a1 a2 :=
  "(uint64_t)lean_array_set((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arraySwap fp a0 a1 a2 :=
  "(uint64_t)lean_array_swap((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayFGet fp a0 a1 := "(uint64_t)lean_array_fget((lean_object *)#2, (lean_object *)#3)"
c_fn arrayUGet fp a0 a1 := "(uint64_t)lean_array_uget((lean_object *)#2, (size_t)#3)"
c_fn arrayFSet fp a0 a1 a2 :=
  "(uint64_t)lean_array_fset((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"
c_fn arrayEnsureExclusive fp a0 := "(uint64_t)lean_ensure_exclusive_array((lean_object *)#2)"
c_fn arrayFSetExclusiveNoDec fp a0 a1 a2 :=
  "(uint64_t)lean_array_fset_exclusive_no_dec((lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4)"
c_fn arrayUSetExclusiveNoDec fp a0 a1 a2 :=
  "(uint64_t)lean_array_uset_exclusive_no_dec((lean_object *)#2, (size_t)#3, (lean_object *)#4)"
c_fn usizeToNat fp a0 := "(uint64_t)lean_usize_to_nat((size_t)#2)"
c_fn intAdd fp a0 a1 := "(uint64_t)lean_int_add((lean_object *)#2, (lean_object *)#3)"
c_fn intSub fp a0 a1 := "(uint64_t)lean_int_sub((lean_object *)#2, (lean_object *)#3)"
c_fn intMul fp a0 a1 := "(uint64_t)lean_int_mul((lean_object *)#2, (lean_object *)#3)"
c_fn intDecLt fp a0 a1 := "(uint64_t)lean_int_dec_lt((lean_object *)#2, (lean_object *)#3)"
c_fn byteArrayFGet fp a0 a1 :=
  "(uint64_t)lean_byte_array_fget((lean_object *)#2, (lean_object *)#3)"
c_fn byteArrayUGet fp a0 a1 := "(uint64_t)lean_byte_array_uget((lean_object *)#2, (size_t)#3)"
c_fn stringGetFast fp a0 a1 :=
  "(uint64_t)lean_string_utf8_get_fast((lean_object *)#2, (lean_object *)#3)"
c_fn stringNextFast fp a0 a1 :=
  "(uint64_t)lean_string_utf8_next_fast((lean_object *)#2, (lean_object *)#3)"

structure Regs where
  fp : UInt64
  ip : UInt64
  kp : UInt64
  base : UInt64

@[inline] def Regs.opnd (s : Regs) (i : Nat) : UInt64 := code32 (s.ip + 4 * (1 + i.toUInt64))
@[inline] def Regs.withFp (s : Regs) (fp : UInt64) : Regs := { s with fp }
/-- `r` and the state after the effect that returned it -/
@[inline] def Regs.withResult (s : Regs) (r : UInt64) : Regs × UInt64 :=
  (s.withFp (after r s.fp), r)
@[inline] def Regs.enter (s : Regs) (fp rt : UInt64) : Regs :=
  { s with fp, ip := rtCode rt, kp := rtConsts rt }
/-- the constant `i` of the current function; the constant 0 is the size of its frame -/
@[inline] def Regs.const (s : Regs) (i : UInt64) : UInt64 := ld64 s.fp (s.kp + 8 * i)
/-- the end of the current frame, where the frame of a callee starts -/
@[inline] def Regs.frameEnd (s : Regs) : UInt64 := s.fp + s.const 0
/-- stores the end of the current frame in the value stack header, before an effect that can run
other code of the interpreter -/
@[inline] def Regs.sync (s : Regs) : Regs := s.withFp (st64 s.fp (header s.fp) s.frameEnd)
/-- the frame pointer after `decRef s o` -/
@[inline] def Regs.decRef (s : Regs) (o : UInt64) : UInt64 :=
  Raw.decRef (if mayFree s.fp o then s.sync.fp else s.fp) o
/-- Enters `rt` on the frame at `s.frameEnd`. The return record returns to the instruction after the
current one, which has `n` operands, and its result goes to operand 0. -/
@[inline] def Regs.call (s : Regs) (rt : UInt64) (n : Nat) : Regs :=
  let cfp := s.frameEnd
  let fp := checkStack s.fp cfp
  let r := cfp - record
  let fp := st64 fp r fp
  let fp := st64 fp (r + 8) s.kp
  let fp := st64 fp (r + 16) (s.ip + 4 * (1 + n.toUInt64))
  let fp := st64 fp (r + 24) (fp + s.opnd 0)
  s.enter (after fp cfp) rt

/--
The `bc_rt` of the closure `f` that `papply_m` applies if the op can enter its bytecode, else `0`. The
op can enter it if `f` is a closure of a bytecode function for the current environment and options
(words 4 and 5 of the value stack header), misses `m` arguments and has an arity of at most 16. The
fixed arguments of `f` are `[index, decl, env, opts, args...]`, see `bc_call_closure`.
-/
@[inline] def papplyRt (fp f m : UInt64) : UInt64 :=
  if isScalar f then 0 else
    let ar := closureArity fp f
    let xs := closureArgs fp f
    let h := header fp
    if ar != closureNumFixed fp f + m || ar > 16 || closureFun fp f != cstub ar ||
        ld64 fp (xs + 16) != ld64 fp (h + 32) || ld64 fp (xs + 24) != ld64 fp (h + 40) then 0
    else
      let rt := rtOf (ld64 fp xs >>> 1)
      if ld64 fp (xs + 8) == ld64 fp (rt + rtDeclOff) then rt else 0

/-- `papply_m A B X0 …` for a closure `f = fp[B]` with `papplyRt ≠ 0`. The callee gets the arguments
of `f` and `X0 …`. The closure is consumed as by `lean_apply_m`. The interpreter also owns the
declaration, the environment and the options of `f`, and the callee owns its arguments, so that no
`dec` frees an object. -/
@[inline] def Regs.applyFast (s : Regs) (m : Arity) : Regs :=
  let f := ld64 s.fp (s.fp + s.opnd 1)
  let rt := papplyRt s.fp f m.toNat.toUInt64
  let cfp := s.frameEnd
  let xs := closureArgs s.fp f
  let n := closureNumFixed s.fp f - closureFixed
  let args := xs + 8 * closureFixed
  let fp := copyWords s.fp cfp args n
  let fp := foldN m (a := fp) fun i fp =>
    st64 fp (cfp + 8 * (n + i.toUInt64)) (ld64 fp (fp + s.opnd (2 + i)))
  let fp := if Raw.isExclusive fp f then
      let fp := Raw.dec fp (ld64 fp (xs + 8))
      let fp := Raw.dec fp (ld64 fp (xs + 16))
      freeObject (Raw.dec fp (ld64 fp (xs + 24))) f
    else Raw.decRef (incWords fp args n) f
  (s.withFp fp).call rt (2 + m.toNat)

@[inline] instance : Machine Regs where
  op s := readOp s.ip
  opnd := Regs.opnd
  next s n := { s with ip := s.ip + 4 * (1 + n.toUInt64) }
  jump s i := { s with ip := jumpAt (s.ip + 4 * (1 + i.toUInt64)) }
  slot s off := ld64 s.fp (s.fp + off)
  setSlot s off v := s.withFp (st64 s.fp (s.fp + off) v)
  moveSlots s m := s.withFp (moves s.fp s.ip m.toUInt64)
  const := Regs.const
  load s w o off :=
    match w with
    | .b8 => ld64 s.fp (o + off) | .b4 => ld32 s.fp (o + off)
    | .b2 => ld16 s.fp (o + off) | .b1 => ld8 s.fp (o + off)
  store s w o off v :=
    match w with
    | .b8 => s.withFp (st64 s.fp (o + off) v) | .b4 => s.withFp (st32 s.fp (o + off) v)
    | .b2 => s.withFp (st16 s.fp (o + off) v) | .b1 => s.withFp (st8 s.fp (o + off) v)
  inc s o m := s.withFp (incN s.fp o m)
  incRef s o m := s.withFp (incRefN s.fp o m)
  dec s o := s.withFp (if isScalar o then s.fp else s.decRef o)
  decRef s o := s.withFp (s.decRef o)
  del s o := s.withFp (Raw.del s.fp o)
  isExclusive s o := Raw.isExclusive s.fp o
  tag s o := objTag s.fp o
  setTag s o t := s.withFp (Raw.setTag s.fp o t)
  allocCtor s t m sz := s.withResult (Raw.allocCtor s.fp t m sz)
  releaseFields s o m := let s := s.sync; s.withFp (Raw.releaseFields s.fp o m)
  allocClosure s f ar m := s.withResult (Raw.allocClosure s.fp f ar m)
  setCtx s o i :=
    s.withFp (Raw.setCtx s.fp o i (ld64 s.fp (rtOf (i >>> 1) + rtDeclOff)) (header s.fp))
  boxFloat s v single :=
    s.withResult (if single then boxF32 s.fp v else boxF64 s.fp v)
  unboxFloat s o single := if single then unboxF32 s.fp o else unboxF64 s.fp o
  applyN s f m off := let s := s.sync; s.withResult (Raw.applyN s.fp f m off)
  apply s f m x :=
    let s := s.sync
    s.withResult <| match m with
      | .a1 => apply1 s.fp f (x 0) | .a2 => apply2 s.fp f (x 0) (x 1)
      | .a3 => apply3 s.fp f (x 0) (x 1) (x 2) | _ => apply4 s.fp f (x 0) (x 1) (x 2) (x 3)
  canApplyFast s m := papplyRt s.fp (ld64 s.fp (s.fp + s.opnd 1)) m.toNat.toUInt64 != 0
  applyFast := Regs.applyFast
  siteCall s c := let s := s.sync; s.withResult (Raw.siteCall s.fp c)
  ncall s f m w x :=
    let s := s.sync
    let w := match w with
      | .b8 => 8 | .b4 => 4 | .b2 => 2 | .b1 => 1
    s.withResult <| match m with
      | .a0 => ncall0 s.fp w f
      | .a1 => ncall1 s.fp w f (x 0)
      | .a2 => ncall2 s.fp w f (x 0) (x 1)
      | .a3 => ncall3 s.fp w f (x 0) (x 1) (x 2)
      | .a4 => ncall4 s.fp w f (x 0) (x 1) (x 2) (x 3)
      | .a5 => ncall5 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4)
      | .a6 => ncall6 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      | .a7 => ncall7 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
      | .a8 => ncall8 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
      | .a9 => ncall9 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
      | .a10 => ncall10 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
      | .a11 => ncall11 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)
      | .a12 => ncall12 s.fp w f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)
        (x 11)
  isConstLoaded s i :=
    let h := header s.fp
    i < ld64 s.fp (h + 24) && ld64 s.fp (ld64 s.fp (h + 8) + 16 * i) == ld64 s.fp (h + 48)
  loadedConst s i := ld64 s.fp (ld64 s.fp (header s.fp + 8) + 16 * i + 8)
  loadConst s c := let s := s.sync; s.withResult (Raw.loadConst s.fp c)
  setArg s i v := s.withFp (st64 s.fp (s.frameEnd + 8 * i.toUInt64) v)
  setArgs s off m := s.withFp (copyWords s.fp s.frameEnd (s.fp + off) m)
  pushCall s fn n := s.call (rtOf fn) n
  tailCall s fn := s.enter s.fp (rtOf fn)
  isBase s := s.fp == s.base
  popCall s v :=
    let r := s.fp - record
    let fp := st64 s.fp (ld64 s.fp (r + 24)) v
    { s with fp := after fp (ld64 fp r), ip := ld64 fp (r + 16), kp := ld64 fp (r + 8) }
  link s := let rt := s.ip - rtLinkOff; s.enter (Raw.link s.fp rt) rt
  checkMemory s := s.withFp (Raw.checkMemory s.fp)
  unreachable s := Raw.unreachable s.fp
  prim s p x :=
    let u8 i := (x i).toUInt8
    let u32 i := (x i).toUInt32
    let f i := Float.ofBits (x i)
    let usize i := (x i).toUSize
    -- the frame pointer for functions that can run other code: they release an object or panic
    let synced (_ : Unit) := s.sync.fp
    s.withResult <| match p with
      | .natAdd => Raw.natAdd s.fp (x 0) (x 1) | .natSub => Raw.natSub s.fp (x 0) (x 1)
      | .natDecEq => Raw.natDecEq s.fp (x 0) (x 1) | .natDecLt => Raw.natDecLt s.fp (x 0) (x 1)
      | .natDecLe => Raw.natDecLe s.fp (x 0) (x 1) | .uint32Add => (u32 0 + u32 1).toUInt64
      | .uint32Sub => (u32 0 - u32 1).toUInt64 | .uint32DecEq => Bool.toUInt64 (u32 0 == u32 1)
      | .uint32DecLt => Bool.toUInt64 (u32 0 < u32 1) | .uint32ToNat => Raw.uint32ToNat s.fp (x 0)
      | .uint64DecEq => Bool.toUInt64 (x 0 == x 1) | .uint64DecLt => Bool.toUInt64 (x 0 < x 1)
      | .unboxUInt64 => Raw.unboxUInt64 s.fp (x 0) | .boxUInt64 => Raw.boxUInt64 s.fp (x 0)
      | .arrayGetSize => Raw.arrayGetSize s.fp (x 0)
      | .arrayGetBorrowed =>
        let fp := if inBounds s.fp (x 1) (x 2) then s.fp else synced ()
        Raw.arrayGetBorrowed fp (x 0) (x 1) (x 2)
      | .arrayFGetBorrowed => Raw.arrayFGetBorrowed s.fp (x 0) (x 1)
      | .stringLength => Raw.stringLength s.fp (x 0) | .natMul => Raw.natMul s.fp (x 0) (x 1)
      | .natMod => Raw.natMod s.fp (x 0) (x 1) | .intDecEq => Raw.intDecEq s.fp (x 0) (x 1)
      | .uint32Mul => (u32 0 * u32 1).toUInt64 | .uint32ShiftRight => (u32 0 >>> u32 1).toUInt64
      | .uint32DecLe => Bool.toUInt64 (u32 0 ≤ u32 1)
      | .uint64Add => x 0 + x 1 | .uint64Mul => x 0 * x 1
      | .uint64Xor => x 0 ^^^ x 1 | .uint64ShiftRight => x 0 >>> x 1
      | .uint64ToUSize => (usize 0).toUInt64 | .usizeAdd => (usize 0 + usize 1).toUInt64
      | .usizeSub => (usize 0 - usize 1).toUInt64 | .usizeLAnd => (usize 0 &&& usize 1).toUInt64
      | .usizeDecLt => Bool.toUInt64 (usize 0 < usize 1) | .usizeOfNat => Raw.usizeOfNat s.fp (x 0)
      | .arrayUGetBorrowed => Raw.arrayUGetBorrowed s.fp (x 0) (x 1)
      | .arrayUSet => Raw.arrayUSet (synced ()) (x 0) (x 1) (x 2)
      | .arraySet => Raw.arraySet (synced ()) (x 0) (x 1) (x 2)
      | .arraySwap => Raw.arraySwap (synced ()) (x 0) (x 1) (x 2)
      | .usizeMul => (usize 0 * usize 1).toUInt64 | .usizeLOr => (usize 0 ||| usize 1).toUInt64
      | .usizeXor => (usize 0 ^^^ usize 1).toUInt64
      | .usizeShiftLeft => (usize 0 <<< usize 1).toUInt64
      | .usizeShiftRight => (usize 0 >>> usize 1).toUInt64
      | .usizeDecEq => Bool.toUInt64 (usize 0 == usize 1)
      | .usizeDecLe => Bool.toUInt64 (usize 0 ≤ usize 1)
      | .uint64Sub => x 0 - x 1 | .uint64LAnd => x 0 &&& x 1 | .uint64LOr => x 0 ||| x 1
      | .uint64ShiftLeft => x 0 <<< x 1 | .uint64DecLe => Bool.toUInt64 (x 0 ≤ x 1)
      | .uint64MixHash => mixHash (x 0) (x 1) | .uint32LAnd => (u32 0 &&& u32 1).toUInt64
      | .uint32LOr => (u32 0 ||| u32 1).toUInt64 | .uint32Xor => (u32 0 ^^^ u32 1).toUInt64
      | .uint32ShiftLeft => (u32 0 <<< u32 1).toUInt64 | .uint8DecEq => Bool.toUInt64 (u8 0 == u8 1)
      | .uint8DecLt => Bool.toUInt64 (u8 0 < u8 1) | .uint8DecLe => Bool.toUInt64 (u8 0 ≤ u8 1)
      | .floatAdd => (f 0 + f 1).toBits | .floatSub => (f 0 - f 1).toBits
      | .floatMul => (f 0 * f 1).toBits | .floatDiv => (f 0 / f 1).toBits
      | .floatDecLt => Bool.toUInt64 (f 0 < f 1) | .floatDecLe => Bool.toUInt64 (f 0 ≤ f 1)
      | .arrayFGet => Raw.arrayFGet s.fp (x 0) (x 1) | .arrayUGet => Raw.arrayUGet s.fp (x 0) (x 1)
      | .arrayFSet => Raw.arrayFSet (synced ()) (x 0) (x 1) (x 2)
      | .usizeToNat => Raw.usizeToNat s.fp (x 0) | .intAdd => Raw.intAdd s.fp (x 0) (x 1)
      | .intSub => Raw.intSub s.fp (x 0) (x 1) | .intMul => Raw.intMul s.fp (x 0) (x 1)
      | .intDecLt => Raw.intDecLt s.fp (x 0) (x 1)
      | .byteArrayFGet => Raw.byteArrayFGet s.fp (x 0) (x 1)
      | .byteArrayUGet => Raw.byteArrayUGet s.fp (x 0) (x 1)
      | .stringGetFast => Raw.stringGetFast s.fp (x 0) (x 1)
      | .stringNextFast => Raw.stringNextFast s.fp (x 0) (x 1) | .uint8Add => (u8 0 + u8 1).toUInt64
      | .uint8Sub => (u8 0 - u8 1).toUInt64
      | .arrayEnsureExclusive => Raw.arrayEnsureExclusive (synced ()) (x 0)
      | .arrayFSetExclusiveNoDec => Raw.arrayFSetExclusiveNoDec s.fp (x 0) (x 1) (x 2)
      | .arrayUSetExclusiveNoDec => Raw.arrayUSetExclusiveNoDec s.fp (x 0) (x 1) (x 2)

@[export lean_bc_run]
partial def run (fp ip kp base : UInt64) : UInt64 :=
  step (σ := Regs) ⟨fp, ip, kp, base⟩ (fun s => run s.fp s.ip s.kp s.base) id

/-- a call from C of the function of `rt` on the frame `fp` -/
@[export lean_bc_enter]
def enterFromC (fp rt : UInt64) : UInt64 :=
  let fp := checkStack fp fp
  let fp := checkNativeStack fp (ld64 fp (header fp + 16))
  run fp (rtCode rt) (rtConsts rt) fp

end Raw

end Lean.IR.BytecodeLoop
