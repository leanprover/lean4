/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Init.Data.UInt.Basic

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
The ops of the bytecode. The op `ext` runs a function of `lean.h` in C, see `lean_bc_ext`, and
the op `ext_f` runs the function `f` of `lean.h` of a `Prim`. `step` gives the operands of each op.
-/
public inductive Op where
  | mov | movi | movk | load64 | load32 | load16 | load8 | store64 | store32 | store16 | store8
  | proj_inc | alloc_ctor | set_tag | reset | inc | inc_n | inc_ref | inc_ref_n | dec | dec_ref
  | del | is_shared | is_tagged_ptr | box | unbox | jmp | br_eq | br_ne | br_tag_eq | br_tag_ne
  | br_scalar | ret | reti | unreachable | call | tailcall | pcall1 | pcall2 | pcall3 | pcall4
  | pcall5 | pcall6 | pcall7 | pcall8 | apply_n | papply_1 | papply_2 | papply_3 | papply_4
  | alloc_closure | set_ctx | ldconst | link | helper | jmp_mov1 | jmp_mov2 | jmp_mov3 | jmp_mov4
  | jmp_mov5 | jmp_mov6 | jmp_mov7 | jmp_mov8 | tailcall_mov1 | tailcall_mov2 | tailcall_mov3
  | tailcall_mov4 | tailcall_mov5 | tailcall_mov6 | tailcall_mov7 | tailcall_mov8 | ctor1 | ctor2
  | ctor3 | ctor4 | ctor5 | ctor6 | ctor7 | ctor8 | reuse1 | reuse2 | reuse3 | reuse4 | reuse5
  | reuse6 | reuse7 | reuse8 | box_float | unbox_float | box_float32 | unbox_float32 | ncall0_u64
  | ncall0_u32 | ncall0_u16 | ncall0_u8 | ncall1_u64 | ncall1_u32 | ncall1_u16 | ncall1_u8
  | ncall2_u64 | ncall2_u32 | ncall2_u16 | ncall2_u8 | ncall3_u64 | ncall3_u32 | ncall3_u16
  | ncall3_u8 | ncall4_u64 | ncall4_u32 | ncall4_u16 | ncall4_u8 | ncall5_u64 | ncall5_u32
  | ncall5_u16 | ncall5_u8 | ncall6_u64 | ncall6_u32 | ncall6_u16 | ncall6_u8 | ncall7_u64
  | ncall7_u32 | ncall7_u16 | ncall7_u8 | ncall8_u64 | ncall8_u32 | ncall8_u16 | ncall8_u8
  | ncall9_u64 | ncall9_u32 | ncall9_u16 | ncall9_u8 | ncall10_u64 | ncall10_u32 | ncall10_u16
  | ncall10_u8 | ncall11_u64 | ncall11_u32 | ncall11_u16 | ncall11_u8 | ncall12_u64 | ncall12_u32
  | ncall12_u16 | ncall12_u8 | ext | ext_lean_nat_add | ext_lean_nat_sub | ext_lean_nat_dec_eq
  | ext_lean_nat_dec_lt | ext_lean_nat_dec_le | ext_lean_uint32_add | ext_lean_uint32_sub
  | ext_lean_uint32_dec_eq | ext_lean_uint32_dec_lt | ext_lean_uint32_to_nat
  | ext_lean_uint64_dec_eq | ext_lean_uint64_dec_lt | ext_lean_unbox_uint64 | ext_lean_box_uint64
  | ext_lean_array_get_size | ext_lean_array_get_borrowed | ext_lean_array_fget_borrowed
  | ext_lean_string_length | ext_lean_nat_mul | ext_lean_nat_mod | ext_lean_int_dec_eq
  | ext_lean_uint32_mul | ext_lean_uint32_shift_right | ext_lean_uint32_dec_le | ext_lean_uint64_add
  | ext_lean_uint64_mul | ext_lean_uint64_xor | ext_lean_uint64_shift_right
  | ext_lean_uint64_to_usize | ext_lean_usize_add | ext_lean_usize_sub | ext_lean_usize_land
  | ext_lean_usize_dec_lt | ext_lean_usize_of_nat | ext_lean_array_uget_borrowed
  | ext_lean_array_uset | ext_lean_array_set | ext_lean_array_swap
  deriving Inhabited

/-- the functions of `lean.h` that `step` runs itself, see `Op` -/
public inductive Prim where
  | natAdd | natSub | natDecEq | natDecLt | natDecLe | uint32Add | uint32Sub | uint32DecEq
  | uint32DecLt | uint32ToNat | uint64DecEq | uint64DecLt | unboxUInt64 | boxUInt64 | arrayGetSize
  | arrayGetBorrowed | arrayFGetBorrowed | stringLength | natMul | natMod | intDecEq | uint32Mul
  | uint32ShiftRight | uint32DecLe | uint64Add | uint64Mul | uint64Xor | uint64ShiftRight
  | uint64ToUSize | usizeAdd | usizeSub | usizeLAnd | usizeDecLt | usizeOfNat | arrayUGetBorrowed
  | arrayUSet | arraySet | arraySwap

@[inline] public def Prim.arity : Prim → Nat
  | .uint32ToNat | .unboxUInt64 | .boxUInt64 | .arrayGetSize | .stringLength | .uint64ToUSize
  | .usizeOfNat => 1
  | .arrayGetBorrowed | .arrayUSet | .arraySet | .arraySwap => 3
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
call records of the bytecode calls since the last entry from C, and a heap of Lean objects. The
first transition from a state consumes it, and `n` is the number of operands of the current
instruction.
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
  /-- stores the environment and options of the interpreter in the closure `o` -/
  setCtx : σ → (o : UInt64) → σ
  boxFloat : σ → (bits : UInt64) → (single : Bool) → σ × UInt64
  unboxFloat : σ → (o : UInt64) → (single : Bool) → UInt64
  /-- the application of the closure `f` to `m` arguments in the slots from `off` on -/
  applyN : σ → (f m off : UInt64) → σ × UInt64
  /-- the application of the closure `f` to the arguments `args i` for `i < m` -/
  apply : σ → (f : UInt64) → (m : Arity) → (args : Nat → UInt64) → σ × UInt64
  /-- `papply_m` enters the bytecode of its closure directly -/
  canApplyFast : σ → (m : Arity) → Bool
  applyFast : σ → (m : Arity) → σ
  /-- records the end `off` of the frame for code that leaves the bytecode -/
  sync : σ → (off : UInt64) → σ
  /-- the C function `f` with the constant `c` and the frame, see `bc_helpers` -/
  helper : σ → (f c : UInt64) → σ × UInt64
  /-- the native function `f` on the arguments `args i` for `i < m`, with a result of width `w` -/
  ncall : σ → (f : UInt64) → (m : Arity) → (w : Width) → (args : Nat → UInt64) → σ × UInt64
  /-- the op `ext`, see `lean_bc_ext` -/
  ext : σ → σ
  /-- whether the constant site `i` holds its value, see `ldconst` -/
  isConstLoaded : σ → (i : UInt64) → Bool
  loadedConst : σ → (i : UInt64) → UInt64
  /-- a call of the function `fn` on the frame at `off` that returns to the current state -/
  callFn : σ → (fn off : UInt64) → σ × UInt64
  /-- a call of `fn` on the frame at `off` that returns into the slot `dst` -/
  pushCall : σ → (fn off dst : UInt64) → (n : Nat) → σ
  tailCall : σ → (fn : UInt64) → σ
  /-- whether there is no call record to return to -/
  isBase : σ → Bool
  popCall : σ → (v : UInt64) → σ
  /-- whether the current instruction is a `link` of a function whose bytecode exists -/
  isLinked : σ → Bool
  enterLinked : σ → σ
  linkCall : σ → σ × UInt64
  unreachable : σ → UInt64
  /-- the `lean.h` function `p` on the arguments `args i` for `i < p.arity` -/
  prim : σ → (p : Prim) → (args : Nat → UInt64) → σ × UInt64

open Machine

/-
`foldN` and the definitions up to `step` are `macro_inline`, so that they have no compiled code of
their own. Their bodies therefore let-bind each argument that they use twice. `slotFrom` is
`inline`: its callers apply it partially, and `macro_inline` turns a partial application into a
closure.
-/

/-- `f (m - 1) (… (f 0 a))`, unrolled for `m ≤ 8` -/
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
/-- `A := r.2` in the state `r.1`, then the next instruction -/
@[macro_inline] def setA (n : Nat) (r : σ × UInt64) : σ := let r := r; next (setSlotOf r.1 0 r.2) n
@[macro_inline] def box (v : UInt64) : UInt64 := (v <<< 1) ||| 1
@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1
@[macro_inline] def toU64 (b : Bool) : UInt64 := if b then 1 else 0
@[macro_inline] def branch (s : σ) (c : Bool) (k : σ → α) : α :=
  let s := s; if c then k (jump s 2) else k (next s 3)

@[macro_inline] def ret (s : σ) (v : UInt64) (k : σ → α) (done : UInt64 → α) : α :=
  let s := s; let v := v
  if isBase s then done v else k (popCall s v)

/-- `pcallm A B X0 … FN`: the arguments go to the slots `B + 8 * i` -/
@[macro_inline] def setArg (off : UInt64) (i : Nat) (s : σ) : σ :=
  let s := s
  setSlot s (off + 8 * i.toUInt64) (slotOf s (2 + i))

@[macro_inline] def pcall (s : σ) (m : Arity) : σ :=
  let s := s
  let off := opnd s 1
  let s := foldN m (setArg off) s
  pushCall s (opnd s (2 + m.toNat)) off (opnd s 0) (3 + m.toNat)

/-- `papply_m A B E X0 …` -/
@[macro_inline] def papply (s : σ) (m : Arity) (k : σ → α) : α :=
  let s := s
  if canApplyFast s m then k (applyFast s m) else
    let s := sync s (opnd s 2)
    k (setA (3 + m.toNat) (apply s (slotOf s 1) m (slotFrom s 3)))

/-- `ctorm A B C X0 …` and `reusem A B C D X0 …`: the fields of `o` from the operands `i₀ + i` -/
@[macro_inline] def setField (o : UInt64) (i₀ i : Nat) (s : σ) : σ :=
  let s := s
  store s .b8 o (8 + 8 * i.toUInt64) (slotOf s (i₀ + i))

@[macro_inline] def setFields (s : σ) (m : Arity) (i₀ : Nat) (o : UInt64) : σ :=
  let o := o
  next (setSlotOf (foldN m (setField o i₀) s) 0 o) (i₀ + m.toNat)

@[macro_inline] def reuse (s : σ) (m : Arity) (k : σ → α) : α :=
  let s := s
  let o := slotOf s 1
  let c := opnd s 2
  if isScalar o then
    let (s, o) := allocCtor s (c &&& 255) m.toNat.toUInt64 (opnd s 3)
    k <| setFields s m 4 o
  else if c >>> 8 != 0 then k <| setFields (setTag s o c) m 4 o
  else k <| setFields s m 4 o

/-- `ncallm_w A E X0 … F` -/
@[macro_inline] def ncallOp (s : σ) (m : Arity) (w : Width) : σ :=
  let s := s
  let s := sync s (opnd s 1)
  setA (3 + m.toNat) (ncall s (const s (opnd s (2 + m.toNat))) m w (slotFrom s 2))

/-- `ext_f A X0 …` for the function `f` of `p` -/
@[macro_inline] def primOp (s : σ) (p : Prim) : σ :=
  let s := s; setA (1 + p.arity) (prim s p (slotFrom s 1))

/-- one instruction: `k` of the next state, or `done` of the value that the bytecode returns to C -/
@[macro_inline] def step (s : σ) (k : σ → α) (done : UInt64 → α) : α :=
  let s := s
  match op s with
  | .mov => k <| next (setSlotOf s 0 (slotOf s 1)) 2
  | .movi => k <| next (setSlotOf s 0 (opnd s 1)) 2
  | .movk => k <| next (setSlotOf s 0 (const s (opnd s 1))) 2
  | .load64 => k <| next (setSlotOf s 0 (load s .b8 (slotOf s 1) (opnd s 2))) 3
  | .load32 => k <| next (setSlotOf s 0 (load s .b4 (slotOf s 1) (opnd s 2))) 3
  | .load16 => k <| next (setSlotOf s 0 (load s .b2 (slotOf s 1) (opnd s 2))) 3
  | .load8 => k <| next (setSlotOf s 0 (load s .b1 (slotOf s 1) (opnd s 2))) 3
  | .store64 => k <| next (store s .b8 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store32 => k <| next (store s .b4 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store16 => k <| next (store s .b2 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .store8 => k <| next (store s .b1 (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | .proj_inc =>
    let o := load s .b8 (slotOf s 1) (opnd s 2)
    k <| next (setSlotOf (inc s o 1) 0 o) 3
  | .alloc_ctor => k <| setA 4 (allocCtor s (opnd s 1) (opnd s 2) (opnd s 3))
  | .set_tag => k <| next (setTag s (slotOf s 0) (opnd s 1)) 2
  | .reset =>
    let o := slotOf s 1
    if isExclusive s o then k <| next (setSlotOf (releaseFields s o (opnd s 2)) 0 o) 3
    else k <| next (setSlotOf (decRef s o) 0 (box 0)) 3
  | .inc => k <| next (inc s (slotOf s 0) 1) 1
  | .inc_n => k <| next (inc s (slotOf s 0) (opnd s 1)) 2
  | .inc_ref => k <| next (incRef s (slotOf s 0) 1) 1
  | .inc_ref_n => k <| next (incRef s (slotOf s 0) (opnd s 1)) 2
  | .dec => k <| next (dec s (slotOf s 0)) 1
  | .dec_ref => k <| next (decRef s (slotOf s 0)) 1
  | .del => k <| next (del s (slotOf s 0)) 1
  | .is_shared => k <| next (setSlotOf s 0 (toU64 !(isExclusive s (slotOf s 1)))) 2
  | .is_tagged_ptr => k <| next (setSlotOf s 0 (toU64 !(isScalar (slotOf s 1)))) 2
  | .box => k <| next (setSlotOf s 0 (box (slotOf s 1))) 2
  | .unbox => k <| next (setSlotOf s 0 (slotOf s 1 >>> 1)) 2
  | .jmp => k <| jump s 0
  | .br_eq => branch s (slotOf s 0 == opnd s 1) k
  | .br_ne => branch s (slotOf s 0 != opnd s 1) k
  | .br_tag_eq => branch s (tag s (slotOf s 0) == opnd s 1) k
  | .br_tag_ne => branch s (tag s (slotOf s 0) != opnd s 1) k
  | .br_scalar => if isScalar (slotOf s 0) then k (jump s 1) else k (next s 2)
  | .ret => ret s (slotOf s 0) k done
  | .reti => ret s (opnd s 0) k done
  | .unreachable => done (unreachable s)
  | .call => k <| setA 3 (callFn s (opnd s 2) (opnd s 1))
  | .tailcall => k <| tailCall s (opnd s 0)
  | .pcall1 => k <| pcall s .a1 | .pcall2 => k <| pcall s .a2 | .pcall3 => k <| pcall s .a3
  | .pcall4 => k <| pcall s .a4 | .pcall5 => k <| pcall s .a5 | .pcall6 => k <| pcall s .a6
  | .pcall7 => k <| pcall s .a7 | .pcall8 => k <| pcall s .a8
  | .apply_n =>
    let s := sync s (opnd s 4)
    k <| setA 5 (applyN s (slotOf s 1) (opnd s 2) (opnd s 3))
  | .papply_1 => papply s .a1 k | .papply_2 => papply s .a2 k
  | .papply_3 => papply s .a3 k | .papply_4 => papply s .a4 k
  | .alloc_closure => k <| setA 4 (allocClosure s (const s (opnd s 3)) (opnd s 1) (opnd s 2))
  | .set_ctx => k <| next (setCtx s (slotOf s 0)) 1
  | .ldconst =>
    if isConstLoaded s (opnd s 1) then k <| next (setSlotOf s 0 (loadedConst s (opnd s 1))) 5 else
      let s := sync s (opnd s 2)
      k <| setA 5 (helper s (const s (opnd s 4)) (const s (opnd s 3)))
  | .link =>
    if isLinked s then k (enterLinked s) else
      let (s, v) := linkCall s
      ret s v k done
  | .helper =>
    let s := sync s (opnd s 1)
    k <| setA 4 (helper s (const s (opnd s 3)) (const s (opnd s 2)))
  | .jmp_mov1 => k <| jump (moveSlots s 1) 2
  | .jmp_mov2 => k <| jump (moveSlots s 2) 4
  | .jmp_mov3 => k <| jump (moveSlots s 3) 6
  | .jmp_mov4 => k <| jump (moveSlots s 4) 8
  | .jmp_mov5 => k <| jump (moveSlots s 5) 10
  | .jmp_mov6 => k <| jump (moveSlots s 6) 12
  | .jmp_mov7 => k <| jump (moveSlots s 7) 14
  | .jmp_mov8 => k <| jump (moveSlots s 8) 16
  | .tailcall_mov1 => k <| tailCall (moveSlots s 1) (opnd s 2)
  | .tailcall_mov2 => k <| tailCall (moveSlots s 2) (opnd s 4)
  | .tailcall_mov3 => k <| tailCall (moveSlots s 3) (opnd s 6)
  | .tailcall_mov4 => k <| tailCall (moveSlots s 4) (opnd s 8)
  | .tailcall_mov5 => k <| tailCall (moveSlots s 5) (opnd s 10)
  | .tailcall_mov6 => k <| tailCall (moveSlots s 6) (opnd s 12)
  | .tailcall_mov7 => k <| tailCall (moveSlots s 7) (opnd s 14)
  | .tailcall_mov8 => k <| tailCall (moveSlots s 8) (opnd s 16)
  | .ctor1 => let (s, o) := allocCtor s (opnd s 1) 1 (opnd s 2); k <| setFields s .a1 3 o
  | .ctor2 => let (s, o) := allocCtor s (opnd s 1) 2 (opnd s 2); k <| setFields s .a2 3 o
  | .ctor3 => let (s, o) := allocCtor s (opnd s 1) 3 (opnd s 2); k <| setFields s .a3 3 o
  | .ctor4 => let (s, o) := allocCtor s (opnd s 1) 4 (opnd s 2); k <| setFields s .a4 3 o
  | .ctor5 => let (s, o) := allocCtor s (opnd s 1) 5 (opnd s 2); k <| setFields s .a5 3 o
  | .ctor6 => let (s, o) := allocCtor s (opnd s 1) 6 (opnd s 2); k <| setFields s .a6 3 o
  | .ctor7 => let (s, o) := allocCtor s (opnd s 1) 7 (opnd s 2); k <| setFields s .a7 3 o
  | .ctor8 => let (s, o) := allocCtor s (opnd s 1) 8 (opnd s 2); k <| setFields s .a8 3 o
  | .reuse1 => reuse s .a1 k | .reuse2 => reuse s .a2 k | .reuse3 => reuse s .a3 k
  | .reuse4 => reuse s .a4 k | .reuse5 => reuse s .a5 k | .reuse6 => reuse s .a6 k
  | .reuse7 => reuse s .a7 k | .reuse8 => reuse s .a8 k
  | .box_float => k <| setA 2 (boxFloat s (slotOf s 1) false)
  | .unbox_float => k <| next (setSlotOf s 0 (unboxFloat s (slotOf s 1) false)) 2
  | .box_float32 => k <| setA 2 (boxFloat s (slotOf s 1) true)
  | .unbox_float32 => k <| next (setSlotOf s 0 (unboxFloat s (slotOf s 1) true)) 2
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
  | .ext => k <| ext s
  | .ext_lean_nat_add => k <| primOp s .natAdd
  | .ext_lean_nat_sub => k <| primOp s .natSub
  | .ext_lean_nat_dec_eq => k <| primOp s .natDecEq
  | .ext_lean_nat_dec_lt => k <| primOp s .natDecLt
  | .ext_lean_nat_dec_le => k <| primOp s .natDecLe
  | .ext_lean_uint32_add => k <| primOp s .uint32Add
  | .ext_lean_uint32_sub => k <| primOp s .uint32Sub
  | .ext_lean_uint32_dec_eq => k <| primOp s .uint32DecEq
  | .ext_lean_uint32_dec_lt => k <| primOp s .uint32DecLt
  | .ext_lean_uint32_to_nat => k <| primOp s .uint32ToNat
  | .ext_lean_uint64_dec_eq => k <| primOp s .uint64DecEq
  | .ext_lean_uint64_dec_lt => k <| primOp s .uint64DecLt
  | .ext_lean_unbox_uint64 => k <| primOp s .unboxUInt64
  | .ext_lean_box_uint64 => k <| primOp s .boxUInt64
  | .ext_lean_array_get_size => k <| primOp s .arrayGetSize
  | .ext_lean_array_get_borrowed => k <| primOp s .arrayGetBorrowed
  | .ext_lean_array_fget_borrowed => k <| primOp s .arrayFGetBorrowed
  | .ext_lean_string_length => k <| primOp s .stringLength
  | .ext_lean_nat_mul => k <| primOp s .natMul
  | .ext_lean_nat_mod => k <| primOp s .natMod
  | .ext_lean_int_dec_eq => k <| primOp s .intDecEq
  | .ext_lean_uint32_mul => k <| primOp s .uint32Mul
  | .ext_lean_uint32_shift_right => k <| primOp s .uint32ShiftRight
  | .ext_lean_uint32_dec_le => k <| primOp s .uint32DecLe
  | .ext_lean_uint64_add => k <| primOp s .uint64Add
  | .ext_lean_uint64_mul => k <| primOp s .uint64Mul
  | .ext_lean_uint64_xor => k <| primOp s .uint64Xor
  | .ext_lean_uint64_shift_right => k <| primOp s .uint64ShiftRight
  | .ext_lean_uint64_to_usize => k <| primOp s .uint64ToUSize
  | .ext_lean_usize_add => k <| primOp s .usizeAdd
  | .ext_lean_usize_sub => k <| primOp s .usizeSub
  | .ext_lean_usize_land => k <| primOp s .usizeLAnd
  | .ext_lean_usize_dec_lt => k <| primOp s .usizeDecLt
  | .ext_lean_usize_of_nat => k <| primOp s .usizeOfNat
  | .ext_lean_array_uget_borrowed => k <| primOp s .arrayUGetBorrowed
  | .ext_lean_array_uset => k <| primOp s .arrayUSet
  | .ext_lean_array_set => k <| primOp s .arraySet
  | .ext_lean_array_swap => k <| primOp s .arraySwap

/-! The constants that `src/library/ir_bytecode.h` shares, see `layoutMatches` -/

/-- the size and the alignment of a value stack; its header is at `fp &&& ~~~(stackSize - 1)` -/
public abbrev stackSize : UInt64 := 0x4000000
/-- a frame that starts beyond this offset in its value stack overflows the stack -/
public abbrev stackLimit : UInt64 := 0x3e00000
/-- the largest frame -/
public abbrev maxFrame : UInt64 := 0x80000
/-- the return record of a call is in the `record` bytes before the frame of the callee -/
public abbrev record : UInt64 := 32
/-- the words of the op field of an instruction -/
public abbrev opWords : UInt64 := 2
/-- the size of a `bc_rt`, whose code is at offset 0 -/
public abbrev rtSize : UInt64 := 24
/-- the offset of the constant pool in a `bc_rt` -/
public abbrev rtConstsOff : UInt64 := 8
/-- the offset of the code of the op `link` in a `bc_rt` -/
public abbrev rtLinkOff : UInt64 := 16

/-- whether the constants of `src/library/ir_bytecode.h` are the ones above; a frame fits between
`stackLimit` and the inaccessible last `guard` bytes of a value stack -/
@[export lean_bc_layout_matches]
def layoutMatches (size limit guard rec opw rt consts link : UInt64) : Bool :=
  size == stackSize && limit == stackLimit && rec == record && opw == opWords && rt == rtSize &&
    consts == rtConstsOff && link == rtLinkOff && maxFrame ≤ size - limit - guard

/-! The machine of raw memory. A state holds the frame, the current instruction and constant pool,
and the frame that the current entry from C started with; the memory is implicit. Every primitive
with an effect returns the frame pointer `fp`, and every primitive takes the `fp` of the current
state, so that the compiler keeps their order. -/

namespace Raw

@[extern c inline "*(uint8_t *)(#1)"] opaque readOp (ip : UInt64) : Op
@[extern c inline "(uint64_t)*(uint32_t *)(#1)"] opaque code32 (a : UInt64) : UInt64
@[extern c inline "(uint64_t)((char *)(#1) + 4 * (ptrdiff_t)(int32_t)*(uint32_t *)(#2))"]
opaque jumpBy (ip a : UInt64) : UInt64
@[extern c inline "*(uint64_t *)(#1)"] opaque ldk (a : UInt64) : UInt64
@[extern c inline "*(uint64_t *)(#2)"] opaque ld64 (fp a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint32_t *)(#2)"] opaque ld32 (fp a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint16_t *)(#2)"] opaque ld16 (fp a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint8_t *)(#2)"] opaque ld8 (fp a : UInt64) : UInt64
@[extern c inline "(*(uint64_t *)(#2) = #3, #1)"] opaque st64 (fp a v : UInt64) : UInt64
@[extern c inline "(*(uint32_t *)(#2) = (uint32_t)#3, #1)"] opaque st32 (fp a v : UInt64) : UInt64
@[extern c inline "(*(uint16_t *)(#2) = (uint16_t)#3, #1)"] opaque st16 (fp a v : UInt64) : UInt64
@[extern c inline "(*(uint8_t *)(#2) = (uint8_t)#3, #1)"] opaque st8 (fp a v : UInt64) : UInt64
/-- `x`, after the effects that returned `fp` -/
@[extern c inline "((void)#1, #2)"] opaque after (fp x : UInt64) : UInt64
@[extern c inline "({ uint64_t * f_ = (uint64_t *)#1; \
  const uint32_t * o_ = (const uint32_t *)(#2 + 8); uint64_t v_[8]; for (unsigned i_ = 0; \
  i_ < #3; i_++) v_[i_] = *(uint64_t *)((char *)f_ + o_[#3 + i_]); for (unsigned i_ = 0; i_ < #3; \
  i_++) *(uint64_t *)((char *)f_ + o_[i_]) = v_[i_]; #1; })"]
opaque moves (fp ip m : UInt64) : UInt64
@[extern c inline "(lean_inc_n((lean_object *)#2, #3), #1)"] opaque incN (fp o m : UInt64) : UInt64
@[extern c inline "(lean_inc_ref_n((lean_object *)#2, #3), #1)"]
opaque incRefN (fp o m : UInt64) : UInt64
@[extern c inline "(lean_dec((lean_object *)#2), #1)"] opaque dec (fp o : UInt64) : UInt64
@[extern c inline "(lean_dec_ref((lean_object *)#2), #1)"] opaque decRef (fp o : UInt64) : UInt64
@[extern c inline "(lean_del_object((lean_object *)#2), #1)"] opaque del (fp o : UInt64) : UInt64
@[extern c inline "lean_is_exclusive((lean_object *)#2)"] opaque isExclusive (fp o : UInt64) : Bool
@[extern c inline "(uint64_t)lean_obj_tag((lean_object *)#2)"]
opaque objTag (fp o : UInt64) : UInt64
@[extern c inline "(lean_ctor_set_tag((lean_object *)#2, (uint8_t)#3), #1)"]
opaque setTag (fp o t : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_alloc_ctor(#2, #3, #4)"]
opaque allocCtor (fp tag m sz : UInt64) : UInt64
@[extern c inline "({ for (unsigned i_ = 0; i_ < #3; i_++) lean_ctor_release((lean_object *)#2, \
  i_); #1; })"]
opaque releaseFields (fp o m : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_alloc_closure((void *)#2, #3, #4)"]
opaque allocClosure (fp f ar m : UInt64) : UInt64
/-- stores the words 4 and 5 of the value stack header `h` as the fixed arguments 1 and 2 of `o` -/
@[extern c inline "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#2); \
  uint64_t * h_ = (uint64_t *)#3; lean_inc((lean_object *)h_[4]); \
  lean_inc((lean_object *)h_[5]); x_[1] = (lean_object *)h_[4]; x_[2] = (lean_object *)h_[5]; #1; \
  })"]
opaque setCtx (fp o h : UInt64) : UInt64
@[extern c inline "({ double d_; __builtin_memcpy(&d_, &#2, 8); (uint64_t)lean_box_float(d_); })"]
opaque boxF64 (fp v : UInt64) : UInt64
@[extern c inline "({ float f_; uint32_t u_ = (uint32_t)#2; __builtin_memcpy(&f_, &u_, 4); \
  (uint64_t)lean_box_float32(f_); })"]
opaque boxF32 (fp v : UInt64) : UInt64
@[extern c inline "({ double d_ = lean_unbox_float((lean_object *)#2); uint64_t v_; \
  __builtin_memcpy(&v_, &d_, 8); v_; })"]
opaque unboxF64 (fp o : UInt64) : UInt64
@[extern c inline "({ float f_ = lean_unbox_float32((lean_object *)#2); uint32_t u_; \
  __builtin_memcpy(&u_, &f_, 4); (uint64_t)u_; })"]
opaque unboxF32 (fp o : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_apply_n((lean_object *)#2, #3, (lean_object **)(#1 + #4))"]
opaque applyN (fp f m off : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_apply_1((lean_object *)#2, (lean_object *)#3)"]
opaque apply1 (fp f a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_apply_2((lean_object *)#2, (lean_object *)#3, (lean_object *)#4)"]
opaque apply2 (fp f a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_apply_3((lean_object *)#2, (lean_object *)#3, \
  (lean_object *)#4, (lean_object *)#5)"]
opaque apply3 (fp f a0 a1 a2 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_apply_4((lean_object *)#2, (lean_object *)#3, \
  (lean_object *)#4, (lean_object *)#5, (lean_object *)#6)"]
opaque apply4 (fp f a0 a1 a2 a3 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_closure_arity((lean_object *)#2)"]
opaque closureArity (fp f : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_closure_num_fixed((lean_object *)#2)"]
opaque closureNumFixed (fp f : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_closure_fun((lean_object *)#2)"]
opaque closureFun (fp f : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_closure_arg_cptr((lean_object *)#2)"]
opaque closureArgs (fp f : UInt64) : UInt64
/-- the C function of closures of bytecode functions with `arity ≤ 16` parameters -/
@[extern c inline "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"]
opaque cstub (arity : UInt64) : UInt64
@[extern c inline "(lean_free_object((lean_object *)#2), #1)"] opaque freeObject (fp o : UInt64) : UInt64
/-- copies the `n` words at `src` to `dst` -/
@[extern c inline "(__builtin_memcpy((void *)#2, (void *)#3, 8 * #4), #1)"]
opaque copyWords (fp dst src n : UInt64) : UInt64
/-- increments the reference counts of the `n` objects at `a` -/
@[extern c inline "({ for (size_t i_ = 0; i_ < #3; i_++) lean_inc(((lean_object **)#2)[i_]); #1; })"]
opaque incWords (fp a n : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t *))#2)(#3, (uint64_t *)#1)"]
opaque helper (fp f c : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(void))#2)()"] opaque ncall0 (fp f : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t))#2)(#3)"] opaque ncall1 (fp f a0 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t))#2)(#3, #4)"]
opaque ncall2 (fp f a0 a1 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5)"]
opaque ncall3 (fp f a0 a1 a2 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5, #6)"]
opaque ncall4 (fp f a0 a1 a2 a3 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t))#2)(#3, #4, \
  #5, #6, #7)"]
opaque ncall5 (fp f a0 a1 a2 a3 a4 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t))#2)(#3, #4, #5, #6, #7, #8)"]
opaque ncall6 (fp f a0 a1 a2 a3 a4 a5 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9)"]
opaque ncall7 (fp f a0 a1 a2 a3 a4 a5 a6 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t, uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9, #10)"]
opaque ncall8 (fp f a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9, #10, #11)"]
opaque ncall9 (fp f a0 a1 a2 a3 a4 a5 a6 a7 a8 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t, uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9, #10, #11, #12)"]
opaque ncall10 (fp f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9, #10, #11, \
  #12, #13)"]
opaque ncall11 (fp f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : UInt64) : UInt64
@[extern c inline "((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t))#2)(#3, #4, #5, #6, #7, #8, #9, \
  #10, #11, #12, #13, #14)"]
opaque ncall12 (fp f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UInt64) : UInt64
@[extern c inline "({ extern uint64_t bc_link_call(void *, uint64_t *); bc_link_call((void *)#2, \
  (uint64_t *)#1); })"]
opaque linkCall (fp rt : UInt64) : UInt64
/-- a call from C, see `enterFromC` -/
@[extern "lean_bc_enter"] opaque enter (fp ip kp : UInt64) : UInt64
/-- runs the op `ext` at `ip` and returns the next instruction -/
@[extern "lean_bc_ext"] opaque ext (fp ip : UInt64) : UInt64
/-- throws a stack space exception if the offset `cfp &&& offMask` is greater than `limit` -/
@[extern c inline "({ if (__builtin_expect((#2 & #3) > #4, 0)) { \
  extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } #1; })"]
opaque checkStack (fp cfp offMask limit : UInt64) : UInt64
/-- throws a stack space exception if the native stack pointer is below `limit` -/
@[extern c inline "({ if (__builtin_expect((uint64_t)__builtin_frame_address(0) < #2, 0)) { \
  extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } #1; })"]
opaque checkNativeStack (fp limit : UInt64) : UInt64
@[extern c inline "(lean_internal_panic_unreachable(), (uint64_t)0)"]
opaque unreachable (fp : UInt64) : UInt64
/-- the address `bc_rt_table + off` -/
@[extern c inline "({ extern char * bc_rt_table; (uint64_t)(bc_rt_table + #1); })"]
opaque rtTableAt (off : UInt64) : UInt64
@[extern c inline "__atomic_load_n((uint64_t *)(#1), __ATOMIC_ACQUIRE)"]
opaque ldAcquire (a : UInt64) : UInt64
@[inline] def rtOf (i : UInt64) : UInt64 := rtTableAt (rtSize * i)
@[inline] def rtCode (rt : UInt64) : UInt64 := ldAcquire rt
@[inline] def rtConsts (rt : UInt64) : UInt64 := ldAcquire (rt + rtConstsOff)

@[extern c inline "(uint64_t)lean_nat_add((lean_object *)#2, (lean_object *)#3)"]
opaque natAdd (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_sub((lean_object *)#2, (lean_object *)#3)"]
opaque natSub (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_dec_eq((lean_object *)#2, (lean_object *)#3)"]
opaque natDecEq (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_dec_lt((lean_object *)#2, (lean_object *)#3)"]
opaque natDecLt (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_dec_le((lean_object *)#2, (lean_object *)#3)"]
opaque natDecLe (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_add((uint32_t)#2, (uint32_t)#3)"]
opaque uint32Add (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_sub((uint32_t)#2, (uint32_t)#3)"]
opaque uint32Sub (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_dec_eq((uint32_t)#2, (uint32_t)#3)"]
opaque uint32DecEq (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_dec_lt((uint32_t)#2, (uint32_t)#3)"]
opaque uint32DecLt (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_to_nat((uint32_t)#2)"]
opaque uint32ToNat (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_dec_eq(#2, #3)"]
opaque uint64DecEq (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_dec_lt(#2, #3)"]
opaque uint64DecLt (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_unbox_uint64((lean_object *)#2)"]
opaque unboxUInt64 (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_box_uint64(#2)"] opaque boxUInt64 (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_get_size((lean_object *)#2)"]
opaque arrayGetSize (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_get_borrowed((lean_object *)#2, (lean_object *)#3, \
  (lean_object *)#4)"]
opaque arrayGetBorrowed (fp a0 a1 a2 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_fget_borrowed((lean_object *)#2, (lean_object *)#3)"]
opaque arrayFGetBorrowed (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_string_length((lean_object *)#2)"]
opaque stringLength (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_mul((lean_object *)#2, (lean_object *)#3)"]
opaque natMul (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_nat_mod((lean_object *)#2, (lean_object *)#3)"]
opaque natMod (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_int_dec_eq((lean_object *)#2, (lean_object *)#3)"]
opaque intDecEq (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_mul((uint32_t)#2, (uint32_t)#3)"]
opaque uint32Mul (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_shift_right((uint32_t)#2, (uint32_t)#3)"]
opaque uint32ShiftRight (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint32_dec_le((uint32_t)#2, (uint32_t)#3)"]
opaque uint32DecLe (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_add(#2, #3)"]
opaque uint64Add (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_mul(#2, #3)"]
opaque uint64Mul (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_xor(#2, #3)"]
opaque uint64Xor (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_shift_right(#2, #3)"]
opaque uint64ShiftRight (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_uint64_to_usize(#2)"]
opaque uint64ToUSize (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_usize_add((size_t)#2, (size_t)#3)"]
opaque usizeAdd (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_usize_sub((size_t)#2, (size_t)#3)"]
opaque usizeSub (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_usize_land((size_t)#2, (size_t)#3)"]
opaque usizeLAnd (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_usize_dec_lt((size_t)#2, (size_t)#3)"]
opaque usizeDecLt (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_usize_of_nat((lean_object *)#2)"]
opaque usizeOfNat (fp a0 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_uget_borrowed((lean_object *)#2, (size_t)#3)"]
opaque arrayUGetBorrowed (fp a0 a1 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_uset((lean_object *)#2, (size_t)#3, (lean_object *)#4)"]
opaque arrayUSet (fp a0 a1 a2 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_set((lean_object *)#2, (lean_object *)#3, \
  (lean_object *)#4)"]
opaque arraySet (fp a0 a1 a2 : UInt64) : UInt64
@[extern c inline "(uint64_t)lean_array_swap((lean_object *)#2, (lean_object *)#3, \
  (lean_object *)#4)"]
opaque arraySwap (fp a0 a1 a2 : UInt64) : UInt64

/-- the value stack header is at `fp &&& stackMask` -/
abbrev stackMask : UInt64 := ~~~(stackSize - 1)

structure Regs where
  fp : UInt64
  ip : UInt64
  kp : UInt64
  base : UInt64

@[inline] def Regs.opnd (s : Regs) (i : Nat) : UInt64 := code32 (s.ip + 4 * (opWords + i.toUInt64))
@[inline] def Regs.withFp (s : Regs) (fp : UInt64) : Regs := { s with fp }
@[inline] def Regs.enter (s : Regs) (fp rt : UInt64) : Regs :=
  { s with fp, ip := rtCode rt, kp := rtConsts rt }

/--
The `bc_rt` of the closure `f` that `papply_m` applies if the op can enter its bytecode, else `0`.
The op enters the bytecode if `f` is a closure of a bytecode function with `m` missing arguments, for
the environment and options of the current interpreter (words 4 and 5 of the value stack header).
The fixed arguments of such a closure are `[index, env, opts, args...]`, see `bc_call_closure`.
-/
@[inline] def papplyRt (fp f m : UInt64) : UInt64 :=
  if isScalar f then 0 else
    let ar := closureArity fp f
    let xs := closureArgs fp f
    let h := fp &&& stackMask
    if ar != closureNumFixed fp f + m || ar > 16 || closureFun fp f != cstub ar ||
        ld64 fp (xs + 8) != ld64 fp (h + 32) || ld64 fp (xs + 16) != ld64 fp (h + 40) then 0
    else rtOf (ld64 fp xs >>> 1)

/-- `papply_m A B E X0 …` for a closure `f = fp[B]` with `papplyRt ≠ 0`: the callee frame at `E`
gets the arguments of `f` and `X0 …`, and the call record returns to the next instruction. The
closure is consumed as by `lean_apply_m`. -/
@[inline] def Regs.applyFast (s : Regs) (m : Arity) : Regs :=
  let f := ld64 s.fp (s.fp + s.opnd 1)
  let rt := papplyRt s.fp f m.toNat.toUInt64
  let cfp := s.fp + s.opnd 2
  let fp := checkStack s.fp cfp (stackSize - 1) stackLimit
  let xs := closureArgs fp f
  let n := closureNumFixed fp f - 3
  let fp := copyWords fp cfp (xs + 24) n
  let fp := foldN m (fun i fp => st64 fp (cfp + 8 * (n + i.toUInt64)) (ld64 fp (fp + s.opnd (3 + i)))) fp
  let fp := if Raw.isExclusive fp f then
      freeObject (Raw.dec (Raw.dec fp (ld64 fp (xs + 8))) (ld64 fp (xs + 16))) f
    else Raw.decRef (incWords fp (xs + 24) n) f
  let r := cfp - record
  let fp := st64 fp r fp
  let fp := st64 fp (r + 8) s.kp
  let fp := st64 fp (r + 16) (s.ip + 4 * (opWords + 3 + m.toNat.toUInt64))
  let fp := st64 fp (r + 24) (fp + s.opnd 0)
  s.enter (after fp cfp) rt

@[inline] instance : Machine Regs where
  op s := readOp s.ip
  opnd := Regs.opnd
  next s n := { s with ip := s.ip + 4 * (opWords + n.toUInt64) }
  jump s i := { s with ip := jumpBy s.ip (s.ip + 4 * (opWords + i.toUInt64)) }
  slot s off := ld64 s.fp (s.fp + off)
  setSlot s off v := s.withFp (st64 s.fp (s.fp + off) v)
  moveSlots s m := s.withFp (moves s.fp s.ip m.toUInt64)
  const s i := ldk (s.kp + 8 * i)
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
  dec s o := s.withFp (Raw.dec s.fp o)
  decRef s o := s.withFp (Raw.decRef s.fp o)
  del s o := s.withFp (Raw.del s.fp o)
  isExclusive s o := Raw.isExclusive s.fp o
  tag s o := objTag s.fp o
  setTag s o t := s.withFp (Raw.setTag s.fp o t)
  allocCtor s t m sz := let o := Raw.allocCtor s.fp t m sz; (s.withFp (after o s.fp), o)
  releaseFields s o m := s.withFp (Raw.releaseFields s.fp o m)
  allocClosure s f ar m := let o := Raw.allocClosure s.fp f ar m; (s.withFp (after o s.fp), o)
  setCtx s o := s.withFp (Raw.setCtx s.fp o (s.fp &&& stackMask))
  boxFloat s v single :=
    let o := if single then boxF32 s.fp v else boxF64 s.fp v
    (s.withFp (after o s.fp), o)
  unboxFloat s o single := if single then unboxF32 s.fp o else unboxF64 s.fp o
  applyN s f m off := let r := Raw.applyN s.fp f m off; (s.withFp (after r s.fp), r)
  apply s f m args :=
    let r := match m with
      | .a1 => apply1 s.fp f (args 0)
      | .a2 => apply2 s.fp f (args 0) (args 1)
      | .a3 => apply3 s.fp f (args 0) (args 1) (args 2)
      | _ => apply4 s.fp f (args 0) (args 1) (args 2) (args 3)
    (s.withFp (after r s.fp), r)
  canApplyFast s m := papplyRt s.fp (ld64 s.fp (s.fp + s.opnd 1)) m.toNat.toUInt64 != 0
  applyFast := Regs.applyFast
  sync s off := s.withFp (st64 s.fp (s.fp &&& stackMask) (s.fp + off))
  helper s f c := let r := Raw.helper s.fp f c; (s.withFp (after r s.fp), r)
  ncall s f m w args :=
    let r := match m with
      | .a0 => ncall0 s.fp f
      | .a1 => ncall1 s.fp f (args 0)
      | .a2 => ncall2 s.fp f (args 0) (args 1)
      | .a3 => ncall3 s.fp f (args 0) (args 1) (args 2)
      | .a4 => ncall4 s.fp f (args 0) (args 1) (args 2) (args 3)
      | .a5 => ncall5 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4)
      | .a6 => ncall6 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5)
      | .a7 => ncall7 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6)
      | .a8 => ncall8 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6) (args 7)
      | .a9 => ncall9 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6)
        (args 7) (args 8)
      | .a10 => ncall10 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6)
        (args 7) (args 8) (args 9)
      | .a11 => ncall11 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6)
        (args 7) (args 8) (args 9) (args 10)
      | .a12 => ncall12 s.fp f (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6)
        (args 7) (args 8) (args 9) (args 10) (args 11)
    let r := match w with
      | .b8 => r | .b4 => r &&& 0xffffffff | .b2 => r &&& 0xffff | .b1 => r &&& 0xff
    (s.withFp (after r s.fp), r)
  ext s := { s with ip := Raw.ext s.fp s.ip }
  isConstLoaded s i :=
    let h := s.fp &&& stackMask
    i < ld64 s.fp (h + 24) && ld64 s.fp (ld64 s.fp (h + 8) + 16 * i) != 0
  loadedConst s i := ld64 s.fp (ld64 s.fp ((s.fp &&& stackMask) + 8) + 16 * i + 8)
  callFn s fn off :=
    let rt := rtOf fn
    let r := enter (s.fp + off) (rtCode rt) (rtConsts rt)
    (s.withFp (after r s.fp), r)
  pushCall s fn off dst n :=
    let cfp := s.fp + off
    let fp := checkStack s.fp cfp (stackSize - 1) stackLimit
    let r := cfp - record
    let fp := st64 fp r fp
    let fp := st64 fp (r + 8) s.kp
    let fp := st64 fp (r + 16) (s.ip + 4 * (opWords + n.toUInt64))
    let fp := st64 fp (r + 24) (fp + dst)
    s.enter (after fp cfp) (rtOf fn)
  tailCall s fn := s.enter s.fp (rtOf fn)
  isBase s := s.fp == s.base
  popCall s v :=
    let r := s.fp - record
    let fp := st64 s.fp (ld64 s.fp (r + 24)) v
    { s with fp := after fp (ld64 fp r), ip := ld64 fp (r + 16), kp := ld64 fp (r + 8) }
  isLinked s := rtCode (s.ip - rtLinkOff) != s.ip
  enterLinked s := s.enter s.fp (s.ip - rtLinkOff)
  linkCall s := let r := Raw.linkCall s.fp (s.ip - rtLinkOff); (s.withFp (after r s.fp), r)
  unreachable s := Raw.unreachable s.fp
  prim s p args :=
    let r := match p with
      | .natAdd => Raw.natAdd s.fp (args 0) (args 1)
      | .natSub => Raw.natSub s.fp (args 0) (args 1)
      | .natDecEq => Raw.natDecEq s.fp (args 0) (args 1)
      | .natDecLt => Raw.natDecLt s.fp (args 0) (args 1)
      | .natDecLe => Raw.natDecLe s.fp (args 0) (args 1)
      | .uint32Add => Raw.uint32Add s.fp (args 0) (args 1)
      | .uint32Sub => Raw.uint32Sub s.fp (args 0) (args 1)
      | .uint32DecEq => Raw.uint32DecEq s.fp (args 0) (args 1)
      | .uint32DecLt => Raw.uint32DecLt s.fp (args 0) (args 1)
      | .uint32ToNat => Raw.uint32ToNat s.fp (args 0)
      | .uint64DecEq => Raw.uint64DecEq s.fp (args 0) (args 1)
      | .uint64DecLt => Raw.uint64DecLt s.fp (args 0) (args 1)
      | .unboxUInt64 => Raw.unboxUInt64 s.fp (args 0)
      | .boxUInt64 => Raw.boxUInt64 s.fp (args 0)
      | .arrayGetSize => Raw.arrayGetSize s.fp (args 0)
      | .arrayGetBorrowed => Raw.arrayGetBorrowed s.fp (args 0) (args 1) (args 2)
      | .arrayFGetBorrowed => Raw.arrayFGetBorrowed s.fp (args 0) (args 1)
      | .stringLength => Raw.stringLength s.fp (args 0)
      | .natMul => Raw.natMul s.fp (args 0) (args 1)
      | .natMod => Raw.natMod s.fp (args 0) (args 1)
      | .intDecEq => Raw.intDecEq s.fp (args 0) (args 1)
      | .uint32Mul => Raw.uint32Mul s.fp (args 0) (args 1)
      | .uint32ShiftRight => Raw.uint32ShiftRight s.fp (args 0) (args 1)
      | .uint32DecLe => Raw.uint32DecLe s.fp (args 0) (args 1)
      | .uint64Add => Raw.uint64Add s.fp (args 0) (args 1)
      | .uint64Mul => Raw.uint64Mul s.fp (args 0) (args 1)
      | .uint64Xor => Raw.uint64Xor s.fp (args 0) (args 1)
      | .uint64ShiftRight => Raw.uint64ShiftRight s.fp (args 0) (args 1)
      | .uint64ToUSize => Raw.uint64ToUSize s.fp (args 0)
      | .usizeAdd => Raw.usizeAdd s.fp (args 0) (args 1)
      | .usizeSub => Raw.usizeSub s.fp (args 0) (args 1)
      | .usizeLAnd => Raw.usizeLAnd s.fp (args 0) (args 1)
      | .usizeDecLt => Raw.usizeDecLt s.fp (args 0) (args 1)
      | .usizeOfNat => Raw.usizeOfNat s.fp (args 0)
      | .arrayUGetBorrowed => Raw.arrayUGetBorrowed s.fp (args 0) (args 1)
      | .arrayUSet => Raw.arrayUSet s.fp (args 0) (args 1) (args 2)
      | .arraySet => Raw.arraySet s.fp (args 0) (args 1) (args 2)
      | .arraySwap => Raw.arraySwap s.fp (args 0) (args 1) (args 2)
    (s.withFp (after r s.fp), r)

@[export lean_bc_run]
partial def run (fp ip kp base : UInt64) : UInt64 :=
  step (σ := Regs) ⟨fp, ip, kp, base⟩ (fun s => run s.fp s.ip s.kp s.base) id

/-- a call from C: checks both stacks, then runs the bytecode with `base = fp` -/
@[export lean_bc_enter]
def enterFromC (fp ip kp : UInt64) : UInt64 :=
  let fp := checkStack fp fp (stackSize - 1) stackLimit
  let fp := checkNativeStack fp (ld64 fp ((fp &&& stackMask) + 16))
  run fp ip kp fp

end Raw

end Lean.IR.BytecodeLoop
