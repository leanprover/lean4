/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.Bytecode.Runtime
import Init.Data.Hashable

/-!
# Running bytecode

A bytecode function consists of a sequence of instructions and a constant pool. An instruction
occupies one 32-bit code word for the opcode and one for each operand. The opcode determines how
many operands follow and how to interpret them.

A slot operand gives a byte offset from the start of the frame. Instructions that write a result to
a slot name the destination first. A small immediate fits in the instruction. For a pointer or a
large literal we use an index into the function's pool of 64-bit words. A jump gives the distance
to its target in code words, counted from the operand itself.

For example, take a declaration that borrows its two parameters:
```
f x_1 x_2 := let x_3 := Nat.add x_1 x_2; ret x_3
```
The variables occupy the slots at the byte offsets 0, 8 and 16. The bytecode is
```
natAdd 16 0 8
ret 16
```

The loop carries the frame, the instruction pointer and the constant pool from one
instruction to the next. A call to another bytecode function can change all three.
-/

namespace Lean.Compiler.Bytecode.Loop

open IR (StackFrame Obj)
open Bytecode.Runtime

set_option autoImplicit false

/--
The constructor index is the opcode. C++ uses a zero word to request translation on first entry,
so `link` must have index zero. Lowering selects opcodes by addition. Keep each arity family
consecutive in increasing order and the load and store families in the order of `Width`.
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
  | ncall1 | ncall2 | ncall3 | ncall4 | ncall5 | ncall6 | ncall7 | ncall8 | ncall9 | ncall10
  | ncall11 | ncall12
  | natAdd | natSub | natDecEq | natDecLt | natDecLe | uint32Add
  | uint32Sub | uint32DecEq | uint32DecLt | uint32ToNat | uint64DecEq | uint64DecLt | unboxUInt64
  | boxUInt64 | arrayGetSize | arrayGetBorrowed | arrayFGetBorrowed | stringLength | natMul | natMod
  | intDecEq | uint32Mul | uint32ShiftRight | uint32DecLe | uint64Add | uint64Mul | uint64Xor
  | uint64ShiftRight | usizeOfNat | arrayUGetBorrowed | arrayUSet | arraySet
  | arraySwap | uint64Sub | uint64LAnd | uint64LOr
  | uint64ShiftLeft | uint64DecLe | uint64MixHash | uint32LAnd | uint32LOr | uint32Xor
  | uint32ShiftLeft | uint8DecEq | uint8DecLt | uint8DecLe | floatAdd | floatSub | floatMul
  | floatDiv | floatDecLt | floatDecLe | arrayFGet | arrayUGet | arrayFSet | usizeToNat | intAdd
  | intSub | intMul | intDecLt | byteArrayFGet | byteArrayUGet | stringGetFast | stringNextFast
  | uint8Add | uint8Sub | arrayEnsureExclusive | arrayFSetExclusiveNoDec | arrayUSetExclusiveNoDec
  deriving Inhabited

/-- input count for a primitive instruction after omitting erased and void parameters -/
@[inline] public def Op.primArity : Op → Nat
  | .mov | .uint32ToNat | .unboxUInt64 | .boxUInt64 | .arrayGetSize | .stringLength | .usizeOfNat
  | .usizeToNat | .arrayEnsureExclusive => 1
  | .arrayGetBorrowed | .arrayUSet | .arraySet | .arraySwap | .arrayFSet
  | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec => 3
  | _ => 2

/--
Whether the primitive takes ownership of its input `i`. The number `i` counts all inputs from
zero, including scalars.
-/
public def Op.consumes (op : Op) (i : Nat) : Bool :=
  match op with
  | .arrayUSet | .arraySet | .arrayFSet | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec =>
    i != 1
  | .arraySwap | .arrayEnsureExclusive => i == 0
  | _ => false

/-- arity encoded in the opcode and therefore fixed for each handler -/
inductive Arity where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

@[extern c inline "#1"] opaque Op.ofCode (c : UInt16) : Op

@[inline] def getFrame : BytecodeInterpM StackFrame := return (← read).frame
@[inline] def opnd (i : Nat) : BytecodeInterpM UInt64 := return (← read).ip.opnd i
@[inline] def offset (i : Nat) : BytecodeInterpM USize := return (← read).ip.offset i
/-- contents of the slot named by operand `i` -/
@[inline] def arg (i : Nat) : BytecodeInterpM UInt64 := do
  (← getFrame).getSlot (← offset i)
@[inline] def obj (i : Nat) : BytecodeInterpM Obj := return .ofBits (← arg i)
@[inline] def const (i : UInt64) : BytecodeInterpM UInt64 := return (← read).pool.get i
/-!
## Control transfers

The continuation `k` runs the loop at the next instruction. In `run` each transfer to `k` is a
tail call, so calls between bytecode functions can nest without growing the C stack. A return from
the entry frame ends the loop and delivers the result to C++.
-/

variable (k : BytecodeInterpM UInt64)

@[macro_inline] def goto (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) :
    BytecodeInterpM UInt64 :=
  withReader (fun a => { a with frame, ip, pool }) k
@[macro_inline] def next (n : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip := a.ip.next n }) k
@[macro_inline] def jump (i : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip := a.ip.jump i }) k
/-- Stores `v` in the slot named by operand 0 and continues after the `n` operands. -/
@[macro_inline] def put (n : Nat) (v : UInt64) : BytecodeInterpM UInt64 := do
  (← getFrame).setSlot (← offset 0) v
  next k n
/-- Continues at the start of `f`. Its arguments are in the first slots of `frame`. -/
@[macro_inline] def enter (frame : StackFrame) (f : BytecodeFn) : BytecodeInterpM UInt64 := do
  goto k frame (← f.code) (← f.pool)
/--
Calls `f` with arguments already at `calleeFrame`. The caller resumes after the `n` operands with
the result in the slot named by operand 0.
-/
@[macro_inline] def call (f : BytecodeFn) (n : Nat) : BytecodeInterpM UInt64 := do
  let { frame, ip, pool, .. } ← read
  let callee ← calleeFrame
  checkStack callee
  callee.setCaller { frame, pool, ip := ip.next n, dst := ip.offset 0 }
  enter k callee f

/-- Runs `f` for the indices 0 to `m - 1`, where `m ≤ 8`. -/
@[macro_inline] def forN (m : Arity) (f : Nat → BytecodeInterpM Unit) : BytecodeInterpM Unit :=
  match m with
  | .a1 => f 0
  | .a2 => do f 0; f 1
  | .a3 => do f 0; f 1; f 2
  | .a4 => do f 0; f 1; f 2; f 3
  | .a5 => do f 0; f 1; f 2; f 3; f 4
  | .a6 => do f 0; f 1; f 2; f 3; f 4; f 5
  | .a7 => do f 0; f 1; f 2; f 3; f 4; f 5; f 6
  | .a8 => do f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7
  | _ => pure ()

@[macro_inline] def branch (c : Bool) : BytecodeInterpM UInt64 :=
  if c then jump k 2 else next k 3

/--
Returns `v` to C++ from the base frame. Any other frame resumes its caller.
-/
@[macro_inline] def ret (v : UInt64) : BytecodeInterpM UInt64 := do
  let frame ← getFrame
  if frame == (← read).base then return v
  else
    let c ← frame.caller
    c.frame.setSlot c.dst v
    goto k c.frame c.ip c.pool

/-- Copies the slot named by operand `i₀ + i` to argument `n + i` of the next call. -/
@[macro_inline] def storeArg (n : USize) (i₀ i : Nat) : BytecodeInterpM Unit := do
  (← calleeFrame).setSlot (8 * (n + i.toUSize)) (← arg (i₀ + i))

/-- Direct bytecode call with one to eight argument slots followed by the function index. -/
@[macro_inline] def pcall (m : Arity) : BytecodeInterpM UInt64 := do
  forN m (storeArg 0 1)
  call k (.ofIndex (← opnd (1 + m.toNat))) (2 + m.toNat)

/--
Consumes a closure and applies it to one through four arguments. On direct entry the callee
receives the captured user arguments first. An exclusive closure gives up its references to them.
For a shared closure the loop acquires new references.
-/
@[macro_inline] def papply (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← obj 1
  if let some fn ← closureFn? f m.toNat.toUSize then
    let n ← unpackClosure f (← calleeFrame)
    forN m (storeArg n 2)
    call k fn (2 + m.toNat)
  else
    let v ← match m with
      | .a1 => do (apply1 f.bits (← arg 2)).run
      | .a2 => do (apply2 f.bits (← arg 2) (← arg 3)).run
      | .a3 => do (apply3 f.bits (← arg 2) (← arg 3) (← arg 4)).run
      | _ => do (apply4 f.bits (← arg 2) (← arg 3) (← arg 4) (← arg 5)).run
    put k (2 + m.toNat) v

@[macro_inline] def storeField (o : Obj) (i₀ i : Nat) : BytecodeInterpM Unit := do
  o.setField i (← obj (i₀ + i))

/--
Initializes the object fields from the last `m` operands starting at `i₀` and delivers `o` as the
result.
-/
@[macro_inline] def setFields (m : Arity) (i₀ : Nat) (o : Obj) : BytecodeInterpM UInt64 := do
  forN m (storeField o i₀)
  put k (i₀ + m.toNat) o.bits

/-- The constructor tag and scalar size in bytes precede the `m` object field operands. -/
@[macro_inline] def ctor (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 3 (← Obj.allocCtor (← opnd 1) m.toNat.toUInt64 (← opnd 2))

/--
Operand 1 names the result of `reset`, either an exclusive constructor to reuse or boxed zero to
request a new one. The low byte of operand 2 gives the tag. Bit 8 requests a tag change on reuse.
-/
@[macro_inline] def reuseCell (m : UInt64) : BytecodeInterpM Obj := do
  let o ← obj 1
  let c ← opnd 2
  if o.isScalar then Obj.allocCtor (c &&& 255) m (← opnd 3)
  else
    if c >>> 8 != 0 then o.setTag c
    return o

@[macro_inline] def reuse (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 4 (← reuseCell m.toNat.toUInt64)

/--
After the parallel moves, the final operand gives the distance to the target for `jmpMov` or a
function index for `tailcallMov`.
-/
@[macro_inline] def jmpMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots (← getFrame) (← read).ip m.toNat.toUSize
  jump k (2 * m.toNat)
@[macro_inline] def tailcallMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots (← getFrame) (← read).ip m.toNat.toUSize
  enter k (← getFrame) (.ofIndex (← opnd (2 * m.toNat)))

/-- The final operand indexes the native entry address in the constant pool. -/
@[macro_inline] def ncall (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← const (← opnd (1 + m.toNat))
  let frame ← getFrame
  let ip := (← read).ip
  let call := match m with
    | .a1 => ncall1 f frame ip | .a2 => ncall2 f frame ip | .a3 => ncall3 f frame ip
    | .a4 => ncall4 f frame ip | .a5 => ncall5 f frame ip | .a6 => ncall6 f frame ip
    | .a7 => ncall7 f frame ip | .a8 => ncall8 f frame ip | .a9 => ncall9 f frame ip
    | .a10 => ncall10 f frame ip | .a11 => ncall11 f frame ip | .a12 => ncall12 f frame ip
  put k (2 + m.toNat) (← call.run)

/--
Applies the unary primitive `f` to the slot named by operand 1 and stores the result in the slot
named by operand 0. The next definitions do the same for more inputs and for other types.
-/
@[macro_inline] def prim1 (f : UInt64 → NativeCall UInt64) : BytecodeInterpM UInt64 := do
  put k 2 (← (f (← arg 1)).run)
@[macro_inline] def prim2 (f : UInt64 → UInt64 → NativeCall UInt64) : BytecodeInterpM UInt64 := do
  put k 3 (← (f (← arg 1) (← arg 2)).run)
@[macro_inline] def prim3 (f : UInt64 → UInt64 → UInt64 → NativeCall UInt64) :
    BytecodeInterpM UInt64 := do
  put k 4 (← (f (← arg 1) (← arg 2) (← arg 3)).run)
@[macro_inline] def u8 (f : UInt8 → UInt8 → UInt8) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[macro_inline] def u32 (f : UInt32 → UInt32 → UInt32) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[macro_inline] def u64 (f : UInt64 → UInt64 → UInt64) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return f a b)
@[macro_inline] def f64 (f : Float → Float → Float) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toBits)
@[macro_inline] def cmp8 (f : UInt8 → UInt8 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[macro_inline] def cmp32 (f : UInt32 → UInt32 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[macro_inline] def cmp64 (f : UInt64 → UInt64 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a b).toUInt64)
@[macro_inline] def cmpF64 (f : Float → Float → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toUInt64)

/-- Executes one instruction and passes control to `k` unless the loop exits. -/
@[macro_inline] def step : BytecodeInterpM UInt64 := do
  match Op.ofCode (← read).ip.opcode with
  | .mov => put k 2 (← arg 1)
  | .movi => put k 2 (← opnd 1)
  | .movk => put k 2 (← const (← opnd 1))
  | .load64 => put k 3 (← (← obj 1).load .b8 (← offset 2)).bits
  | .load32 => put k 3 (← (← obj 1).load .b4 (← offset 2)).bits
  | .load16 => put k 3 (← (← obj 1).load .b2 (← offset 2)).bits
  | .load8 => put k 3 (← (← obj 1).load .b1 (← offset 2)).bits
  | .store64 => (← obj 0).store .b8 (← offset 1) ⟨← arg 2⟩; next k 3
  | .store32 => (← obj 0).store .b4 (← offset 1) ⟨← arg 2⟩; next k 3
  | .store16 => (← obj 0).store .b2 (← offset 1) ⟨← arg 2⟩; next k 3
  | .store8 => (← obj 0).store .b1 (← offset 1) ⟨← arg 2⟩; next k 3
  | .proj_inc =>
    let v ← (← obj 1).load .b8 (← offset 2)
    (Obj.ofBits v.bits).inc 1
    put k 3 v.bits
  | .alloc_ctor => put k 4 (← Obj.allocCtor (← opnd 1) (← opnd 2) (← opnd 3)).bits
  | .set_tag => (← obj 0).setTag (← opnd 1); next k 2
  | .reset =>
    let o ← obj 1
    if ← o.isExclusive then
      (releaseFields o (← opnd 2)).run
      put k 3 o.bits
    else
      decRef o
      put k 3 Obj.erased.bits
  | .inc => (← obj 0).inc 1; next k 1
  | .inc_n => (← obj 0).inc (← opnd 1); next k 2
  | .inc_ref => (← obj 0).incRef 1; next k 1
  | .inc_ref_n => (← obj 0).incRef (← opnd 1); next k 2
  | .dec => dec (← obj 0); next k 1
  | .dec_ref => decRef (← obj 0); next k 1
  | .del => (← obj 0).del; next k 1
  | .is_shared => put k 2 (!(← (← obj 1).isExclusive)).toUInt64
  | .box => put k 2 (IR.Scalar.box ⟨← arg 1⟩).bits
  | .unbox => put k 2 ((← arg 1) >>> 1).toUInt32.toUInt64
  | .unbox8 => put k 2 ((← arg 1) >>> 1).toUInt8.toUInt64
  | .unbox16 => put k 2 ((← arg 1) >>> 1).toUInt16.toUInt64
  | .jmp => jump k 0
  | .br_eq => branch k ((← arg 0) == (← opnd 1))
  | .br_tag_eq => branch k ((← (← obj 0).tag) == (← opnd 1))
  | .ret => ret k (← arg 0)
  | .reti => ret k (← opnd 0)
  | .unreachable => unreachable
  | .check_memory => checkMemory; next k 0
  | .tailcall => enter k (← getFrame) (.ofIndex (← opnd 0))
  | .pcall1 => pcall k .a1 | .pcall2 => pcall k .a2 | .pcall3 => pcall k .a3
  | .pcall4 => pcall k .a4 | .pcall5 => pcall k .a5 | .pcall6 => pcall k .a6
  | .pcall7 => pcall k .a7 | .pcall8 => pcall k .a8
  | .pcall_n =>
    copySlots (← calleeFrame) (← getFrame) (← offset 1) (← opnd 2)
    call k (.ofIndex (← opnd 3)) 4
  | .apply_n =>
    put k 4 (← (applyN (← arg 1) (← opnd 2) (← getFrame) (← offset 3)).run)
  | .papply_1 => papply k .a1 | .papply_2 => papply k .a2
  | .papply_3 => papply k .a3 | .papply_4 => papply k .a4
  | .alloc_closure =>
    put k 4 (← Obj.allocClosure (← const (← opnd 3)) (← opnd 1) (← opnd 2)).bits
  | .set_ctx =>
    let t ← threadContext
    let index ← opnd 1
    setClosureContext (← obj 0)
      { index, decl := ← (BytecodeFn.ofIndex (index >>> 1)).decl, env := t.env, opts := t.opts }
    next k 2
  | .ldconst =>
    let t ← threadContext
    if ← t.isLoaded (← opnd 1) then put k 3 (← t.constant (← opnd 1))
    else put k 3 (← (loadConst (← const (← opnd 2))).run)
  | .link =>
    let f := BytecodeFn.ofLink (← read).ip
    link (← getFrame) f
    enter k (← getFrame) f
  | .site_call => put k 2 (← (siteCall (← getFrame) (← const (← opnd 1))).run)
  | .jmp_mov1 => jmpMov k .a1 | .jmp_mov2 => jmpMov k .a2 | .jmp_mov3 => jmpMov k .a3
  | .jmp_mov4 => jmpMov k .a4 | .jmp_mov5 => jmpMov k .a5 | .jmp_mov6 => jmpMov k .a6
  | .jmp_mov7 => jmpMov k .a7 | .jmp_mov8 => jmpMov k .a8
  | .tailcall_mov1 => tailcallMov k .a1 | .tailcall_mov2 => tailcallMov k .a2
  | .tailcall_mov3 => tailcallMov k .a3 | .tailcall_mov4 => tailcallMov k .a4
  | .tailcall_mov5 => tailcallMov k .a5 | .tailcall_mov6 => tailcallMov k .a6
  | .tailcall_mov7 => tailcallMov k .a7 | .tailcall_mov8 => tailcallMov k .a8
  | .ctor1 => ctor k .a1 | .ctor2 => ctor k .a2 | .ctor3 => ctor k .a3
  | .ctor4 => ctor k .a4 | .ctor5 => ctor k .a5 | .ctor6 => ctor k .a6
  | .ctor7 => ctor k .a7 | .ctor8 => ctor k .a8
  | .reuse1 => reuse k .a1 | .reuse2 => reuse k .a2 | .reuse3 => reuse k .a3
  | .reuse4 => reuse k .a4 | .reuse5 => reuse k .a5 | .reuse6 => reuse k .a6
  | .reuse7 => reuse k .a7 | .reuse8 => reuse k .a8
  | .reuse_n => put k 5 (← reuseCell (← opnd 4)).bits
  | .box_float => put k 2 (← Obj.boxFloat ⟨← arg 1⟩).bits
  | .unbox_float => put k 2 (← (← obj 1).unboxFloat).bits
  | .box_float32 => put k 2 (← Obj.boxFloat32 ⟨← arg 1⟩).bits
  | .unbox_float32 => put k 2 (← (← obj 1).unboxFloat32).bits
  | .ncall1 => ncall k .a1 | .ncall2 => ncall k .a2 | .ncall3 => ncall k .a3
  | .ncall4 => ncall k .a4 | .ncall5 => ncall k .a5 | .ncall6 => ncall k .a6
  | .ncall7 => ncall k .a7 | .ncall8 => ncall k .a8 | .ncall9 => ncall k .a9
  | .ncall10 => ncall k .a10 | .ncall11 => ncall k .a11 | .ncall12 => ncall k .a12
  | .natAdd => prim2 k Prims.natAdd | .natSub => prim2 k Prims.natSub
  | .natDecEq => prim2 k Prims.natDecEq | .natDecLt => prim2 k Prims.natDecLt
  | .natDecLe => prim2 k Prims.natDecLe | .uint32Add => u32 k (· + ·)
  | .uint32Sub => u32 k (· - ·) | .uint32DecEq => cmp32 k (· == ·)
  | .uint32DecLt => cmp32 k (· < ·) | .uint32ToNat => prim1 k Prims.uint32ToNat
  | .uint64DecEq => cmp64 k (· == ·) | .uint64DecLt => cmp64 k (· < ·)
  | .unboxUInt64 => prim1 k Prims.unboxUInt64 | .boxUInt64 => prim1 k Prims.boxUInt64
  | .arrayGetSize => prim1 k Prims.arrayGetSize
  | .arrayFGetBorrowed => prim2 k Prims.arrayFGetBorrowed
  | .stringLength => prim1 k Prims.stringLength | .natMul => prim2 k Prims.natMul
  | .natMod => prim2 k Prims.natMod | .intDecEq => prim2 k Prims.intDecEq
  | .uint32Mul => u32 k (· * ·) | .uint32ShiftRight => u32 k (· >>> ·)
  | .uint32DecLe => cmp32 k (· ≤ ·) | .uint64Add => u64 k (· + ·)
  | .uint64Mul => u64 k (· * ·) | .uint64Xor => u64 k (· ^^^ ·)
  | .uint64ShiftRight => u64 k (· >>> ·) | .usizeOfNat => prim1 k Prims.usizeOfNat
  | .arrayUGetBorrowed => prim2 k Prims.arrayUGetBorrowed
  | .arrayUSet => prim3 k Prims.arrayUSet
  | .arraySet => prim3 k Prims.arraySet
  | .arraySwap => prim3 k Prims.arraySwap | .uint64Sub => u64 k (· - ·)
  | .uint64LAnd => u64 k (· &&& ·) | .uint64LOr => u64 k (· ||| ·)
  | .uint64ShiftLeft => u64 k (· <<< ·) | .uint64DecLe => cmp64 k (· ≤ ·)
  | .uint64MixHash => u64 k mixHash | .uint32LAnd => u32 k (· &&& ·)
  | .uint32LOr => u32 k (· ||| ·) | .uint32Xor => u32 k (· ^^^ ·)
  | .uint32ShiftLeft => u32 k (· <<< ·) | .uint8DecEq => cmp8 k (· == ·)
  | .uint8DecLt => cmp8 k (· < ·) | .uint8DecLe => cmp8 k (· ≤ ·)
  | .floatAdd => f64 k (· + ·) | .floatSub => f64 k (· - ·) | .floatMul => f64 k (· * ·)
  | .floatDiv => f64 k (· / ·) | .floatDecLt => cmpF64 k (· < ·)
  | .floatDecLe => cmpF64 k (· ≤ ·) | .arrayFGet => prim2 k Prims.arrayFGet
  | .arrayUGet => prim2 k Prims.arrayUGet | .arrayFSet => prim3 k Prims.arrayFSet
  | .usizeToNat => prim1 k Prims.usizeToNat | .intAdd => prim2 k Prims.intAdd
  | .intSub => prim2 k Prims.intSub | .intMul => prim2 k Prims.intMul
  | .intDecLt => prim2 k Prims.intDecLt | .byteArrayFGet => prim2 k Prims.byteArrayFGet
  | .byteArrayUGet => prim2 k Prims.byteArrayUGet
  | .stringGetFast => prim2 k Prims.stringGetFast
  | .stringNextFast => prim2 k Prims.stringNextFast | .uint8Add => u8 k (· + ·)
  | .uint8Sub => u8 k (· - ·)
  | .arrayEnsureExclusive => prim1 k Prims.arrayEnsureExclusive
  | .arrayFSetExclusiveNoDec => prim3 k Prims.arrayFSetExclusiveNoDec
  | .arrayUSetExclusiveNoDec => prim3 k Prims.arrayUSetExclusiveNoDec
  | .arrayGetBorrowed =>
    let call ← Prims.arrayGetBorrowed (← arg 1) (← arg 2) (← arg 3)
    put k 4 (← call.run)

@[export lean_bc_run]
partial def run (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) (base : StackFrame) :
    BaseIO UInt64 :=
  step (fun a => run a.frame a.ip a.pool a.base) { frame, ip, pool, base }

/--
C++ supplies the function `f` and the arguments in `frame`. The loop uses `frame` as its base
frame, so no caller is saved below it.
-/
@[export lean_bc_enter]
def enterFromC (frame : StackFrame) (f : BytecodeFn) : BaseIO UInt64 := do
  checkStack frame
  run frame (← f.code) (← f.pool) frame

end Lean.Compiler.Bytecode.Loop
