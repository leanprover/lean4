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
# The interpreter loop

This module executes bytecode. The introduction in `Lean.Compiler.Bytecode` explains bytecode with
an example and defines the terms that we use here, such as operand, stack slot and constant pool.

We follow the instruction `2 := natMul 0 1` of that example. In memory it looks like this:
```
byte     0       2    3    4    5         6
content  natMul  2    0    1    (unused)  (next instruction)
```
The operand for the result comes first, directly after the opcode. The opcode has 16 bits, and each
of the three operands has 8 bits. Every instruction begins at an even address, so byte 5 is unused.
The function `step` executes one instruction. It reads the opcode and selects the case for it:
```
| .natMul => prim2 k Prims.natMul
```
The function `prim2` executes any instruction that computes a result from two inputs. Here, it reads
the stack slots 0 and 1, calls the C function for `Nat.mul` with their contents and stores the
result in stack slot 2. Then `k` executes the rest of the bytecode, which starts at byte 6.

Most functions have at most 256 stack slots, so 8 bits are enough for the index of a stack slot. A
larger function can contain the instruction `300 := natMul 0 1`. The number 300 needs more than 8
bits, so the opcode `wide` is in front of the instruction, and all its operands have 32 bits:
```
byte     0     2       4    8    12   16
content  wide  natMul  300  0    1    (next instruction)
```
When `step` reads the opcode `wide`, it selects the case for `natMul` as before, but this time
`prim2` reads operands with 32 bits.

The state of the interpreter between two instructions is an `Activation`. It consists of the stack
frame, the position in the bytecode and the constant pool of the running function, and of the stack
frame of the function that C++ called. `run` executes `step` until this function returns.
-/

namespace Lean.Compiler.Bytecode.Loop

open IR (StackFrame Obj)
open Bytecode.Runtime

set_option autoImplicit false

/--
The opcodes. The following list describes the instructions with their operands. We write
* `d` for the stack slot that receives the result. In `d := mov x`, the first operand is `d`, and
  the second one is `x`,
* `x`, `y` and `x₁ … xₘ` for the stack slots of inputs,
* `n`, `tag`, `size` and `arity` for numbers,
* `c` for an index into the constant pool,
* `i` for an index into the table of evaluated constants (see `ThreadContext`),
* `f` for an index into the function table,
* `t` for a jump target.

An operand has 8 bits, or 32 bits if the opcode `wide` is in front of the instruction. There are two
exceptions:
* `f` and `i` always have 32 bits. They are the last operand.
* `t` always has 16 bits. It is the first operand. It contains the distance from the opcode of the
  jump to the target. The distance counts units of two bytes and is negative for a target in front
  of the jump.

Some instructions refer to a *site*. This is a C++ record with the name of a declaration that C++
finds only during execution.

Copies and constants:
* `d := mov x`, `d := movi n`, `d := movk c`: Stores the content of `x`, the number `n` or the
  constant `c`.
* `d := ldconst c i`: Stores the value of a Lean constant. The value is in the entry `i` of the
  table of evaluated constants. If it is not there yet, C++ computes it. The constant `c` is the
  address of the site.

Objects:
* `d := load64 x n`, …, `d := load8 x n`: Reads the field of the object `x` that begins `n` bytes
  after the start of the object. For the object field 0, `n` is 8.
* `store64 x n y`, …, `store8 x n y`: Writes `y` to the same place.
* `d := proj_inc x n`: Does `d := load64 x n` and then `inc d`.
* `d := alloc_ctor tag n size`: Allocates a constructor object with `n` object fields and `size`
  bytes of other data.
* `d := ctor1 tag size x₁`, …, `ctor8`: Allocates a constructor object with the fields `x₁ … xₘ`.
* `d := reset x n`: If `x` is the only reference to its object, releases the `n` object fields and
  stores the object. Otherwise releases `x` and stores the tagged scalar 0.
* `d := reuse1 x tag size x₁`, …, `reuse8`: Does the same as `ctor1`, …, `ctor8`, but uses the
  memory of the object in `x`, which is the result of `reset`. If `x` contains the tagged scalar 0,
  new memory is allocated.
* `d := reuse_n x tag size n`: The same for `n` object fields, which later instructions store.
* `inc x`, `inc_n x n`, `dec x`: Changes the reference count of `x`, unless `x` is a tagged scalar.
* `inc_ref x`, `inc_ref_n x n`, `dec_ref x`: The same, if `x` is known to be a heap object.
* `del x`, `set_tag x tag`, `d := is_shared x`: The λRC instructions with these names.
* `d := box x`, `d := unbox x`, … : Converts between a scalar and its representation as an object.

Control flow:
* `jmp t`: Continues at `t`.
* `br_eq t x n`: Continues at `t` if `x` contains the scalar `n`.
* `br_tag_eq t x n`: Continues at `t` if `n` is the constructor index of the object `x`.
* `jmp_mov2 t d₁ d₂ x₁ x₂`, and in the same way `jmp_mov1`, …, `jmp_mov8`: Copies `x₁` to `d₁` and
  `x₂` to `d₂` in parallel and continues at `t`.
* `far_jmp t`, `far_br_eq t x n`, `far_br_tag_eq t x n`, `far_jmp_mov1`, …, `far_jmp_mov8`: The same
  for a distance that does not fit in 16 bits. Here `t` is an index into the constant pool, and the
  constant is the distance.
* `wide`: Executes the instruction after it, whose operands have 32 bits.
* `ret x`, `reti n`: Returns the content of `x` or the number `n`.
* `unreachable`: Throws an exception.

Calls:
* `d := pcall1 x₁ f`, …, `pcall8`: Calls the bytecode function `f` with the arguments `x₁ … xₘ`.
* `d := pcall_n x n f`: Calls `f` with the contents of `n` consecutive stack slots, starting at `x`.
* `tailcall f`: Continues with `f` in the current stack frame, which contains the arguments.
* `tailcall_mov2 d₁ d₂ x₁ x₂ f`, and in the same way `tailcall_mov1`, …, `tailcall_mov8`: Copies as
  `jmp_mov2` does, and then does `tailcall f`.
* `d := ncall1 x₁ c`, …, `ncall12`: Calls the native function whose address is the constant `c`. The
  arguments and the result are objects.
* `d := site_call c`: Lets C++ perform the application that the site at the address `c` describes.
* `d := papply_1 x x₁`, …, `papply_4`: Applies the closure `x` to the arguments `x₁ … xₘ`.
* `d := apply_n x n y`: Applies `x` to the contents of `n` consecutive stack slots, starting at `y`.
* `d := alloc_closure arity n c`: Allocates a closure with `n` captured arguments for the C function
  whose address is the constant `c`.
* `set_ctx x f`: Stores a `ClosureContext` for the function `f` in the closure `x`. In this
  instruction, `f` is a tagged scalar.
* `link`: Lowers the called function and continues with its bytecode.
* `check_memory`: Throws an exception if the process exceeds its memory limit.

Every other opcode is named after a C function of the runtime. For example, `d := natAdd x y` stores
`lean_nat_add(x, y)`.

The order of the opcodes matters in four places:
* `link` is 0. C++ fills the function table with zeros when it allocates it, so each entry contains
  the instruction `link`.
* `pcall1` to `pcall8` are consecutive, and so is every other numbered family. Lowering computes the
  opcode `pcall3` as `pcall1 + 2`.
* The jumps from `jmp` to `jmp_mov8` are consecutive, and the far jumps follow in the same order.
  Lowering computes the opcode of the far jump for `br_eq` as `br_eq + (far_jmp - jmp)`.
* The loads and the stores are in the order of `Width`. Lowering computes the opcode `load16` as
  `load64 + 2`, because `b2` has the index 2 in `Width`.
-/
public inductive Op where
  | link | wide | mov | movi | movk | load64 | load32 | load16 | load8 | store64 | store32 | store16
  | store8 | proj_inc | alloc_ctor | set_tag | reset | inc | inc_n | inc_ref | inc_ref_n | dec
  | dec_ref | del | is_shared | box | unbox | unbox8 | unbox16
  | jmp | br_eq | br_tag_eq | jmp_mov1 | jmp_mov2 | jmp_mov3 | jmp_mov4 | jmp_mov5 | jmp_mov6
  | jmp_mov7 | jmp_mov8
  | far_jmp | far_br_eq | far_br_tag_eq | far_jmp_mov1 | far_jmp_mov2 | far_jmp_mov3 | far_jmp_mov4
  | far_jmp_mov5 | far_jmp_mov6 | far_jmp_mov7 | far_jmp_mov8
  | ret | reti | unreachable | check_memory | tailcall | pcall1 | pcall2 | pcall3 | pcall4 | pcall5
  | pcall6 | pcall7 | pcall8 | pcall_n | papply_1 | papply_2 | papply_3 | papply_4 | apply_n
  | alloc_closure | set_ctx | ldconst | site_call | tailcall_mov1 | tailcall_mov2 | tailcall_mov3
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

/--
The number of inputs of an opcode that is named after a C function. Erased parameters and
parameters of type `void` do not count.
-/
@[inline] public def Op.primArity : Op → Nat
  | .mov | .uint32ToNat | .unboxUInt64 | .boxUInt64 | .arrayGetSize | .stringLength | .usizeOfNat
  | .usizeToNat | .arrayEnsureExclusive => 1
  | .arrayGetBorrowed | .arrayUSet | .arraySet | .arraySwap | .arrayFSet
  | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec => 3
  | _ => 2

/--
Whether the opcode consumes a reference to its input `i`. The inputs are numbered from 0, including
scalars. For example, input 1 of `arrayUSet` is the index.
-/
public def Op.consumes (op : Op) (i : Nat) : Bool :=
  match op with
  | .arrayUSet | .arraySet | .arrayFSet | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec =>
    i != 1
  | .arraySwap | .arrayEnsureExclusive => i == 0
  | _ => false

/--
The number at the end of an opcode. For example, `pcall .a3` executes `pcall3`. This is an inductive
type, so that the compiler can evaluate a `match` on it when it inlines `pcall .a3`. The machine
code of `pcall3` therefore contains no loop over the arguments.
-/
inductive Arity where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

@[extern c inline "#1"] opaque Op.ofCode (c : UInt16) : Op

/-! ## Operands of the current instruction -/

@[inline] def getFrame : BytecodeInterpM StackFrame := return (← read).frame
/-- The operand `i`, counted from 0. -/
@[inline] def opnd (i : Nat) : BytecodeInterpM UInt64 := return (← read).ip.opnd (← read).wide i
@[inline] def opndUSize (i : Nat) : BytecodeInterpM USize :=
  return (← read).ip.opndUSize (← read).wide i
/-- The operand that always has 32 bits. It follows `n` other operands. -/
@[inline] def opnd32 (n : Nat) : BytecodeInterpM UInt64 :=
  return (← read).ip.opnd32 (← read).wide n
/-- The position of the next instruction, if this one has `n` operands. -/
@[inline] def nextIp (n : Nat) : BytecodeInterpM CodePtr := return (← read).ip.next (← read).wide n
/-- The position of the next instruction, if this one has `n` operands and then one for `opnd32`. -/
@[inline] def nextIp32 (n : Nat) : BytecodeInterpM CodePtr :=
  return (← read).ip.next32 (← read).wide n
/-- The content of the stack slot whose index is operand `i`. -/
@[inline] def arg (i : Nat) : BytecodeInterpM UInt64 := do
  (← getFrame).getSlot (← opndUSize i)
@[inline] def obj (i : Nat) : BytecodeInterpM Obj := return .ofBits (← arg i)
/-- The entry `i` of the constant pool. -/
@[inline] def const (i : UInt64) : BytecodeInterpM UInt64 := return (← read).pool.get i

/-!
## Continuing with the next instruction

The code for almost every instruction chooses the next instruction and then calls `k`. `run` passes
itself for `k`, so `k` executes the rest of the bytecode. All calls of `k` are tail calls. The C
compiler turns them into jumps, and the C stack does not grow.
-/

variable (k : BytecodeInterpM UInt64)

/-- Continues in the stack frame `frame` at the instruction `ip`. -/
@[macro_inline] def goto (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) :
    BytecodeInterpM UInt64 :=
  withReader (fun a => { a with frame, ip, pool }) k
/-- Continues in the running function at the instruction `ip`. -/
@[macro_inline] def continueAt (ip : CodePtr) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip }) k
/-- Continues with the next instruction. The current one has `n` operands. -/
@[macro_inline] def next (n : Nat) : BytecodeInterpM UInt64 := do continueAt k (← nextIp n)
/-- Continues at the target of the current instruction, which is a jump. -/
@[macro_inline] def jump (far : Bool) : BytecodeInterpM UInt64 := do
  let { ip, pool, .. } ← read
  continueAt k (ip.target pool far)
/--
Stores the result `v` and continues with the next instruction. The current one has `n` operands, and
operand 0 is the stack slot for the result.
-/
@[macro_inline] def put (n : Nat) (v : UInt64) : BytecodeInterpM UInt64 := do
  (← getFrame).setSlot (← opndUSize 0) v
  next k n
/--
Continues with the first instruction of `f`. The arguments of `f` are in the first stack slots of
`frame`.
-/
@[macro_inline] def enter (frame : StackFrame) (f : BytecodeFn) : BytecodeInterpM UInt64 := do
  goto k frame (← f.code) (← f.pool)
/--
Calls `f`, whose arguments are already in `calleeFrame`. When `f` returns, the caller continues at
`next`. Operand 0 of the current instruction is the stack slot for the result.
-/
@[macro_inline] def call (f : BytecodeFn) (next : CodePtr) : BytecodeInterpM UInt64 := do
  let { frame, ip, wide, pool, .. } ← read
  let callee ← calleeFrame
  checkStack callee
  callee.setCaller { frame, pool, ip := next, dst := ip.opndUSize wide 0 }
  enter k callee f

/-- Runs `f 0`, …, `f (m - 1)`, where `m ≤ 8`. -/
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

/--
Executes a conditional jump with the operands `t x n`. It jumps if `test v n` returns `true`, where
`v` is the content of the stack slot `x`.
-/
@[macro_inline] def branch (far : Bool) (test : UInt64 → UInt64 → BytecodeInterpM Bool) :
    BytecodeInterpM UInt64 := do
  let { ip, wide, .. } ← read
  let args := ip.skip
  if ← test (← (← getFrame).getSlot (args.opndUSize wide 0)) (args.opnd wide 1) then jump k far
  else continueAt k (args.next wide 2)

/--
Returns `v` from the running function. If C++ called this function, the loop ends with the result
`v`. Otherwise the caller continues.
-/
@[macro_inline] def ret (v : UInt64) : BytecodeInterpM UInt64 := do
  let frame ← getFrame
  if frame == (← read).base then return v
  else
    let c ← frame.caller
    c.frame.setSlot c.dst v
    goto k c.frame c.ip c.pool

/--
Copies one argument to the stack frame of the callee. Operand `i₀ + i` is the stack slot that
contains the argument, and `n + i` is the index of the parameter.
-/
@[macro_inline] def storeArg (n : USize) (i₀ i : Nat) : BytecodeInterpM Unit := do
  (← calleeFrame).setSlot (n + i.toUSize) (← arg (i₀ + i))

/-- Executes `d := pcall⟨m⟩ x₁ … xₘ f`. -/
@[macro_inline] def pcall (m : Arity) : BytecodeInterpM UInt64 := do
  forN m (storeArg 0 1)
  call k (.ofIndex (← opnd32 (1 + m.toNat))) (← nextIp32 (1 + m.toNat))

/--
Executes `d := papply_⟨m⟩ x x₁ … xₘ`, which consumes the closure `x`. If `closureFn?` finds the
bytecode function for this application, then the loop calls the function itself. Otherwise the
runtime applies the closure.
-/
@[macro_inline] def papply (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← obj 1
  if let some fn ← closureFn? f m.toNat.toUSize then
    let n ← unpackClosure f (← calleeFrame)
    forN m (storeArg n 2)
    call k fn (← nextIp (2 + m.toNat))
  else
    let v ← match m with
      | .a1 => do (apply1 f.bits (← arg 2)).run
      | .a2 => do (apply2 f.bits (← arg 2) (← arg 3)).run
      | .a3 => do (apply3 f.bits (← arg 2) (← arg 3) (← arg 4)).run
      | _ => do (apply4 f.bits (← arg 2) (← arg 3) (← arg 4) (← arg 5)).run
    put k (2 + m.toNat) v

/--
Copies one field to the object `o`. Operand `i₀ + i` is the stack slot that contains field `i`.
-/
@[macro_inline] def storeField (o : Obj) (i₀ i : Nat) : BytecodeInterpM Unit := do
  o.setField i (← obj (i₀ + i))

/--
Stores the `m` object fields of `o` and then stores `o` as the result. The stack slots of the fields
are the last operands of the instruction, starting at operand `i₀`.
-/
@[macro_inline] def setFields (m : Arity) (i₀ : Nat) (o : Obj) : BytecodeInterpM UInt64 := do
  forN m (storeField o i₀)
  put k (i₀ + m.toNat) o.bits

/-- Executes `d := ctor⟨m⟩ tag size x₁ … xₘ`. -/
@[macro_inline] def ctor (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 3 (← Obj.allocCtor (← opnd 1) m.toNat.toUInt64 (← opnd 2))

/--
Returns the memory for an object with `m` object fields and the constructor index `tag`. The first
four operands of the instruction are `d`, `x`, `tag` and `size`, where `x` contains the result of
`reset`:
* If `x` contains an object, its memory is used again.
* If `x` contains the tagged scalar 0, a new object is allocated.
-/
@[macro_inline] def reuseCell (m : UInt64) : BytecodeInterpM Obj := do
  let o ← obj 1
  let tag ← opnd 2
  if o.isScalar then Obj.allocCtor tag m (← opnd 3)
  else
    o.setTag tag
    return o

/-- Executes `d := reuse⟨m⟩ x tag size x₁ … xₘ`. -/
@[macro_inline] def reuse (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 4 (← reuseCell m.toNat.toUInt64)

/-- Executes `jmp_mov⟨m⟩ t d₁ … dₘ x₁ … xₘ` or `far_jmp_mov⟨m⟩`. -/
@[macro_inline] def jmpMov (far : Bool) (m : Arity) : BytecodeInterpM UInt64 := do
  let { ip, wide, .. } ← read
  moveSlots (← getFrame) ip.skip wide m.toNat.toUSize
  jump k far
/-- Executes `tailcall_mov⟨m⟩ d₁ … dₘ x₁ … xₘ f`. -/
@[macro_inline] def tailcallMov (m : Arity) : BytecodeInterpM UInt64 := do
  let { ip, wide, .. } ← read
  moveSlots (← getFrame) ip wide m.toNat.toUSize
  enter k (← getFrame) (.ofIndex (← opnd32 (2 * m.toNat)))

/-- Executes `d := ncall⟨m⟩ x₁ … xₘ c`. -/
@[macro_inline] def ncall (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← const (← opnd (1 + m.toNat))
  let frame ← getFrame
  let { ip, wide, .. } ← read
  let call := match m with
    | .a1 => ncall1 f frame ip wide | .a2 => ncall2 f frame ip wide
    | .a3 => ncall3 f frame ip wide | .a4 => ncall4 f frame ip wide
    | .a5 => ncall5 f frame ip wide | .a6 => ncall6 f frame ip wide
    | .a7 => ncall7 f frame ip wide | .a8 => ncall8 f frame ip wide
    | .a9 => ncall9 f frame ip wide | .a10 => ncall10 f frame ip wide
    | .a11 => ncall11 f frame ip wide | .a12 => ncall12 f frame ip wide
  put k (2 + m.toNat) (← call.run)

/--
Executes an instruction `d := op x` that stores `f x` in `d`. The following definitions do the same
for more inputs and for functions on other types.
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

/--
Executes the current instruction. If its opcode is `wide`, then `onWide` executes the instruction.
Then `k` executes the rest of the bytecode.
-/
@[macro_inline] def stepWith (onWide : BytecodeInterpM UInt64) : BytecodeInterpM UInt64 := do
  match Op.ofCode (← read).ip.opcode with
  | .wide => onWide
  | .mov => put k 2 (← arg 1)
  | .movi => put k 2 (← opnd 1)
  | .movk => put k 2 (← const (← opnd 1))
  | .load64 => put k 3 (← (← obj 1).load .b8 (← opndUSize 2)).bits
  | .load32 => put k 3 (← (← obj 1).load .b4 (← opndUSize 2)).bits
  | .load16 => put k 3 (← (← obj 1).load .b2 (← opndUSize 2)).bits
  | .load8 => put k 3 (← (← obj 1).load .b1 (← opndUSize 2)).bits
  | .store64 => (← obj 0).store .b8 (← opndUSize 1) ⟨← arg 2⟩; next k 3
  | .store32 => (← obj 0).store .b4 (← opndUSize 1) ⟨← arg 2⟩; next k 3
  | .store16 => (← obj 0).store .b2 (← opndUSize 1) ⟨← arg 2⟩; next k 3
  | .store8 => (← obj 0).store .b1 (← opndUSize 1) ⟨← arg 2⟩; next k 3
  | .proj_inc =>
    let v ← (← obj 1).load .b8 (← opndUSize 2)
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
  | .jmp => jump k false
  | .br_eq => branch k false fun v n => return v == n
  | .br_tag_eq => branch k false fun v n => return (← (Obj.ofBits v).tag) == n
  | .jmp_mov1 => jmpMov k false .a1 | .jmp_mov2 => jmpMov k false .a2
  | .jmp_mov3 => jmpMov k false .a3 | .jmp_mov4 => jmpMov k false .a4
  | .jmp_mov5 => jmpMov k false .a5 | .jmp_mov6 => jmpMov k false .a6
  | .jmp_mov7 => jmpMov k false .a7 | .jmp_mov8 => jmpMov k false .a8
  | .far_jmp => jump k true
  | .far_br_eq => branch k true fun v n => return v == n
  | .far_br_tag_eq => branch k true fun v n => return (← (Obj.ofBits v).tag) == n
  | .far_jmp_mov1 => jmpMov k true .a1 | .far_jmp_mov2 => jmpMov k true .a2
  | .far_jmp_mov3 => jmpMov k true .a3 | .far_jmp_mov4 => jmpMov k true .a4
  | .far_jmp_mov5 => jmpMov k true .a5 | .far_jmp_mov6 => jmpMov k true .a6
  | .far_jmp_mov7 => jmpMov k true .a7 | .far_jmp_mov8 => jmpMov k true .a8
  | .ret => ret k (← arg 0)
  | .reti => ret k (← opnd 0)
  | .unreachable => unreachable
  | .check_memory => checkMemory; next k 0
  | .tailcall => enter k (← getFrame) (.ofIndex (← opnd32 0))
  | .pcall1 => pcall k .a1 | .pcall2 => pcall k .a2 | .pcall3 => pcall k .a3
  | .pcall4 => pcall k .a4 | .pcall5 => pcall k .a5 | .pcall6 => pcall k .a6
  | .pcall7 => pcall k .a7 | .pcall8 => pcall k .a8
  | .pcall_n =>
    copySlots (← calleeFrame) (← getFrame) (← opndUSize 1) (← opnd 2)
    call k (.ofIndex (← opnd32 3)) (← nextIp32 3)
  | .apply_n =>
    put k 4 (← (applyN (← arg 1) (← opnd 2) (← getFrame) (← opndUSize 3)).run)
  | .papply_1 => papply k .a1 | .papply_2 => papply k .a2
  | .papply_3 => papply k .a3 | .papply_4 => papply k .a4
  | .alloc_closure =>
    put k 4 (← Obj.allocClosure (← const (← opnd 3)) (← opnd 1) (← opnd 2)).bits
  | .set_ctx =>
    let t ← threadContext
    let index ← opnd32 1
    setClosureContext (← obj 0)
      { index, decl := ← (BytecodeFn.ofIndex (index >>> 1)).decl, env := t.env, opts := t.opts }
    continueAt k (← nextIp32 1)
  | .ldconst =>
    let t ← threadContext
    let i ← opnd32 2
    let v ← if ← t.isLoaded i then t.constant i else (loadConst (← const (← opnd 1))).run
    (← getFrame).setSlot (← opndUSize 0) v
    continueAt k (← nextIp32 2)
  | .link =>
    let f := BytecodeFn.ofLink (← read).ip
    link (← getFrame) f
    enter k (← getFrame) f
  | .site_call => put k 2 (← (siteCall (← getFrame) (← const (← opnd 1))).run)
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

/--
Executes the current instruction. Then `k` executes the rest of the bytecode. The compiler generates
the machine code of each instruction twice: for operands with 8 bits, and for operands with 32 bits
after the opcode `wide`.
-/
@[macro_inline] def step : BytecodeInterpM UInt64 :=
  stepWith k <| withReader (fun a => { a with ip := a.ip.skip, wide := true }) <|
    stepWith k do return ← unreachable

/--
Executes bytecode until the function with the stack frame `base` returns, and returns its result.
`ip` is the current instruction. The other parameters are the current stack frame and constant pool.
-/
@[export lean_bc_run]
partial def run (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) (base : StackFrame) :
    BaseIO UInt64 :=
  step (fun a => run a.frame a.ip a.pool a.base) { frame, ip, wide := false, pool, base }

/-- Calls `f` from C++. The arguments are in the first stack slots of `frame`. -/
@[export lean_bc_enter]
def enterFromC (frame : StackFrame) (f : BytecodeFn) : BaseIO UInt64 := do
  checkStack frame
  run frame (← f.code) (← f.pool) frame

end Lean.Compiler.Bytecode.Loop
