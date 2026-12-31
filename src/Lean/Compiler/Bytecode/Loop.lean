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

We follow the instruction `2 := nat_mul 0 1` of that example. In memory it looks like this:
```
byte     0       2    3    4    5         6
content  nat_mul 2    0    1    (unused)  (next instruction)
```
The operand for the result comes first, directly after the opcode. The opcode has 16 bits, and each
of the three operands has 8 bits. Every instruction begins at an even address, so byte 5 is unused.
The function `step` executes one instruction. It reads the opcode and selects the case for it:
```
| .nat_mul => prim2 k Prims.natMul
```
The function `prim2` executes any instruction that computes a result from two inputs. Here, it reads
the stack slots 0 and 1, calls the C function for `Nat.mul` with their contents and stores the
result in stack slot 2. Then `k` executes the rest of the bytecode, which starts at byte 6.

Eight bits are enough for the stack slots 0 to 255. Few functions have more of them. If the result
goes to stack slot 300, then lowering computes it in a stack slot below 256 and copies it:
```
2 := nat_mul 0 1
300 := wide_mov 2
```
Both operands of `wide_mov` have 32 bits:
```
byte     0         2      6    10
content  wide_mov  300    2    (next instruction)
```
In the same way, an input in a stack slot above 255 is first copied to one below 256.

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

An operand has 8 bits, with these exceptions:
* `c` has 16 bits.
* `f` and `i` have 32 bits.
* `t` has 16 bits. It contains the distance from the opcode of the jump to the target. The distance
  counts units of two bytes and is negative for a target in front of the jump.
* An operand has 16 or 32 bits if the description of the instruction says so.

In memory, the operands with 8 bits come first. If their number is odd, an unused byte follows. Then
come the larger operands. Only `t` is in front of the operands with 8 bits. Apart from that, the
operands have the order of this list. For example, `d := ncall2 c x₁ x₂` has the order `d x₁ x₂` in
memory, then an unused byte and `c`.

Some instructions refer to a *site*. This is a C++ record with the name of a declaration. C++ finds
the declaration by this name when it executes the instruction.

Copies and constants:
* `d := mov x`, `d := movi n`, `d := movk c`: Stores the content of `x`, the number `n` or the
  constant `c`.
* `d := wide_mov x`, `d := wide_movi n`: Does the same as `mov` and `movi`. Here `d`, `x` and `n`
  have 32 bits.
* `d := ldconst c i`: Stores the value of a Lean constant. The value is in the entry `i` of the
  table of evaluated constants. If it is not there yet, C++ computes it. The constant `c` is the
  address of the site.

Objects:
* `d := load64 x n`, …, `d := load8 x n`: Reads the field of the object `x` that begins `n` bytes
  after the start of the object. Here `n` has 16 bits. For the object field 0, it is 8.
* `store64 x y n`, …, `store8 x y n`: Writes `y` to the same place. Here `n` has 16 bits too.
* `d := proj_inc x n`: Does `d := load64 x n` and then `inc d`. Here `n` has 16 bits too.
* `d := alloc_ctor tag n size`: Allocates a constructor object with `n` object fields and `size`
  bytes of other data. Here `size` has 16 bits.
* `d := ctor1 tag size x₁`, …, `ctor8`: Allocates a constructor object with the fields `x₁ … xₘ`.
* `d := reset x n`: If `x` is the only reference to its object, releases the `n` object fields and
  stores the object. Otherwise releases `x` and stores the tagged scalar 0.
* `d := reuse1 x tag size x₁`, …, `reuse8`: Does the same as `ctor1`, …, `ctor8`, but uses the
  memory of the object in `x`, which is the result of `reset`. If `x` contains the tagged scalar 0,
  new memory is allocated.
* `d := reuse_n x tag n size`: The same for `n` object fields, which later instructions store. Here
  `size` has 16 bits.
* `inc x`, `inc_n x n`, `dec x`: Changes the reference count of `x`, unless `x` is a tagged scalar.
* `inc_ref x`, `inc_ref_n x n`, `dec_ref x`: The same, if `x` is known to be a heap object.
* `del x`, `set_tag x tag`, `d := is_shared x`: The λRC instructions with these names.
* `d := box x`, `d := unbox x`, … : Converts between a scalar and its representation as an object.
  `unbox8` and `unbox16` keep only the low 8 or 16 bits, as native code does.

Control flow:
* `jmp t`: Continues at `t`.
* `br_eq t x n`: Continues at `t` if `x` contains the scalar `n`.
* `br_tag_eq t x n`: Continues at `t` if `n` is the constructor index of the object `x`.
* `jmp_mov2 t d₁ d₂ x₁ x₂`, and in the same way `jmp_mov1`, …, `jmp_mov8`: Copies `x₁` to `d₁` and
  `x₂` to `d₂` in parallel and continues at `t`.
* `far_jmp t`, `far_br_eq t x n`, `far_br_tag_eq t x n`, `far_jmp_mov1`, …, `far_jmp_mov8`: The same
  for a distance that does not fit in 16 bits. Here `t` is an index into the constant pool, and the
  constant is the distance.
* `ret x`, `reti n`: Returns the content of `x` or the number `n`.
* `unreachable`: Throws an exception.

Calls:
* `d := call1 f x₁`, …, `call8`: Calls the bytecode function `f` with the arguments `x₁ … xₘ`.
* `d := call_n f x n`: Calls `f` with the contents of `n` consecutive stack slots, starting at `x`.
  Here `x` and `n` have 32 bits.
* `tailcall f`: Continues with `f` in the current stack frame, which contains the arguments.
* `tailcall_mov2 f d₁ d₂ x₁ x₂`, and in the same way `tailcall_mov1`, …, `tailcall_mov8`: Copies as
  `jmp_mov2` does, and then does `tailcall f`.
* `d := ncall1 c x₁`, …, `ncall12`: Calls the native function whose address is the constant `c`. The
  arguments and the result are objects.
* `d := site_call c`: Lets C++ find a function by its name and apply it, fully or partially. The
  constant `c` is the address of the site, which also contains the stack slots of the arguments.
  Lowering uses this instruction in three cases:
  * The function is native and has more than 12 parameters.
  * The function is `extern`, and its native function is missing. A library that is loaded later can
    contain it.
  * Lowering finds no declaration with this name, or the search must wait for another thread.

Closures:
* `d := alloc_closure arity n c`: Allocates a closure with `n` captured arguments for the C function
  whose address is the constant `c`. Here `arity` and `n` have 16 bits. The λRC expression
  `pap g x` becomes this instruction, followed by a `store64` that stores the captured argument `x`.
* `set_ctx x f`: Stores a `ClosureContext` for the function `f` in the closure `x`. In this
  instruction, `f` is a tagged scalar. The instruction follows `alloc_closure` if the closure is
  for a bytecode function. Native code can apply such a closure too, and then needs the context to
  start the interpreter.
* `d := apply1 x x₁`, …, `apply4`: Applies the closure `x` to the arguments `x₁ … xₘ`. The closure
  can be for a native function or a bytecode function.
* `d := apply_n x n y`: Applies `x` to the contents of `n` consecutive stack slots, starting at `y`.
  Here `n` and `y` have 32 bits.

Other instructions:
* `link`: Lowers the called function and continues with its bytecode. Only the function table
  contains this instruction.
* `check_memory`: Throws an exception if the process exceeds its memory limit. If `lean` runs with a
  memory limit (`-M`), every function starts with this instruction.

Every other opcode is named after a C function of the runtime. For example, `d := nat_add x y`
stores `lean_nat_add(x, y)`. The opcodes `float_dec_lt` and `float_dec_le` are named after
`lean_float_decLt` and `lean_float_decLe`.

The order of the opcodes matters in four places:
* `link` is 0. C++ fills the function table with zeros when it allocates it, so each entry contains
  the instruction `link`.
* `call1` to `call8` are consecutive, and so is every other numbered family. Lowering computes the
  opcode `call3` as `call1 + 2`.
* The jumps from `jmp` to `jmp_mov8` are consecutive, and the far jumps follow in the same order.
  Lowering computes the opcode of the far jump for `br_eq` as `br_eq + (far_jmp - jmp)`.
* The loads and the stores are in the order of `Width`. Lowering computes the opcode `load16` as
  `load64 + 2`, because `b2` has the index 2 in `Width`.
-/
public inductive Op where
  | link | wide_mov | wide_movi | mov | movi | movk | load64 | load32 | load16 | load8 | store64
  | store32 | store16 | store8 | proj_inc | alloc_ctor | set_tag | reset | inc | inc_n | inc_ref
  | inc_ref_n | dec | dec_ref | del | is_shared | box | unbox | unbox8 | unbox16
  | jmp | br_eq | br_tag_eq | jmp_mov1 | jmp_mov2 | jmp_mov3 | jmp_mov4 | jmp_mov5 | jmp_mov6
  | jmp_mov7 | jmp_mov8
  | far_jmp | far_br_eq | far_br_tag_eq | far_jmp_mov1 | far_jmp_mov2 | far_jmp_mov3 | far_jmp_mov4
  | far_jmp_mov5 | far_jmp_mov6 | far_jmp_mov7 | far_jmp_mov8
  | ret | reti | unreachable | check_memory | tailcall | call1 | call2 | call3 | call4 | call5
  | call6 | call7 | call8 | call_n | apply1 | apply2 | apply3 | apply4 | apply_n | alloc_closure
  | set_ctx | ldconst | site_call | tailcall_mov1 | tailcall_mov2 | tailcall_mov3 | tailcall_mov4
  | tailcall_mov5 | tailcall_mov6 | tailcall_mov7 | tailcall_mov8 | ctor1 | ctor2 | ctor3 | ctor4
  | ctor5 | ctor6 | ctor7 | ctor8 | reuse1 | reuse2 | reuse3 | reuse4 | reuse5 | reuse6 | reuse7
  | reuse8 | reuse_n | box_float | unbox_float | box_float32 | unbox_float32 | ncall1 | ncall2
  | ncall3 | ncall4 | ncall5 | ncall6 | ncall7 | ncall8 | ncall9 | ncall10 | ncall11 | ncall12
  | nat_add | nat_sub | nat_dec_eq | nat_dec_lt | nat_dec_le | uint32_add | uint32_sub
  | uint32_dec_eq | uint32_dec_lt | uint32_to_nat | uint64_dec_eq | uint64_dec_lt | unbox_uint64
  | box_uint64 | array_get_size | array_get_borrowed | array_fget_borrowed | string_length | nat_mul
  | nat_mod | int_dec_eq | uint32_mul | uint32_shift_right | uint32_dec_le | uint64_add | uint64_mul
  | uint64_xor | uint64_shift_right | usize_of_nat | array_uget_borrowed | array_uset | array_set
  | array_swap | uint64_sub | uint64_land | uint64_lor | uint64_shift_left | uint64_dec_le
  | uint64_mix_hash | uint32_land | uint32_lor | uint32_xor | uint32_shift_left | uint8_dec_eq
  | uint8_dec_lt | uint8_dec_le | float_add | float_sub | float_mul | float_div | float_dec_lt
  | float_dec_le | array_fget | array_uget | array_fset | usize_to_nat | int_add | int_sub | int_mul
  | int_dec_lt | byte_array_fget | byte_array_uget | string_utf8_get_fast | string_utf8_next_fast
  | uint8_add | uint8_sub | ensure_exclusive_array | array_fset_exclusive_no_dec
  | array_uset_exclusive_no_dec
  deriving Inhabited

/--
The number of inputs of an opcode that is named after a C function. Erased parameters and
parameters of type `void` do not count.
-/
@[inline] public def Op.primArity : Op → Nat
  | .mov | .uint32_to_nat | .unbox_uint64 | .box_uint64 | .array_get_size | .string_length
  | .usize_of_nat | .usize_to_nat | .ensure_exclusive_array => 1
  | .array_get_borrowed | .array_uset | .array_set | .array_swap | .array_fset
  | .array_fset_exclusive_no_dec | .array_uset_exclusive_no_dec => 3
  | _ => 2

/--
Whether the opcode consumes a reference to its input `i`. The inputs are numbered from 0, including
scalars. For example, input 1 of `array_uset` is the index.
-/
public def Op.consumes (op : Op) (i : Nat) : Bool :=
  match op with
  | .array_uset | .array_set | .array_fset | .array_fset_exclusive_no_dec
  | .array_uset_exclusive_no_dec =>
    i != 1
  | .array_swap | .ensure_exclusive_array => i == 0
  | _ => false

/--
The number at the end of an opcode. For example, `call .a3` executes `call3`. This is an inductive
type, so that the compiler can evaluate a `match` on it when it inlines `call .a3`. The machine
code of `call3` therefore contains no loop over the arguments.
-/
inductive Arity where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

@[extern c inline "#1"] public opaque Op.ofCode (c : UInt16) : Op

/-! ## Operands of the current instruction -/

@[inline] def getFrame : BytecodeInterpM StackFrame := return (← read).frame
/-- The 8-bit operand `i`, counted from 0. -/
@[inline] def opnd (i : Nat) : BytecodeInterpM UInt64 := return (← read).ip.opnd i
@[inline] def opndUSize (i : Nat) : BytecodeInterpM USize := return (← read).ip.opndUSize i
/-- The 16-bit operand at the position `k` in the tail, after `n` 8-bit operands. -/
@[inline] def opnd16 (n : Nat) (k := 0) : BytecodeInterpM UInt64 := return (← read).ip.opnd16 n k
/-- The 32-bit operand at the position `k` in the tail, after `n` 8-bit operands. -/
@[inline] def opnd32 (n : Nat) (k := 0) : BytecodeInterpM UInt64 := return (← read).ip.opnd32 n k
/--
The position of the next instruction. This one has `n` 8-bit operands and a tail of size `k`, in
units of two bytes.
-/
@[inline] def nextIp (n : Nat) (k := 0) : BytecodeInterpM CodePtr := return (← read).ip.tail n k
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
@[inline] def goto (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) :
    BytecodeInterpM UInt64 :=
  withReader (fun a => { a with frame, ip, pool }) k
/-- Continues in the running function at the instruction `ip`. -/
@[inline] def continueAt (ip : CodePtr) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip }) k
/-- Continues with the next instruction. See `nextIp`. -/
@[inline] def next (n : Nat) (tail := 0) : BytecodeInterpM UInt64 := do
  continueAt k (← nextIp n tail)
/-- Continues at the target of the current instruction, which is a jump. -/
@[inline] def jump (far : Bool) : BytecodeInterpM UInt64 := do
  let { ip, pool, .. } ← read
  continueAt k (ip.target pool far)
/--
Stores the result `v` and continues with the next instruction. Operand 0 is the stack slot for the
result. See `nextIp` for the other parameters.
-/
@[inline] def put (n : Nat) (v : UInt64) (tail := 0) : BytecodeInterpM UInt64 := do
  (← getFrame).setSlot (← opndUSize 0) v
  next k n tail
/--
Continues with the first instruction of `f`. The arguments of `f` are in the first stack slots of
`frame`.
-/
@[inline] def enter (frame : StackFrame) (f : BytecodeFn) : BytecodeInterpM UInt64 := do
  goto k frame (← f.code) (← f.pool)
/--
Calls `f`, whose arguments are already in `calleeFrame`. When `f` returns, the caller continues at
`next`. Operand 0 of the current instruction is the stack slot for the result.
-/
@[inline] def callFn (f : BytecodeFn) (next : CodePtr) : BytecodeInterpM UInt64 := do
  let { frame, ip, pool, .. } ← read
  let callee ← calleeFrame
  checkStack callee
  callee.setCaller { frame, pool, ip := next, dst := ip.opndUSize 0 }
  enter k callee f

/-- Runs `f 0`, …, `f (m - 1)`, where `m ≤ 8`. -/
@[inline] def forN (m : Arity) (f : Nat → BytecodeInterpM Unit) : BytecodeInterpM Unit :=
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
@[inline] def branch (far : Bool) (test : UInt64 → UInt64 → BytecodeInterpM Bool) :
    BytecodeInterpM UInt64 := do
  let args := (← read).ip.skip
  if ← test (← (← getFrame).getSlot (args.opndUSize 0)) (args.opnd 1) then jump k far
  else continueAt k (args.tail 2 0)

/--
Returns `v` from the running function. If C++ called this function, the loop ends with the result
`v`. Otherwise the caller continues.
-/
@[inline] def ret (v : UInt64) : BytecodeInterpM UInt64 := do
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
@[inline] def storeArg (n : USize) (i₀ i : Nat) : BytecodeInterpM Unit := do
  (← calleeFrame).setSlot (n + i.toUSize) (← arg (i₀ + i))

/-- Executes `d := call⟨m⟩ f x₁ … xₘ`. -/
@[inline] def call (m : Arity) : BytecodeInterpM UInt64 := do
  forN m (storeArg 0 1)
  callFn k (.ofIndex (← opnd32 (1 + m.toNat))) (← nextIp (1 + m.toNat) 2)

/--
Executes `d := apply⟨m⟩ x x₁ … xₘ`, which consumes the closure `x`. If `closureFn?` finds the
bytecode function for this application, then the loop calls the function itself. Otherwise the
runtime applies the closure.
-/
@[inline] def apply (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← obj 1
  if let some fn ← closureFn? f m.toNat.toUSize then
    let n ← unpackClosure f (← calleeFrame)
    forN m (storeArg n 2)
    callFn k fn (← nextIp (2 + m.toNat))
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
@[inline] def storeField (o : Obj) (i₀ i : Nat) : BytecodeInterpM Unit := do
  o.setField i (← obj (i₀ + i))

/--
Stores the `m` object fields of `o` and then stores `o` as the result. The stack slots of the fields
are the last operands of the instruction, starting at operand `i₀`.
-/
@[inline] def setFields (m : Arity) (i₀ : Nat) (o : Obj) : BytecodeInterpM UInt64 := do
  forN m (storeField o i₀)
  put k (i₀ + m.toNat) o.bits

/-- Executes `d := ctor⟨m⟩ tag size x₁ … xₘ`. -/
@[inline] def ctor (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 3 (← Obj.allocCtor (← opnd 1) m.toNat.toUInt64 (← opnd 2))

/--
Returns the memory for an object with `m` object fields and `size` bytes of other data. The first
three operands of the instruction are `d`, `x` and `tag`, where `tag` is the constructor index and
`x` contains the result of `reset`:
* If `x` contains an object, its memory is used again.
* If `x` contains the tagged scalar 0, a new object is allocated.
-/
@[inline] def reuseCell (m size : UInt64) : BytecodeInterpM Obj := do
  let o ← obj 1
  let tag ← opnd 2
  if o.isScalar then Obj.allocCtor tag m size
  else
    o.setTag tag
    return o

/-- Executes `d := reuse⟨m⟩ x tag size x₁ … xₘ`. -/
@[inline] def reuse (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 4 (← reuseCell m.toNat.toUInt64 (← opnd 3))

/-- Executes `jmp_mov⟨m⟩ t d₁ … dₘ x₁ … xₘ` or `far_jmp_mov⟨m⟩`. -/
@[inline] def jmpMov (far : Bool) (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots (← getFrame) (← read).ip.skip m.toNat.toUSize
  jump k far
/-- Executes `tailcall_mov⟨m⟩ f d₁ … dₘ x₁ … xₘ`. -/
@[inline] def tailcallMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots (← getFrame) (← read).ip m.toNat.toUSize
  enter k (← getFrame) (.ofIndex (← opnd32 (2 * m.toNat)))

/-- Executes `d := ncall⟨m⟩ c x₁ … xₘ`. -/
@[inline] def ncall (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← const (← opnd16 (1 + m.toNat))
  let frame ← getFrame
  let ip := (← read).ip
  let call := match m with
    | .a1 => ncall1 f frame ip | .a2 => ncall2 f frame ip
    | .a3 => ncall3 f frame ip | .a4 => ncall4 f frame ip
    | .a5 => ncall5 f frame ip | .a6 => ncall6 f frame ip
    | .a7 => ncall7 f frame ip | .a8 => ncall8 f frame ip
    | .a9 => ncall9 f frame ip | .a10 => ncall10 f frame ip
    | .a11 => ncall11 f frame ip | .a12 => ncall12 f frame ip
  put k (1 + m.toNat) (← call.run) (tail := 1)

/--
Executes an instruction `d := op x` that stores `f x` in `d`. The following definitions do the same
for more inputs and for functions on other types.
-/
@[inline] def prim1 (f : UInt64 → NativeCall UInt64) : BytecodeInterpM UInt64 := do
  put k 2 (← (f (← arg 1)).run)
@[inline] def prim2 (f : UInt64 → UInt64 → NativeCall UInt64) : BytecodeInterpM UInt64 := do
  put k 3 (← (f (← arg 1) (← arg 2)).run)
@[inline] def prim3 (f : UInt64 → UInt64 → UInt64 → NativeCall UInt64) :
    BytecodeInterpM UInt64 := do
  put k 4 (← (f (← arg 1) (← arg 2) (← arg 3)).run)
@[inline] def u8 (f : UInt8 → UInt8 → UInt8) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[inline] def u32 (f : UInt32 → UInt32 → UInt32) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[inline] def u64 (f : UInt64 → UInt64 → UInt64) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return f a b)
@[inline] def f64 (f : Float → Float → Float) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toBits)
@[inline] def cmp8 (f : UInt8 → UInt8 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[inline] def cmp32 (f : UInt32 → UInt32 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[inline] def cmp64 (f : UInt64 → UInt64 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a b).toUInt64)
@[inline] def cmpF64 (f : Float → Float → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toUInt64)

/-- Executes the current instruction. Then `k` executes the rest of the bytecode. -/
@[macro_inline] def step : BytecodeInterpM UInt64 := do
  match Op.ofCode (← read).ip.opcode with
  | .wide_mov =>
    let frame ← getFrame
    frame.setSlot (← opnd32 0).toUSize (← frame.getSlot (← opnd32 0 2).toUSize)
    next k 0 (tail := 4)
  | .wide_movi => (← getFrame).setSlot (← opnd32 0).toUSize (← opnd32 0 2); next k 0 (tail := 4)
  | .mov => put k 2 (← arg 1)
  | .movi => put k 2 (← opnd 1)
  | .movk => put k 1 (← const (← opnd16 1)) (tail := 1)
  | .load64 => put k 2 (← (← obj 1).load .b8 (← opnd16 2).toUSize).bits (tail := 1)
  | .load32 => put k 2 (← (← obj 1).load .b4 (← opnd16 2).toUSize).bits (tail := 1)
  | .load16 => put k 2 (← (← obj 1).load .b2 (← opnd16 2).toUSize).bits (tail := 1)
  | .load8 => put k 2 (← (← obj 1).load .b1 (← opnd16 2).toUSize).bits (tail := 1)
  | .store64 => (← obj 0).store .b8 (← opnd16 2).toUSize ⟨← arg 1⟩; next k 2 (tail := 1)
  | .store32 => (← obj 0).store .b4 (← opnd16 2).toUSize ⟨← arg 1⟩; next k 2 (tail := 1)
  | .store16 => (← obj 0).store .b2 (← opnd16 2).toUSize ⟨← arg 1⟩; next k 2 (tail := 1)
  | .store8 => (← obj 0).store .b1 (← opnd16 2).toUSize ⟨← arg 1⟩; next k 2 (tail := 1)
  | .proj_inc =>
    let v ← (← obj 1).load .b8 (← opnd16 2).toUSize
    (Obj.ofBits v.bits).inc 1
    put k 2 v.bits (tail := 1)
  | .alloc_ctor => put k 3 (← Obj.allocCtor (← opnd 1) (← opnd 2) (← opnd16 3)).bits (tail := 1)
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
  | .call1 => call k .a1 | .call2 => call k .a2 | .call3 => call k .a3
  | .call4 => call k .a4 | .call5 => call k .a5 | .call6 => call k .a6
  | .call7 => call k .a7 | .call8 => call k .a8
  | .call_n =>
    copySlots (← calleeFrame) (← getFrame) (← opnd32 1 2).toUSize (← opnd32 1 4)
    callFn k (.ofIndex (← opnd32 1)) (← nextIp 1 6)
  | .apply_n =>
    put k 2 (← (applyN (← arg 1) (← opnd32 2) (← getFrame) (← opnd32 2 2).toUSize).run) (tail := 4)
  | .apply1 => apply k .a1 | .apply2 => apply k .a2
  | .apply3 => apply k .a3 | .apply4 => apply k .a4
  | .alloc_closure =>
    let f ← const (← opnd16 1 2)
    put k 1 (← Obj.allocClosure f (← opnd16 1) (← opnd16 1 1)).bits (tail := 3)
  | .set_ctx =>
    let t ← threadContext
    let index ← opnd32 1
    setClosureContext (← obj 0)
      { index, decl := ← (BytecodeFn.ofIndex (index >>> 1)).decl, env := t.env, opts := t.opts }
    next k 1 (tail := 2)
  | .ldconst =>
    let t ← threadContext
    let i ← opnd32 1 1
    if ← t.isLoaded i then put k 1 (← t.constant i) (tail := 3)
    else put k 1 (← (loadConst (← const (← opnd16 1))).run) (tail := 3)
  | .link =>
    let f := BytecodeFn.ofLink (← read).ip
    link (← getFrame) f
    enter k (← getFrame) f
  | .site_call => put k 1 (← (siteCall (← getFrame) (← const (← opnd16 1))).run) (tail := 1)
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
  | .reuse_n => put k 4 (← reuseCell (← opnd 3) (← opnd16 4)).bits (tail := 1)
  | .box_float => put k 2 (← Obj.boxFloat ⟨← arg 1⟩).bits
  | .unbox_float => put k 2 (← (← obj 1).unboxFloat).bits
  | .box_float32 => put k 2 (← Obj.boxFloat32 ⟨← arg 1⟩).bits
  | .unbox_float32 => put k 2 (← (← obj 1).unboxFloat32).bits
  | .ncall1 => ncall k .a1 | .ncall2 => ncall k .a2 | .ncall3 => ncall k .a3
  | .ncall4 => ncall k .a4 | .ncall5 => ncall k .a5 | .ncall6 => ncall k .a6
  | .ncall7 => ncall k .a7 | .ncall8 => ncall k .a8 | .ncall9 => ncall k .a9
  | .ncall10 => ncall k .a10 | .ncall11 => ncall k .a11 | .ncall12 => ncall k .a12
  | .nat_add => prim2 k Prims.natAdd | .nat_sub => prim2 k Prims.natSub
  | .nat_dec_eq => prim2 k Prims.natDecEq | .nat_dec_lt => prim2 k Prims.natDecLt
  | .nat_dec_le => prim2 k Prims.natDecLe | .uint32_add => u32 k (· + ·)
  | .uint32_sub => u32 k (· - ·) | .uint32_dec_eq => cmp32 k (· == ·)
  | .uint32_dec_lt => cmp32 k (· < ·) | .uint32_to_nat => prim1 k Prims.uint32ToNat
  | .uint64_dec_eq => cmp64 k (· == ·) | .uint64_dec_lt => cmp64 k (· < ·)
  | .unbox_uint64 => prim1 k Prims.unboxUInt64 | .box_uint64 => prim1 k Prims.boxUInt64
  | .array_get_size => prim1 k Prims.arrayGetSize
  | .array_fget_borrowed => prim2 k Prims.arrayFGetBorrowed
  | .string_length => prim1 k Prims.stringLength | .nat_mul => prim2 k Prims.natMul
  | .nat_mod => prim2 k Prims.natMod | .int_dec_eq => prim2 k Prims.intDecEq
  | .uint32_mul => u32 k (· * ·) | .uint32_shift_right => u32 k (· >>> ·)
  | .uint32_dec_le => cmp32 k (· ≤ ·) | .uint64_add => u64 k (· + ·)
  | .uint64_mul => u64 k (· * ·) | .uint64_xor => u64 k (· ^^^ ·)
  | .uint64_shift_right => u64 k (· >>> ·) | .usize_of_nat => prim1 k Prims.usizeOfNat
  | .array_uget_borrowed => prim2 k Prims.arrayUGetBorrowed
  | .array_uset => prim3 k Prims.arrayUSet
  | .array_set => prim3 k Prims.arraySet
  | .array_swap => prim3 k Prims.arraySwap | .uint64_sub => u64 k (· - ·)
  | .uint64_land => u64 k (· &&& ·) | .uint64_lor => u64 k (· ||| ·)
  | .uint64_shift_left => u64 k (· <<< ·) | .uint64_dec_le => cmp64 k (· ≤ ·)
  | .uint64_mix_hash => u64 k mixHash | .uint32_land => u32 k (· &&& ·)
  | .uint32_lor => u32 k (· ||| ·) | .uint32_xor => u32 k (· ^^^ ·)
  | .uint32_shift_left => u32 k (· <<< ·) | .uint8_dec_eq => cmp8 k (· == ·)
  | .uint8_dec_lt => cmp8 k (· < ·) | .uint8_dec_le => cmp8 k (· ≤ ·)
  | .float_add => f64 k (· + ·) | .float_sub => f64 k (· - ·) | .float_mul => f64 k (· * ·)
  | .float_div => f64 k (· / ·) | .float_dec_lt => cmpF64 k (· < ·)
  | .float_dec_le => cmpF64 k (· ≤ ·) | .array_fget => prim2 k Prims.arrayFGet
  | .array_uget => prim2 k Prims.arrayUGet | .array_fset => prim3 k Prims.arrayFSet
  | .usize_to_nat => prim1 k Prims.usizeToNat | .int_add => prim2 k Prims.intAdd
  | .int_sub => prim2 k Prims.intSub | .int_mul => prim2 k Prims.intMul
  | .int_dec_lt => prim2 k Prims.intDecLt | .byte_array_fget => prim2 k Prims.byteArrayFGet
  | .byte_array_uget => prim2 k Prims.byteArrayUGet
  | .string_utf8_get_fast => prim2 k Prims.stringGetFast
  | .string_utf8_next_fast => prim2 k Prims.stringNextFast | .uint8_add => u8 k (· + ·)
  | .uint8_sub => u8 k (· - ·)
  | .ensure_exclusive_array => prim1 k Prims.arrayEnsureExclusive
  | .array_fset_exclusive_no_dec => prim3 k Prims.arrayFSetExclusiveNoDec
  | .array_uset_exclusive_no_dec => prim3 k Prims.arrayUSetExclusiveNoDec
  | .array_get_borrowed =>
    let call ← Prims.arrayGetBorrowed (← arg 1) (← arg 2) (← arg 3)
    put k 4 (← call.run)

/--
Executes bytecode until the function with the stack frame `base` returns, and returns its result.
`ip` is the current instruction. The other parameters are the current stack frame and constant pool.
-/
@[export lean_bc_run]
partial def run (frame : StackFrame) (ip : CodePtr) (pool : ConstantPool) (base : StackFrame) :
    BaseIO UInt64 :=
  step (fun a => run a.frame a.ip a.pool a.base) { frame, ip, pool, base }

/-- Calls `f` from C++. The arguments are in the first stack slots of `frame`. -/
@[export lean_bc_enter]
def enterFromC (frame : StackFrame) (f : BytecodeFn) : BaseIO UInt64 := do
  checkStack frame
  run frame (← f.code) (← f.pool) frame

end Lean.Compiler.Bytecode.Loop
