/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.Bytecode.Runtime
import Init.Data.Hashable
meta import Init.Meta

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
The function `prim2` executes any instruction that computes a result from two inputs. If `f` is the
C function for the computation, `prim2 k f` is
```
exec k (d := x y) => do (f (← getSlot x) (← getSlot y)).run
```
The list `(d := x y)` gives names to the three operands. Here, `d` is 2, `x` is 0 and `y` is 1. So
the instruction reads the stack slots 0 and 1, calls the C function for `Nat.mul` with their
contents, and stores the result in stack slot 2. `f` returns a `NativeCall`, which describes a call
of a C function, and `run` performs this call. Then `k` executes the rest of the bytecode, which
starts at byte 6.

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

open IR (StackFrame Obj Scalar)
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
* `set_ctx x taggedF`: Stores a `ClosureContext` for a function in the closure `x`. The operand
  `taggedF` has 32 bits and is the index of the function as a tagged scalar. The instruction follows
  `alloc_closure` if the closure is for a bytecode function. Native code can apply such a closure
  too, and then needs the context to start the interpreter.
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
  `load64 + 2`, because `bits16` has the index 2 in `Width`.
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
@[inline] def Arity.toUSize (m : Arity) : USize := m.toNat.toUSize
@[inline] def Arity.toUInt64 (m : Arity) : UInt64 := m.toNat.toUInt64

@[extern c inline "#1"] public opaque Op.ofCode (c : UInt16) : Op

/-! ## Variables of the running function -/

@[inline] def getFrame : BytecodeInterpM StackFrame := return (← read).frame
/-- The content of the stack slot `x`. -/
@[inline] def getSlot (x : UInt64) : BytecodeInterpM UInt64 := do (← getFrame).getSlot x.toUSize
/-- The content of the stack slot that is operand `i` of the list `xs`. -/
@[inline] def getSlotAt (xs : OperandList) (i : USize) : BytecodeInterpM UInt64 :=
  getSlot (xs.get i)
@[inline] def setSlot (d v : UInt64) : BytecodeInterpM Unit := do (← getFrame).setSlot d.toUSize v
/-- The content of the stack slot `x`, which is an object. -/
@[inline] def getObj (x : UInt64) : BytecodeInterpM Obj := return .ofBits (← getSlot x)
/-- The content of the stack slot `x`, which is a scalar. -/
@[inline] def getScalar (x : UInt64) : BytecodeInterpM Scalar := return ⟨← getSlot x⟩
/-- The entry `c` of the constant pool. -/
@[inline] def getConst (c : UInt64) : BytecodeInterpM UInt64 := return (← read).pool.get c

/-!
## Continuing with another instruction

The function for an instruction has a parameter `k`. It chooses the instruction that comes next and
then calls `k`, which executes the rest of the bytecode. `run` passes itself for `k`. All calls of
`k` are tail calls. The C compiler turns them into jumps, and the C stack does not grow.
-/

/-- Continues in the running function at the instruction `ip`. -/
@[inline] def continueAt (k : BytecodeInterpM UInt64) (ip : CodePtr) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip }) k
/--
Continues at the target of the current instruction, which is a jump with the operand `t`. If `far`
is `true`, then `t` is the index of the distance in the constant pool. Otherwise `t` is the
distance.
-/
@[inline] def jump (k : BytecodeInterpM UInt64) (far : Bool) : BytecodeInterpM UInt64 := do
  let { ip, pool, .. } ← read
  continueAt k (ip.target pool far)
/--
Continues with the first instruction of `f`. The arguments of `f` are in the first stack slots of
`frame`.
-/
@[inline] def enter (k : BytecodeInterpM UInt64) (frame : StackFrame) (f : BytecodeFn) :
    BytecodeInterpM UInt64 := do
  let ip ← f.code
  let pool ← f.pool
  withReader (fun a => { a with frame, ip, pool }) k
/--
Calls `f`, whose arguments are already in `calleeFrame`. When `f` returns, its result goes to the
stack slot `d`, and the running function continues at `next`.
-/
@[inline] def enterCallee (k : BytecodeInterpM UInt64) (d : UInt64) (f : BytecodeFn)
    (next : CodePtr) : BytecodeInterpM UInt64 := do
  let { frame, pool, .. } ← read
  let callee ← calleeFrame
  checkStack callee
  callee.setCaller { frame, pool, ip := next, dst := d }
  enter k callee f
/--
Returns `v` from the running function. If C++ called this function, the loop ends with the result
`v`. Otherwise the caller continues.
-/
@[inline] def ret (k : BytecodeInterpM UInt64) (v : UInt64) : BytecodeInterpM UInt64 := do
  let callee ← getFrame
  if callee == (← read).base then return v
  else
    let { frame, ip, pool, dst } ← callee.caller
    frame.setSlot dst.toUSize v
    withReader (fun a => { a with frame, ip, pool }) k

/-!
## Operands of the current instruction

`decode` gives names to the operands of the current instruction. For example, `br_eq t x n` has one
operand with 16 bits, `t`, and two operands with 8 bits, `x` and `n`:
```
decode (t:16 x n) next => e
```
In `e`, the variables `t`, `x` and `n` are the operands, and `next` is the position of the next
instruction. The list has the order of the operands in memory. It contains
* `x` for an operand with 8 bits,
* `n:16` or `f:32` for an operand with 16 or 32 bits, which begins at an even address,
* `xs[m]` for `m` operands with 8 bits, where `xs.get i` is the operand `i`, counted from 0.

Most instructions do something and then continue with the next instruction. For them, we use `exec`:
* `exec k (x n) => e` runs `e` and then continues with `k` at the next instruction.
* `exec k (d := x n:16) => e` also stores the result of `e` in the stack slot `d`. This is the first
  operand in memory, and it has 8 bits.
-/

declare_syntax_cat operand
local syntax ident : operand
local syntax ident noWs ":" noWs num : operand
local syntax ident noWs "[" term "]" : operand
local syntax "decode " "(" operand* ")" (ppSpace ident)? " => " term : term
local syntax "exec " term:max " (" (atomic(ident " := "))? operand* ")" " => " term : term

/-- The first even number that is not less than `n`. -/
@[inline] def alignUp (n : USize) : USize := (n + 1) / 2 * 2

/--
Binds the names in `ops` to the operands that begin `off` bytes after `ip`. The body is `body next`,
where `next` is a term for the position of the next instruction.
-/
meta def bindOperands (ip off : Term) (ops : List (TSyntax `operand))
    (body : Term → MacroM Term) : MacroM Term := do
  match ops with
  | [] => body (← `(CodePtr.advance $ip (alignUp $off)))
  | op :: ops =>
    match op with
    | `(operand| $x:ident) =>
      `(let $x := CodePtr.operand8 $ip $off
        $(← bindOperands ip (← `($off + 1)) ops body))
    | `(operand| $x:ident:16) =>
      `(let $x := CodePtr.operand16 $ip (alignUp $off)
        $(← bindOperands ip (← `(alignUp $off + 2)) ops body))
    | `(operand| $x:ident:32) =>
      `(let $x := CodePtr.operand32 $ip (alignUp $off)
        $(← bindOperands ip (← `(alignUp $off + 4)) ops body))
    | `(operand| $xs:ident[$m]) =>
      `(let $xs := CodePtr.operandList $ip $off
        $(← bindOperands ip (← `($off + Arity.toUSize $m)) ops body))
    | _ => Macro.throwUnsupported

-- The opcode is in the bytes 0 and 1, so the operands begin at byte 2. In `exec k (d := …)`, byte 2
-- contains `d`, and the other operands begin at byte 3.
local macro_rules
  | `(decode ($ops*) $[$next]? => $e) => do
    let e ← bindOperands (← `(ip)) (← `(2)) ops.toList fun next' =>
      match next with
      | some next => `(let $next := $next'; $e)
      | none => pure e
    `(do let ip := (← read).ip; $e:term)
  | `(exec $k ($ops*) => $e) => do
    let e ← bindOperands (← `(ip)) (← `(2)) ops.toList fun next =>
      `(do $e:term; continueAt $k $next)
    `(do let ip := (← read).ip; $e:term)
  | `(exec $k ($_ := $ops*) => $e) => do
    -- `d` is read after `e`, so that the C compiler need not save it when `e` calls a C function.
    let e ← bindOperands (← `(ip)) (← `(3)) ops.toList fun next =>
      `(do setSlot (CodePtr.operand8 ip 2) (← $e:term); continueAt $k $next)
    `(do let ip := (← read).ip; $e:term)

/-! ## Families of instructions -/

/--
Runs `f 0`, …, `f (m - 1)`, where `m ≤ 8`. The compiler inlines `f` at each use only if `f` is a
partial application of an `@[inline]` definition, and not if `f` is a `fun`.
-/
@[inline] def forN (m : Arity) (f : USize → BytecodeInterpM Unit) : BytecodeInterpM Unit :=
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

/-- Executes `d := load⟨w⟩ x n`. -/
@[inline] def load (k : BytecodeInterpM UInt64) (w : IR.Width) : BytecodeInterpM UInt64 :=
  exec k (d := x n:16) => return (← (← getObj x).load w n.toUSize).bits
/-- Executes `store⟨w⟩ x y n`. -/
@[inline] def store (k : BytecodeInterpM UInt64) (w : IR.Width) : BytecodeInterpM UInt64 :=
  exec k (x y n:16) => do (← getObj x).store w n.toUSize (← getScalar y)

/--
Executes a conditional jump `t x n`. It jumps if `test v n` returns `true`, where `v` is the content
of `x`. The function `jump` reads the operand `t`.
-/
@[inline] def branch (k : BytecodeInterpM UInt64) (far : Bool)
    (test : UInt64 → UInt64 → BytecodeInterpM Bool) : BytecodeInterpM UInt64 :=
  decode (_t:16 x n) next => do
    if ← test (← getSlot x) n then jump k far else continueAt k next
/-- Executes `jmp_mov⟨m⟩ t d₁ … dₘ x₁ … xₘ` or `far_jmp_mov⟨m⟩`. -/
@[inline] def jmpMov (k : BytecodeInterpM UInt64) (far : Bool) (m : Arity) :
    BytecodeInterpM UInt64 :=
  decode (_t:16 ds[m] xs[m]) => do
    moveSlots (← getFrame) ds xs m.toUSize
    jump k far
/-- Executes `tailcall_mov⟨m⟩ f d₁ … dₘ x₁ … xₘ`. -/
@[inline] def tailcallMov (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  decode (ds[m] xs[m] f:32) => do
    moveSlots (← getFrame) ds xs m.toUSize
    enter k (← getFrame) (.ofIndex f)

/--
Copies the content of the stack slot that is operand `i` of `xs` to the stack slot `first + i` of
the callee.
-/
@[inline] def storeArg (xs : OperandList) (first i : USize) : BytecodeInterpM Unit := do
  (← calleeFrame).setSlot (first + i) (← getSlotAt xs i)
/-- Executes `d := call⟨m⟩ f x₁ … xₘ`. -/
@[inline] def call (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  decode (d xs[m] f:32) next => do
    forN m (storeArg xs 0)
    enterCallee k d (.ofIndex f) next
/-- Executes `d := ncall⟨m⟩ c x₁ … xₘ`. -/
@[inline] def ncall (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  exec k (d := xs[m] c:16) => do
    let f ← getConst c
    let frame ← getFrame
    let call := match m with
      | .a1 => ncall1 f frame xs | .a2 => ncall2 f frame xs
      | .a3 => ncall3 f frame xs | .a4 => ncall4 f frame xs
      | .a5 => ncall5 f frame xs | .a6 => ncall6 f frame xs
      | .a7 => ncall7 f frame xs | .a8 => ncall8 f frame xs
      | .a9 => ncall9 f frame xs | .a10 => ncall10 f frame xs
      | .a11 => ncall11 f frame xs | .a12 => ncall12 f frame xs
    call.run
/--
Executes `d := apply⟨m⟩ x x₁ … xₘ`, which consumes the closure `x`. If `closureFn?` finds the
bytecode function for this application, then the loop calls the function itself. Otherwise the
runtime applies the closure.
-/
@[inline] def apply (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  decode (d x xs[m]) next => do
    let closure ← getObj x
    if let some f ← closureFn? closure m.toUSize then
      let captured ← unpackClosure closure (← calleeFrame)
      forN m (storeArg xs captured)
      enterCallee k d f next
    else
      let v ← match m with
        | .a1 => do (apply1 closure.bits (← getSlotAt xs 0)).run
        | .a2 => do (apply2 closure.bits (← getSlotAt xs 0) (← getSlotAt xs 1)).run
        | .a3 => do
          (apply3 closure.bits (← getSlotAt xs 0) (← getSlotAt xs 1) (← getSlotAt xs 2)).run
        | _ => do
          (apply4 closure.bits (← getSlotAt xs 0) (← getSlotAt xs 1) (← getSlotAt xs 2)
            (← getSlotAt xs 3)).run
      setSlot d v
      continueAt k next

/-- Copies the stack slot that is operand `i` of `xs` to the object field `i` of `o`. -/
@[inline] def storeField (o : Obj) (xs : OperandList) (i : USize) : BytecodeInterpM Unit := do
  o.setField i (.ofBits (← getSlotAt xs i))
/-- Executes `d := ctor⟨m⟩ tag size x₁ … xₘ`. -/
@[inline] def ctor (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  exec k (d := tag size xs[m]) => do
    let o ← Obj.allocCtor tag m.toUInt64 size
    forN m (storeField o xs)
    return o.bits
/--
Returns the memory for a constructor object with the constructor index `tag`, `m` object fields and
`size` bytes of other data. Here `old` is the result of `reset`:
* If `old` is a heap object, its memory is used again.
* If `old` is the tagged scalar 0, a new object is allocated.
-/
@[inline] def reuseOrAlloc (old : Obj) (tag m size : UInt64) : BytecodeInterpM Obj := do
  if old.isScalar then Obj.allocCtor tag m size
  else
    old.setTag tag
    return old
/-- Executes `d := reuse⟨m⟩ x tag size x₁ … xₘ`. -/
@[inline] def reuse (k : BytecodeInterpM UInt64) (m : Arity) : BytecodeInterpM UInt64 :=
  exec k (d := x tag size xs[m]) => do
    let o ← reuseOrAlloc (← getObj x) tag m.toUInt64 size
    forN m (storeField o xs)
    return o.bits

/--
Executes an instruction `d := op x` that stores `f v` in `d`, where `v` is the content of `x`.
`prim2` and `prim3` do the same for two and three inputs.
-/
@[inline] def prim1 (k : BytecodeInterpM UInt64) (f : UInt64 → NativeCall UInt64) :
    BytecodeInterpM UInt64 :=
  exec k (d := x) => do (f (← getSlot x)).run
@[inline] def prim2 (k : BytecodeInterpM UInt64) (f : UInt64 → UInt64 → NativeCall UInt64) :
    BytecodeInterpM UInt64 :=
  exec k (d := x y) => do (f (← getSlot x) (← getSlot y)).run
@[inline] def prim3 (k : BytecodeInterpM UInt64)
    (f : UInt64 → UInt64 → UInt64 → NativeCall UInt64) : BytecodeInterpM UInt64 :=
  exec k (d := x y z) => do (f (← getSlot x) (← getSlot y) (← getSlot z)).run
/--
Executes an instruction `d := op x y` for a function `f` on `UInt8`. `cmpUInt8` does the same for a
comparison, whose result is 0 or 1. The definitions for the other types are analogous.
-/
@[inline] def binUInt8 (k : BytecodeInterpM UInt64) (f : UInt8 → UInt8 → UInt8) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[inline] def binUInt32 (k : BytecodeInterpM UInt64) (f : UInt32 → UInt32 → UInt32) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[inline] def binUInt64 (k : BytecodeInterpM UInt64) (f : UInt64 → UInt64 → UInt64) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return f a b)
@[inline] def binFloat (k : BytecodeInterpM UInt64) (f : Float → Float → Float) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toBits)
@[inline] def cmpUInt8 (k : BytecodeInterpM UInt64) (f : UInt8 → UInt8 → Bool) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt8 b.toUInt8).toUInt64)
@[inline] def cmpUInt32 (k : BytecodeInterpM UInt64) (f : UInt32 → UInt32 → Bool) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a.toUInt32 b.toUInt32).toUInt64)
@[inline] def cmpUInt64 (k : BytecodeInterpM UInt64) (f : UInt64 → UInt64 → Bool) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f a b).toUInt64)
@[inline] def cmpFloat (k : BytecodeInterpM UInt64) (f : Float → Float → Bool) :
    BytecodeInterpM UInt64 :=
  prim2 k fun a b => .leaf (return (f (.ofBits a) (.ofBits b)).toUInt64)

/-! ## The instructions -/

/-- Executes the current instruction. Then `k` executes the rest of the bytecode. -/
@[macro_inline] def step (k : BytecodeInterpM UInt64) : BytecodeInterpM UInt64 := do
  match Op.ofCode (← read).ip.opcode with
  | .mov => exec k (d := x) => getSlot x
  | .movi => exec k (d := n) => return n
  | .movk => exec k (d := c:16) => getConst c
  | .wide_mov => exec k (d:32 x:32) => do setSlot d (← getSlot x)
  | .wide_movi => exec k (d:32 n:32) => setSlot d n
  | .ldconst => exec k (d := c:16 i:32) => do
    let t ← threadContext
    if ← t.isLoaded i then t.constant i else (loadConst (← getConst c)).run
  | .load64 => load k .bits64 | .load32 => load k .bits32
  | .load16 => load k .bits16 | .load8 => load k .bits8
  | .store64 => store k .bits64 | .store32 => store k .bits32
  | .store16 => store k .bits16 | .store8 => store k .bits8
  | .proj_inc => exec k (d := x n:16) => do
    let field := Obj.ofBits (← (← getObj x).load .bits64 n.toUSize).bits
    field.inc 1
    return field.bits
  | .alloc_ctor => exec k (d := tag n size:16) => return (← Obj.allocCtor tag n size).bits
  | .ctor1 => ctor k .a1 | .ctor2 => ctor k .a2 | .ctor3 => ctor k .a3
  | .ctor4 => ctor k .a4 | .ctor5 => ctor k .a5 | .ctor6 => ctor k .a6
  | .ctor7 => ctor k .a7 | .ctor8 => ctor k .a8
  | .reset => exec k (d := x n) => do
    let o ← getObj x
    if ← o.isExclusive then
      (releaseFields o n).run
      return o.bits
    else
      decRef o
      return Obj.erased.bits
  | .reuse1 => reuse k .a1 | .reuse2 => reuse k .a2 | .reuse3 => reuse k .a3
  | .reuse4 => reuse k .a4 | .reuse5 => reuse k .a5 | .reuse6 => reuse k .a6
  | .reuse7 => reuse k .a7 | .reuse8 => reuse k .a8
  | .reuse_n => exec k (d := x tag n size:16) => do
    return (← reuseOrAlloc (← getObj x) tag n size).bits
  | .inc => exec k (x) => do (← getObj x).inc 1
  | .inc_n => exec k (x n) => do (← getObj x).inc n
  | .inc_ref => exec k (x) => do (← getObj x).incRef 1
  | .inc_ref_n => exec k (x n) => do (← getObj x).incRef n
  | .dec => exec k (x) => do dec (← getObj x)
  | .dec_ref => exec k (x) => do decRef (← getObj x)
  | .del => exec k (x) => do (← getObj x).del
  | .set_tag => exec k (x tag) => do (← getObj x).setTag tag
  | .is_shared => exec k (d := x) => return (!(← (← getObj x).isExclusive)).toUInt64
  | .box => exec k (d := x) => return (← getScalar x).box.bits
  | .unbox => exec k (d := x) => return ((← getSlot x) >>> 1).toUInt32.toUInt64
  | .unbox8 => exec k (d := x) => return ((← getSlot x) >>> 1).toUInt8.toUInt64
  | .unbox16 => exec k (d := x) => return ((← getSlot x) >>> 1).toUInt16.toUInt64
  | .box_float => exec k (d := x) => return (← Obj.boxFloat (← getScalar x)).bits
  | .unbox_float => exec k (d := x) => return (← (← getObj x).unboxFloat).bits
  | .box_float32 => exec k (d := x) => return (← Obj.boxFloat32 (← getScalar x)).bits
  | .unbox_float32 => exec k (d := x) => return (← (← getObj x).unboxFloat32).bits
  | .jmp => jump k (far := false)
  | .br_eq => branch k (far := false) fun v n => return v == n
  | .br_tag_eq => branch k (far := false) fun v n => return (← (Obj.ofBits v).tag) == n
  | .jmp_mov1 => jmpMov k (far := false) .a1
  | .jmp_mov2 => jmpMov k (far := false) .a2
  | .jmp_mov3 => jmpMov k (far := false) .a3
  | .jmp_mov4 => jmpMov k (far := false) .a4
  | .jmp_mov5 => jmpMov k (far := false) .a5
  | .jmp_mov6 => jmpMov k (far := false) .a6
  | .jmp_mov7 => jmpMov k (far := false) .a7
  | .jmp_mov8 => jmpMov k (far := false) .a8
  | .far_jmp => jump k (far := true)
  | .far_br_eq => branch k (far := true) fun v n => return v == n
  | .far_br_tag_eq => branch k (far := true) fun v n => return (← (Obj.ofBits v).tag) == n
  | .far_jmp_mov1 => jmpMov k (far := true) .a1
  | .far_jmp_mov2 => jmpMov k (far := true) .a2
  | .far_jmp_mov3 => jmpMov k (far := true) .a3
  | .far_jmp_mov4 => jmpMov k (far := true) .a4
  | .far_jmp_mov5 => jmpMov k (far := true) .a5
  | .far_jmp_mov6 => jmpMov k (far := true) .a6
  | .far_jmp_mov7 => jmpMov k (far := true) .a7
  | .far_jmp_mov8 => jmpMov k (far := true) .a8
  | .ret => decode (x) => do ret k (← getSlot x)
  | .reti => decode (n) => ret k n
  | .unreachable => unreachable
  | .call1 => call k .a1 | .call2 => call k .a2 | .call3 => call k .a3
  | .call4 => call k .a4 | .call5 => call k .a5 | .call6 => call k .a6
  | .call7 => call k .a7 | .call8 => call k .a8
  | .call_n => decode (d f:32 x:32 n:32) next => do
    copySlots (← calleeFrame) (← getFrame) x.toUSize n
    enterCallee k d (.ofIndex f) next
  | .tailcall => decode (f:32) => do enter k (← getFrame) (.ofIndex f)
  | .tailcall_mov1 => tailcallMov k .a1 | .tailcall_mov2 => tailcallMov k .a2
  | .tailcall_mov3 => tailcallMov k .a3 | .tailcall_mov4 => tailcallMov k .a4
  | .tailcall_mov5 => tailcallMov k .a5 | .tailcall_mov6 => tailcallMov k .a6
  | .tailcall_mov7 => tailcallMov k .a7 | .tailcall_mov8 => tailcallMov k .a8
  | .ncall1 => ncall k .a1 | .ncall2 => ncall k .a2 | .ncall3 => ncall k .a3
  | .ncall4 => ncall k .a4 | .ncall5 => ncall k .a5 | .ncall6 => ncall k .a6
  | .ncall7 => ncall k .a7 | .ncall8 => ncall k .a8 | .ncall9 => ncall k .a9
  | .ncall10 => ncall k .a10 | .ncall11 => ncall k .a11 | .ncall12 => ncall k .a12
  | .site_call => exec k (d := c:16) => do (siteCall (← getFrame) (← getConst c)).run
  | .alloc_closure => exec k (d := arity:16 n:16 c:16) => do
    return (← Obj.allocClosure (← getConst c) arity n).bits
  | .set_ctx => exec k (x taggedF:32) => do
    let t ← threadContext
    let decl ← (BytecodeFn.ofIndex (taggedF >>> 1)).decl
    setClosureContext (← getObj x) { index := taggedF, decl, env := t.env, opts := t.opts }
  | .apply1 => apply k .a1 | .apply2 => apply k .a2
  | .apply3 => apply k .a3 | .apply4 => apply k .a4
  | .apply_n => exec k (d := x n:32 y:32) => do
    (applyN (← getSlot x) n (← getFrame) y.toUSize).run
  | .link =>
    let f := BytecodeFn.ofLink (← read).ip
    link (← getFrame) f
    enter k (← getFrame) f
  | .check_memory => exec k () => checkMemory
  | .nat_add => prim2 k Prims.natAdd | .nat_sub => prim2 k Prims.natSub
  | .nat_dec_eq => prim2 k Prims.natDecEq | .nat_dec_lt => prim2 k Prims.natDecLt
  | .nat_dec_le => prim2 k Prims.natDecLe | .uint32_add => binUInt32 k (· + ·)
  | .uint32_sub => binUInt32 k (· - ·) | .uint32_dec_eq => cmpUInt32 k (· == ·)
  | .uint32_dec_lt => cmpUInt32 k (· < ·) | .uint32_to_nat => prim1 k Prims.uint32ToNat
  | .uint64_dec_eq => cmpUInt64 k (· == ·) | .uint64_dec_lt => cmpUInt64 k (· < ·)
  | .unbox_uint64 => prim1 k Prims.unboxUInt64 | .box_uint64 => prim1 k Prims.boxUInt64
  | .array_get_size => prim1 k Prims.arrayGetSize
  | .array_fget_borrowed => prim2 k Prims.arrayFGetBorrowed
  | .string_length => prim1 k Prims.stringLength | .nat_mul => prim2 k Prims.natMul
  | .nat_mod => prim2 k Prims.natMod | .int_dec_eq => prim2 k Prims.intDecEq
  | .uint32_mul => binUInt32 k (· * ·) | .uint32_shift_right => binUInt32 k (· >>> ·)
  | .uint32_dec_le => cmpUInt32 k (· ≤ ·) | .uint64_add => binUInt64 k (· + ·)
  | .uint64_mul => binUInt64 k (· * ·) | .uint64_xor => binUInt64 k (· ^^^ ·)
  | .uint64_shift_right => binUInt64 k (· >>> ·) | .usize_of_nat => prim1 k Prims.usizeOfNat
  | .array_uget_borrowed => prim2 k Prims.arrayUGetBorrowed | .array_uset => prim3 k Prims.arrayUSet
  | .array_set => prim3 k Prims.arraySet | .array_swap => prim3 k Prims.arraySwap
  | .uint64_sub => binUInt64 k (· - ·) | .uint64_land => binUInt64 k (· &&& ·)
  | .uint64_lor => binUInt64 k (· ||| ·) | .uint64_shift_left => binUInt64 k (· <<< ·)
  | .uint64_dec_le => cmpUInt64 k (· ≤ ·) | .uint64_mix_hash => binUInt64 k mixHash
  | .uint32_land => binUInt32 k (· &&& ·) | .uint32_lor => binUInt32 k (· ||| ·)
  | .uint32_xor => binUInt32 k (· ^^^ ·) | .uint32_shift_left => binUInt32 k (· <<< ·)
  | .uint8_dec_eq => cmpUInt8 k (· == ·) | .uint8_dec_lt => cmpUInt8 k (· < ·)
  | .uint8_dec_le => cmpUInt8 k (· ≤ ·) | .float_add => binFloat k (· + ·)
  | .float_sub => binFloat k (· - ·) | .float_mul => binFloat k (· * ·)
  | .float_div => binFloat k (· / ·) | .float_dec_lt => cmpFloat k (· < ·)
  | .float_dec_le => cmpFloat k (· ≤ ·) | .array_fget => prim2 k Prims.arrayFGet
  | .array_uget => prim2 k Prims.arrayUGet | .array_fset => prim3 k Prims.arrayFSet
  | .usize_to_nat => prim1 k Prims.usizeToNat | .int_add => prim2 k Prims.intAdd
  | .int_sub => prim2 k Prims.intSub | .int_mul => prim2 k Prims.intMul
  | .int_dec_lt => prim2 k Prims.intDecLt | .byte_array_fget => prim2 k Prims.byteArrayFGet
  | .byte_array_uget => prim2 k Prims.byteArrayUGet
  | .string_utf8_get_fast => prim2 k Prims.stringGetFast
  | .string_utf8_next_fast => prim2 k Prims.stringNextFast | .uint8_add => binUInt8 k (· + ·)
  | .uint8_sub => binUInt8 k (· - ·) | .ensure_exclusive_array => prim1 k Prims.arrayEnsureExclusive
  | .array_fset_exclusive_no_dec => prim3 k Prims.arrayFSetExclusiveNoDec
  | .array_uset_exclusive_no_dec => prim3 k Prims.arrayUSetExclusiveNoDec
  | .array_get_borrowed => exec k (d := x y z) => do
    let call ← Prims.arrayGetBorrowed (← getSlot x) (← getSlot y) (← getSlot z)
    call.run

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
