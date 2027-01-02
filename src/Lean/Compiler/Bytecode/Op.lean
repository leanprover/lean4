/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Init.Core
public import Lean.Compiler.IR.Basic

/-!
# Opcodes

This module lists the instructions of bytecode. `Lean.Compiler.Bytecode.Lower` emits them, and
`Lean.Compiler.Bytecode.Loop` executes them. The introduction in `Lean.Compiler.Bytecode` explains
bytecode with an example and defines the terms that we use here, such as operand, stack slot and
constant pool.
-/

namespace Lean.Compiler.Bytecode

set_option autoImplicit false

/--
The opcodes. The following list describes the instructions with their operands. We write
* `d` for the stack slot that receives the result. In `d := mov x`, the first operand is `d`, and
  the second one is `x`,
* `x`, `y` and `x₁ … xₘ` for the stack slots of inputs,
* `n`, `tag`, `size` and `arity` for numbers,
* `c` for an index into the constant pool,
* `i` for an index into the table of evaluated constants (see `Runtime.ThreadContext`),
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
* `d := site_call c x n`: Lets C++ find a function by its name and apply it, fully or partially. The
  constant `c` is the address of the site. The arguments are in `n` consecutive stack slots, starting
  at `x`. C++ can change the contents of these stack slots. Here `x` and `n` have 32 bits. Lowering
  uses this instruction in three cases:
  * The function is native and has more than 12 parameters.
  * The function is `extern`, and its native function is missing. A library that is loaded later can
    contain it.
  * Lowering finds no declaration with this name, or the search must wait for another thread.

Closures:
* `d := alloc_closure arity n c`: Allocates a closure with `n` captured arguments for the C function
  whose address is the constant `c`. Here `arity` and `n` have 16 bits. The λRC expression
  `pap g x` becomes this instruction, followed by a `store64` that stores the captured argument `x`.
* `set_ctx x taggedF`: Stores a `Runtime.ClosureContext` for a function in the closure `x`. The
  operand `taggedF` has 32 bits and is the index of the function as a tagged scalar. The instruction
  follows `alloc_closure` if the closure is for a bytecode function. Native code can apply such a
  closure too, and then needs the context to start the interpreter.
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
* The loads and the stores are in the order of `IR.Width`. Lowering computes the opcode `load16` as
  `load64 + 2`, because `bits16` has the index 2 in `IR.Width`.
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
The types of the inputs and of the result, for `mov` and for an opcode that is named after a C
function. Erased parameters and parameters of type `void` are not inputs. The type `object` stands
for every type of objects, and `uint64` also stands for `usize`.
-/
public def Op.signature? : Op → Option (List IR.IRType × IR.IRType)
  | .mov => some ([.uint64], .uint64)
  | .nat_add | .nat_sub | .nat_mul | .nat_mod | .int_add | .int_sub | .int_mul
  | .array_fget_borrowed | .array_fget | .string_utf8_next_fast => some ([.object, .object], .object)
  | .nat_dec_eq | .nat_dec_lt | .nat_dec_le | .int_dec_eq | .int_dec_lt | .byte_array_fget =>
    some ([.object, .object], .uint8)
  | .uint8_add | .uint8_sub | .uint8_dec_eq | .uint8_dec_lt | .uint8_dec_le =>
    some ([.uint8, .uint8], .uint8)
  | .uint32_add | .uint32_sub | .uint32_mul | .uint32_land | .uint32_lor | .uint32_xor
  | .uint32_shift_left | .uint32_shift_right => some ([.uint32, .uint32], .uint32)
  | .uint32_dec_eq | .uint32_dec_lt | .uint32_dec_le => some ([.uint32, .uint32], .uint8)
  | .uint64_add | .uint64_sub | .uint64_mul | .uint64_land | .uint64_lor | .uint64_xor
  | .uint64_shift_left | .uint64_shift_right | .uint64_mix_hash =>
    some ([.uint64, .uint64], .uint64)
  | .uint64_dec_eq | .uint64_dec_lt | .uint64_dec_le => some ([.uint64, .uint64], .uint8)
  | .float_add | .float_sub | .float_mul | .float_div => some ([.float, .float], .float)
  | .float_dec_lt | .float_dec_le => some ([.float, .float], .uint8)
  | .uint32_to_nat => some ([.uint32], .object)
  | .usize_to_nat | .box_uint64 => some ([.uint64], .object)
  | .usize_of_nat | .unbox_uint64 => some ([.object], .uint64)
  | .array_get_size | .string_length | .ensure_exclusive_array => some ([.object], .object)
  | .string_utf8_get_fast => some ([.object, .object], .uint32)
  | .array_uget_borrowed | .array_uget => some ([.object, .uint64], .object)
  | .byte_array_uget => some ([.object, .uint64], .uint8)
  | .array_get_borrowed | .array_set | .array_swap | .array_fset | .array_fset_exclusive_no_dec =>
    some ([.object, .object, .object], .object)
  | .array_uset | .array_uset_exclusive_no_dec => some ([.object, .uint64, .object], .object)
  | _ => none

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

/-- The number that represents the opcode in bytecode. -/
@[extern c inline "(uint16_t)#1"] public opaque Op.toCode (op : Op) : UInt16
/-- The opcode that `c` represents. -/
@[extern c inline "#1"] public opaque Op.ofCode (c : UInt16) : Op

end Lean.Compiler.Bytecode
