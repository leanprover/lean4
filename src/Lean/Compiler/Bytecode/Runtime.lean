/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.IR.Machine
import all Lean.Compiler.IR.Machine
meta import Init.Meta
meta import Init.Data.ToString.Macro
meta import Init.Data.String.Defs

/-!
# Memory and C functions of the interpreter loop

The interpreter loop shares memory with C++. For example, the instruction `1 ← pcall2 0 0 f` from
the introduction in `Lean.Compiler.Bytecode` reads the entry of `f` in the function table, which C++
allocates, and writes to the value stack, where C++ reads the arguments of its own functions.
`Lean.Compiler.IR.Machine` contains the access to stack slots and to objects. This module contains
the access to the rest of the shared memory and the other C functions that the loop calls.

A pointer into this memory is a Lean structure with a private address, for example `CodePtr` or
`BytecodeFn`. The loop can use such a pointer only through the functions of these two modules.
-/

public section

namespace Lean.Compiler.Bytecode.Runtime

open IR

set_option autoImplicit false

/-! ## Bytecode and constant pools -/

/--
The position of an instruction in memory. The functions that read from this memory are pure, because
bytecode does not change after lowering, and C++ does not free the bytecode of a running function.
-/
structure CodePtr where
  private mk ::
  private addr : USize
  deriving Inhabited

private instance : Coe CodePtr USize := ⟨CodePtr.addr⟩

namespace CodePtr

/-!
An instruction consists of a 16-bit opcode and its operands. Usually an operand has 8 bits. After
the opcode `wide`, it has 32 bits, and the parameter `wide` of the following functions is `true`. In
both cases, a last operand that always has 32 bits can follow.

All instructions, and all operands with more than 8 bits, begin at an even address. If the number of
8-bit operands is odd, then an unused byte follows them. The attribute `aligned(2)` permits the C
compiler to read 32 bits from an address that is not a multiple of 4.
-/

@[extern c inline "*(uint16_t *)#1"] opaque opcode (ip : CodePtr) : UInt16
@[extern c inline "(uint64_t)*(uint8_t *)#1"] private opaque ld8 (a : USize) : UInt64
@[extern c inline "({ typedef uint32_t __attribute__((aligned(2))) W_; (uint64_t)*(W_ *)#1; })"]
private opaque ld32 (a : USize) : UInt64
/-- The address after the first `n` operands and the unused byte. -/
@[inline] private def opndsEnd (ip : CodePtr) (wide : Bool) (n : Nat) : USize :=
  match wide with
  | true => ip + (2 + 4 * n.toUSize)
  | false => ip + (2 + (n.toUSize + 1) / 2 * 2)
/-- The operand `i`, counted from 0. -/
@[inline] def opnd (ip : CodePtr) (wide : Bool) (i : Nat) : UInt64 :=
  match wide with
  | true => ld32 (ip + (2 + 4 * i.toUSize))
  | false => ld8 (ip + (2 + i.toUSize))
@[inline] def opndUSize (ip : CodePtr) (wide : Bool) (i : Nat) : USize := (ip.opnd wide i).toUSize
/-- The operand that always has 32 bits. It follows `n` other operands. -/
@[inline] def opnd32 (ip : CodePtr) (wide : Bool) (n : Nat) : UInt64 := ld32 (ip.opndsEnd wide n)
/-- The position of the next instruction, if this one has `n` operands. -/
@[inline] def next (ip : CodePtr) (wide : Bool) (n : Nat) : CodePtr := ⟨ip.opndsEnd wide n⟩
/-- The position of the next instruction, if this one has `n` operands and then one for `opnd32`. -/
@[inline] def next32 (ip : CodePtr) (wide : Bool) (n : Nat) : CodePtr := ⟨ip.opndsEnd wide n + 4⟩
/--
The position two bytes further on. The instruction after the opcode `wide` begins there. In a jump,
the first operand is the distance to the target and has 16 bits. The functions above find the other
operands of the jump from `ip.skip`.
-/
@[inline] def skip (ip : CodePtr) : CodePtr := ⟨ip + 2⟩
/-- The target of a jump. The distance counts units of two bytes from the opcode. -/
@[extern c inline "((size_t)#1 + 2 * (size_t)*(int16_t *)((size_t)#1 + 2))"]
opaque target (ip : CodePtr) : CodePtr

end CodePtr

/-- The constant pool of a bytecode function. -/
structure ConstantPool where
  private mk ::
  private addr : USize

private instance : Coe ConstantPool USize := ⟨ConstantPool.addr⟩

@[extern c inline "((uint64_t *)#1)[#2]"]
opaque ConstantPool.get (pool : ConstantPool) (i : UInt64) : UInt64
/-- The size of the stack frame in bytes, which is entry 0. -/
@[inline] def ConstantPool.frameSize (pool : ConstantPool) : USize := (pool.get 0).toUSize
/-- The target of a far jump. Its first operand is the index of the distance in `pool`. -/
@[extern c inline "((size_t)#1 + 2 * (size_t)(int32_t)((uint64_t *)#2)[*(uint16_t *)((size_t)#1 + 2)])"]
opaque CodePtr.farTarget (ip : CodePtr) (pool : ConstantPool) : CodePtr

/-- The state of the interpreter loop between two instructions. -/
structure Activation where
  /-- The stack frame of the running function. -/
  frame : StackFrame
  /-- The current instruction. -/
  ip : CodePtr
  /-- Whether the operands of the current instruction have 32 bits. -/
  wide : Bool
  /-- The constant pool of the running function. -/
  pool : ConstantPool
  /-- The stack frame of the function that C++ called. The loop ends when this function returns. -/
  base : StackFrame

abbrev BytecodeInterpM := ReaderT Activation BaseIO

private instance : Coe StackFrame USize := ⟨StackFrame.addr⟩

/-- The stack frame for the next call, which starts where the current stack frame ends. -/
@[inline] def calleeFrame : BytecodeInterpM StackFrame :=
  return ⟨(← read).frame + (← read).pool.frameSize⟩

/-!
## The header of the value stack

The first eight words of a value stack do not belong to a stack frame. They are the *header*:
* Word 0 contains an address, the *stack top*. When C++ calls a bytecode function, the new stack
  frame starts at this address.
* Words 1 to 5 are the `ThreadContext`.
* Words 6 and 7 are unused.

The loop finds the header from any stack frame, because the size of a value stack is a power of two
and its address is a multiple of its size. The header therefore has the address of the stack frame
with the low bits set to 0.
-/

/-- The size of a value stack in bytes, minus 1. -/
@[extern c inline "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"]
private opaque stackMask : BaseIO USize
@[inline] private def header (f : StackFrame) : BaseIO USize := return f &&& ~~~(← stackMask)

/--
What the interpreter needs to know about the running thread: the environment, the options and the
*table of evaluated constants*.

This table stores the values of Lean constants, so that the loop can read them without a call of a
C++ function. Each instruction `d ← ldconst c i` for a constant uses the entry `i`, which consists
of a number and a value. The value is valid if the number is equal to `cacheId`, which identifies
the constants that the running interpreter has evaluated. An interpreter for another environment has another `cacheId`, so it ignores these values.

The structure borrows all objects in it.
-/
structure ThreadContext where
  /-- The address of the table of evaluated constants. -/
  private constants : USize
  /-- The number of entries of this table. -/
  private capacity : UInt64
  env : Obj
  opts : Obj
  private cacheId : UInt64

@[inline] def threadContext : BytecodeInterpM ThreadContext := do
  let h ← header (← read).frame
  return { constants := ← ldAddr (h + 8), capacity := ← ld64 (h + 16)
           env := ⟨← ldAddr (h + 24)⟩, opts := ⟨← ldAddr (h + 32)⟩, cacheId := ← ld64 (h + 40) }

namespace ThreadContext

@[inline] private def entry (c : ThreadContext) (i : UInt64) : USize :=
  c.constants + 16 * i.toUSize
/-- Whether the entry `i` of the table of evaluated constants is valid. -/
@[inline] def isLoaded (c : ThreadContext) (i : UInt64) : BaseIO Bool := do
  if i < c.capacity then return (← ld64 (c.entry i)) == c.cacheId else return false
/-- The value of the valid entry `i` of the table of evaluated constants. -/
@[inline] def constant (c : ThreadContext) (i : UInt64) : BaseIO UInt64 := ld64 (c.entry i + 8)

end ThreadContext

/-!
## Calls of C functions

A C function that the loop calls can itself call the interpreter. For example, `lean_dec_ref` can
free an object, this can run a finalizer, and the finalizer can be interpreted code. Then C++ places
a new stack frame at the stack top. The stack top must be the end of the current stack frame at this
time. Otherwise the new stack frame overwrites variables of the running function.

Most C functions, such as `lean_nat_add`, never call the interpreter. The type `NativeCall` records
for each call whether the loop must set the stack top.
-/

/-- A call of a C function. -/
inductive NativeCall (α : Type) where
  /-- The C function never calls the interpreter on this thread. -/
  | leaf (x : BaseIO α)
  /-- The C function can call the interpreter on this thread. -/
  | reentrant (x : BaseIO α)

/--
Performs the call. If the call is reentrant, the end of the current stack frame becomes the stack
top first.
-/
@[inline] def NativeCall.run {α : Type} (c : NativeCall α) : BytecodeInterpM α :=
  match c with
  | .leaf x => x
  | .reentrant x => do
    stAddr (← header (← read).frame) (← calleeFrame)
    x

syntax cParam := ident <|> bracketedBinder
/--
Declares a function in `BaseIO` by a C expression. For example, the command
```
c_fn copyWords (dst src n : USize) : Unit := "…"
```
declares `copyWords : USize → USize → USize → BaseIO Unit`. A parameter without a type, and a
function without a result type, have the type `UInt64`.
-/
local syntax (docComment)? ("private ")? "c_fn " ident (ppSpace colGt cParam)* (" : " ident)?
  " := " str : command
/--
Declares a `NativeCall` by a C expression. For example, the command
```
c_call leaf natAdd a0 a1 := "…"
```
declares `natAdd : UInt64 → UInt64 → NativeCall UInt64`, which is always `leaf`.
-/
local syntax (docComment)? "c_call " ident ident (ppSpace colGt cParam)* (" : " ident)?
  " := " str : command
local macro_rules
  | `($[$doc]? $[private%$p]? c_fn $f $as* $[: $t]? := $code) => do
    let params ← as.mapM fun
      | `(cParam| $a:ident) => `(bracketedBinder| ($a : UInt64))
      | `(cParam| $b:bracketedBinder) => pure b
      | _ => Macro.throwUnsupported
    let t := t.getD (mkIdent ``UInt64)
    let c := mkIdent `c
    if p.isSome then
      `($[$doc]? @[extern $c:ident inline $code] private opaque $f $params* : BaseIO $t)
    else `($[$doc]? @[extern $c:ident inline $code] opaque $f $params* : BaseIO $t)
  | `($[$doc]? c_call $kind $f $as* $[: $t]? := $code) => do
    let args ← as.mapM fun
      | `(cParam| $a:ident) | `(cParam| ($a:ident : $_)) => pure a
      | _ => Macro.throwUnsupported
    let params ← as.mapM fun
      | `(cParam| $a:ident) => `(bracketedBinder| ($a : UInt64))
      | `(cParam| $b:bracketedBinder) => pure b
      | _ => Macro.throwUnsupported
    let t := t.getD (mkIdent ``UInt64)
    let impl := mkIdentFrom f (f.getId ++ `impl)
    let kind := mkIdentFrom kind (``NativeCall ++ kind.getId.eraseMacroScopes)
    `(private c_fn $impl $as* : $t := $code
      $[$doc]? @[inline] def $f $params* : NativeCall $t := $kind ($impl $args*))

/-- Whether `lean_dec_ref` can free the object `o`. -/
private c_fn mayFree (o : Obj) : Bool := "lean_internal_get_rc((lean_object *)#1) <= 1"
private c_fn decRefImpl (o : Obj) : Unit := "(lean_dec_ref((lean_object *)#1), lean_box(0))"
/-- Releases a reference to the heap object `o`. -/
@[inline] def decRef (o : Obj) : BytecodeInterpM Unit := do
  let call : NativeCall Unit :=
    if ← mayFree o then .reentrant (decRefImpl o) else .leaf (decRefImpl o)
  call.run
/-- Releases a reference to `o`, unless `o` is a tagged scalar. -/
@[inline] def dec (o : Obj) : BytecodeInterpM Unit := do
  unless o.isScalar do decRef o
/--
Releases the first `m` fields of the constructor object `o` and replaces them by `lean_box(0)`. Then
the object can be used again or freed.
-/
c_call reentrant releaseFields (o : Obj) m : Unit :=
  "({ for (unsigned i_ = 0; i_ < #2; i_++) \
    lean_ctor_release((lean_object *)#1, i_); lean_box(0); })"

/-!
## The function table

An entry of the function table consists of four words:
* the address of the bytecode,
* the address of the constant pool,
* the instruction `link`,
* the λRC declaration of the function.

At first, the address of the bytecode is the address of the third word. The first call of the
function therefore executes `link`. All threads share the function table.
-/

/-- A bytecode function, given by the address of its entry in the function table. -/
structure BytecodeFn where
  private mk ::
  private addr : USize

private instance : Coe BytecodeFn USize := ⟨BytecodeFn.addr⟩

/-- The binary logarithm of the size of an entry in bytes. -/
private abbrev recordLogSize : USize := 5
private abbrev poolOffset : USize := 8
private abbrev linkOffset : USize := 16
private abbrev declOffset : USize := 24
/-- The number of words of a `ClosureContext`. -/
abbrev closureFixed : USize := 4

/--
Whether C++ and this module agree on the layout of the memory that they share. C++ calls this
function once. The function also checks that the headroom, without the guard, has space for two
stack frames of the maximum size. `IR.Stack` explains why.
-/
@[export lean_bc_layout_matches]
def layoutMatches (headroom guard : UInt64) (record pool link decl fixed : USize) : Bool :=
  headroom == IR.Stack.headroom && record == 1 <<< recordLogSize && pool == poolOffset &&
    link == linkOffset && decl == declOffset && fixed == closureFixed &&
    2 * IR.Stack.maxFrame ≤ headroom - guard

namespace BytecodeFn

@[extern c inline "({ extern char * bc_rt_table; (size_t)(bc_rt_table + #1); })"]
private opaque tableAt (off : USize) : USize
@[extern c inline "__atomic_load_n((size_t *)#1, __ATOMIC_ACQUIRE)"]
private opaque ldAcquire (a : USize) : BaseIO USize
/-- The function with the index `i` in the function table. -/
@[inline] def ofIndex (i : UInt64) : BytecodeFn := ⟨tableAt (i.toUSize <<< recordLogSize)⟩
/-- The function whose entry contains the instruction `link` at `ip`. -/
@[inline] def ofLink (ip : CodePtr) : BytecodeFn := ⟨ip - linkOffset⟩
/--
The first instruction. Call `code` before `pool`. Another thread that executes `link` writes
the address of the constant pool first and the address of the bytecode last. We read
the bytecode first, so we never combine new bytecode with an old address of the constant pool.
-/
@[inline] def code (f : BytecodeFn) : BaseIO CodePtr := return ⟨← ldAcquire f⟩
@[inline] def pool (f : BytecodeFn) : BaseIO ConstantPool := return ⟨← ldAcquire (f + poolOffset)⟩
@[inline] def decl (f : BytecodeFn) : BaseIO Obj := return ⟨← ldAcquire (f + declOffset)⟩

end BytecodeFn

/--
Lowers `f` and enters the bytecode into the function table. The arguments of `f` are in the first
stack slots of `frame`. The C function sets the stack top itself.
-/
c_fn link (frame : StackFrame) (f : BytecodeFn) : Unit :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); lean_box(0); })"

/-!
## Calls of bytecode functions

The last four words of a stack frame are reserved for a `Caller`. Suppose that `g` calls `f`. Then
the stack frame of `f` follows the one of `g`, and the information that `f` needs in order to return
to `g` is directly in front of it:
```
| variables of g | Caller | variables of f | space for a Caller |
^ stack frame of g        ^ stack frame of f
```
If `f` ends with a tail call of `h`, then `h` takes over the stack frame of `f`. The `Caller` in
front of it does not change, so `h` returns directly to `g`.

If C++ calls `f`, there is no `Caller` in front of the stack frame of `f`. The loop recognizes this
stack frame because it is `Activation.base`.
-/

/-- What a function needs in order to continue after a call. -/
structure Caller where
  frame : StackFrame
  pool : ConstantPool
  /-- The instruction after the call. -/
  ip : CodePtr
  /-- The index of the stack slot in `frame` for the result. -/
  dst : USize

/-- The size of a `Caller` in bytes. -/
abbrev callerSize : USize := 32

/-- Stores `c` in front of the stack frame `f`. -/
@[inline] def _root_.Lean.IR.StackFrame.setCaller (f : StackFrame) (c : Caller) : BaseIO Unit := do
  let a := f - callerSize
  stAddr a c.frame
  stAddr (a + 8) c.pool
  stAddr (a + 16) c.ip
  stAddr (a + 24) c.dst
/-- The `Caller` in front of the stack frame `f`. -/
@[inline] def _root_.Lean.IR.StackFrame.caller (f : StackFrame) : BaseIO Caller := do
  let a := f - callerSize
  return { frame := ⟨← ldAddr a⟩, pool := ⟨← ldAddr (a + 8)⟩, ip := ⟨← ldAddr (a + 16)⟩
           dst := ← ldAddr (a + 24) }

/--
Copies `n` stack slots of `src`, starting with stack slot `i`, to the first stack slots of `dst`.
-/
c_fn copySlots (dst src : StackFrame) (i : USize) n : Unit :=
  "(__builtin_memcpy((void *)#1, (uint64_t *)#2 + #3, 8 * #4), lean_box(0))"
/--
Performs the copies of an instruction `ip` with the operands `d₁ … dₘ x₁ … xₘ`, where `m ≤ 8`. It
reads all stack slots `x₁ … xₘ` before it writes to `d₁ … dₘ`, so a stack slot can occur in both
lists.
-/
c_fn moveSlots (f : StackFrame) (ip : CodePtr) (wide : Bool) (m : USize) : Unit :=
  "({ uint64_t * f_ = (uint64_t *)#1; typedef uint32_t __attribute__((aligned(2))) W_; \
    const uint8_t * o_ = (const uint8_t *)(#2 + 2); const W_ * w_ = (const W_ *)o_; uint64_t v_[8]; \
    for (size_t i_ = 0; i_ < #4; i_++) v_[i_] = f_[#3 ? w_[#4 + i_] : o_[#4 + i_]]; \
    for (size_t i_ = 0; i_ < #4; i_++) f_[#3 ? w_[i_] : o_[i_]] = v_[i_]; \
    lean_box(0); })"
private c_fn checkStackAt (f : StackFrame) (mask : USize) headroom : Unit :=
  "({ if (__builtin_expect((#1 & #2) > #2 - #3, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
/--
Throws a stack overflow exception if the value stack has at most `Stack.headroom` bytes after the
start of the stack frame `f`.
-/
@[inline] def checkStack (f : StackFrame) : BaseIO Unit := do
  checkStackAt f (← stackMask) IR.Stack.headroom

/-!
## Closures of bytecode functions

Native code can apply a closure without knowing whether it belongs to a bytecode function. A closure
of a bytecode function therefore points to a C function, the *stub*, which calls the interpreter.
The stub needs to know which function to call, in which environment and with which options. This
information is the `ClosureContext`, and the closure captures it in front of the other arguments.

For example, the partial application `f x` of a function with two parameters is a closure of arity 6
with 5 captured arguments: the four words of the `ClosureContext`, and `x`. Native code that applies
the closure to `y` calls the stub with all six arguments. When the interpreter loop applies the
closure to `y`, it usually does not need the stub: it copies `x` and `y` to a new stack frame and
continues with `f`. `closureFn?` decides whether this is possible.
-/

private c_fn closureArity (f : Obj) : USize := "(size_t)lean_closure_arity((lean_object *)#1)"
private c_fn closureNumFixed (f : Obj) : USize :=
  "(size_t)lean_closure_num_fixed((lean_object *)#1)"
private c_fn closureFun (f : Obj) : USize := "(size_t)lean_closure_fun((lean_object *)#1)"
private c_fn closureArgs (f : Obj) : USize := "(size_t)lean_closure_arg_cptr((lean_object *)#1)"
/--
The address of the stub for closures of the given arity, which is at most 16. The result is 0 if the
arity is less than 5, because a closure of a bytecode function captures the `ClosureContext` and
lacks at least one argument.
-/
private c_fn cstub (arity : USize) : USize :=
  "({ extern void * const bc_cstub_table[]; (size_t)bc_cstub_table[#1]; })"
/--
Frees the closure `f` without releasing the captured arguments after the `ClosureContext`. This
never frees another object, because C++ and the running interpreter also own the objects of the
`ClosureContext`.
-/
private c_fn freeClosure (f : Obj) : Unit :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#1); \
    lean_dec(x_[1]); lean_dec(x_[2]); lean_dec(x_[3]); \
    lean_free_object((lean_object *)#1); lean_box(0); })"
/-- Copies `n` words. -/
private c_fn copyWords (dst src n : USize) : Unit :=
  "(__builtin_memcpy((void *)#1, (void *)#2, 8 * #3), lean_box(0))"
/-- Acquires a reference to each of the `n` values in the array at address `a`. -/
private c_fn incWords (a n : USize) : Unit :=
  "({ for (size_t i_ = 0; i_ < #2; i_++) lean_inc(((lean_object **)#1)[i_]); lean_box(0); })"

/-- The first four captured arguments of a closure of a bytecode function. -/
structure ClosureContext where
  /-- The index in the function table, as a tagged scalar. -/
  index : UInt64
  /-- The λRC declaration of the function. -/
  decl : Obj
  env : Obj
  opts : Obj

@[inline] private def closureContext (f : Obj) : BaseIO ClosureContext := do
  let xs ← closureArgs f
  return { index := ← ld64 xs, decl := ⟨← ldAddr (xs + 8)⟩, env := ⟨← ldAddr (xs + 16)⟩
           opts := ⟨← ldAddr (xs + 24)⟩ }
/-- Stores `c` in the closure `f`, which acquires a reference to each object of `c`. -/
@[inline] def setClosureContext (f : Obj) (c : ClosureContext) : BaseIO Unit := do
  c.decl.inc 1
  c.env.inc 1
  c.opts.inc 1
  let xs ← closureArgs f
  st64 xs c.index
  st64 (xs + 8) c.decl.bits
  st64 (xs + 16) c.env.bits
  st64 (xs + 24) c.opts.bits

/--
The bytecode function that the loop can call to apply the closure `f` to `m` arguments. The result
is `none` unless all of the following conditions hold:
* `f` is a closure of a bytecode function. We recognize it by its stub.
* The arity of `f` is at most 16. Closures with a larger arity have a stub that the table of stubs
  does not contain.
* Only the last `m` arguments are missing.
* `f` captures the environment and the options of the running interpreter.
* The captured index still belongs to the captured declaration. An index can change its declaration
  when C++ removes unused functions from the function table.
-/
@[inline] def closureFn? (f : Obj) (m : USize) : BytecodeInterpM (Option BytecodeFn) := do
  if f.isScalar then return none
  let arity ← closureArity f
  if arity != (← closureNumFixed f) + m || arity > 16 then return none
  if (← closureFun f) != (← cstub arity) then return none
  let c ← closureContext f
  let t ← threadContext
  if c.env != t.env then return none
  if c.opts != t.opts then return none
  let fn := BytecodeFn.ofIndex (c.index >>> 1)
  if c.decl == (← fn.decl) then return some fn else return none

/--
Moves the captured arguments of `f` after the `ClosureContext` to the first stack slots of `callee`,
and returns their number. This consumes `f`, for which `closureFn?` must return a function.
-/
@[inline] def unpackClosure (f : Obj) (callee : StackFrame) : BaseIO USize := do
  let n := (← closureNumFixed f) - closureFixed
  let args := (← closureArgs f) + 8 * closureFixed
  copyWords callee args n
  if ← f.isExclusive then freeClosure f
  else
    incWords args n
    decRefImpl f
  return n

/--
Applies the closure `f` to the contents of `m` stack slots of `frame`, starting with stack slot `i`.
-/
c_call reentrant applyN f m (frame : StackFrame) (i : USize) :=
  "(uint64_t)lean_apply_n((lean_object *)#1, #2, (lean_object **)#3 + #4)"
c_call reentrant apply1 f a0 := "(uint64_t)lean_apply_1((lean_object *)#1, (lean_object *)#2)"
c_call reentrant apply2 f a0 a1 :=
  "(uint64_t)lean_apply_2((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_call reentrant apply3 f a0 a1 a2 :=
  "(uint64_t)lean_apply_3((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4)"
c_call reentrant apply4 f a0 a1 a2 a3 :=
  "(uint64_t)lean_apply_4((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4, (lean_object *)#5)"

/-! ## Other C functions -/

/-- Performs the application `site`. See `Lower.newSite`. -/
c_call reentrant siteCall (frame : StackFrame) site :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); \
    bc_site_call((void *)#2, (uint64_t *)#1); })"
/--
Computes the value of the Lean constant `site` and stores it in the table of evaluated
constants. See `Lower.newConstSite`.
-/
c_call reentrant loadConst site :=
  "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#1); })"
/--
The command `c_ncall m` declares `ncall⟨m⟩ fn frame ip wide`, which calls the native function at the
address `fn` with `m` arguments. The operands 1 to `m` of the instruction `ip` are the stack slots
of the arguments. The arguments and the result are objects.
-/
local macro "c_ncall " m:num : command => do
  let m := m.getNat
  let types := ", ".intercalate (List.replicate m "lean_object *")
  let args := ", ".intercalate ((List.range m).map fun i =>
    let x := s!"#4 ? ((W_ *)(#3 + 2))[{i + 1}] : ((uint8_t *)(#3 + 2))[{i + 1}]"
    s!"(lean_object *)((uint64_t *)#2)[{x}]")
  let code := Syntax.mkStrLit
    s!"(\{ typedef uint32_t __attribute__((aligned(2))) W_; \
      (uint64_t)((lean_object * (*)({types}))#1)({args}); })"
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(c_call reentrant $f fn (frame : StackFrame) (ip : CodePtr) (wide : Bool) := $code)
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
c_fn checkMemory : Unit :=
  "({ extern void bc_check_memory(void); bc_check_memory(); lean_box(0); })"
c_fn unreachable :=
  "({ extern void bc_unreachable(void) __attribute__((noreturn)); bc_unreachable(); (uint64_t)0; })"

/-!
## Runtime functions with their own opcode

A parameter or result of type `UInt64` stands for the content of a stack slot. The C expression
casts it to the type that the C function needs.
-/

namespace Prims

c_call leaf natAdd a0 a1 := "(uint64_t)lean_nat_add((lean_object *)#1, (lean_object *)#2)"
c_call leaf natSub a0 a1 := "(uint64_t)lean_nat_sub((lean_object *)#1, (lean_object *)#2)"
c_call leaf natDecEq a0 a1 := "(uint64_t)lean_nat_dec_eq((lean_object *)#1, (lean_object *)#2)"
c_call leaf natDecLt a0 a1 := "(uint64_t)lean_nat_dec_lt((lean_object *)#1, (lean_object *)#2)"
c_call leaf natDecLe a0 a1 := "(uint64_t)lean_nat_dec_le((lean_object *)#1, (lean_object *)#2)"
c_call leaf uint32ToNat a0 := "(uint64_t)lean_uint32_to_nat((uint32_t)#1)"
c_call leaf unboxUInt64 a0 := "(uint64_t)lean_unbox_uint64((lean_object *)#1)"
c_call leaf boxUInt64 a0 := "(uint64_t)lean_box_uint64(#1)"
c_call leaf arrayGetSize a0 := "(uint64_t)lean_array_get_size((lean_object *)#1)"
/-- Whether the natural number `i` is less than the size of the array `a`. -/
@[extern c inline "lean_is_scalar((lean_object *)#2) && \
  lean_unbox((lean_object *)#2) < lean_array_size((lean_object *)#1)"]
private opaque inBounds (a i : UInt64) : BaseIO Bool
private c_fn getBorrowed a0 a1 a2 :=
  "(uint64_t)lean_array_get_borrowed((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
/--
`Array.get!`, which panics if the index `i` is out of bounds. The panic writes a message to
`stderr`, which can be a stream of interpreted code. Only this case is therefore reentrant.
-/
@[inline] def arrayGetBorrowed (default a i : UInt64) : BaseIO (NativeCall UInt64) := do
  if ← inBounds a i then return .leaf (getBorrowed default a i)
  else return .reentrant (getBorrowed default a i)
c_call leaf arrayFGetBorrowed a0 a1 :=
  "(uint64_t)lean_array_fget_borrowed((lean_object *)#1, (lean_object *)#2)"
c_call leaf stringLength a0 := "(uint64_t)lean_string_length((lean_object *)#1)"
c_call leaf natMul a0 a1 := "(uint64_t)lean_nat_mul((lean_object *)#1, (lean_object *)#2)"
c_call leaf natMod a0 a1 := "(uint64_t)lean_nat_mod((lean_object *)#1, (lean_object *)#2)"
c_call leaf intDecEq a0 a1 := "(uint64_t)lean_int_dec_eq((lean_object *)#1, (lean_object *)#2)"
c_call leaf usizeOfNat a0 := "(uint64_t)lean_usize_of_nat((lean_object *)#1)"
c_call leaf arrayUGetBorrowed a0 a1 :=
  "(uint64_t)lean_array_uget_borrowed((lean_object *)#1, (size_t)#2)"
c_call reentrant arrayUSet a0 a1 a2 :=
  "(uint64_t)lean_array_uset((lean_object *)#1, (size_t)#2, (lean_object *)#3)"
c_call reentrant arraySet a0 a1 a2 :=
  "(uint64_t)lean_array_set((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_call reentrant arraySwap a0 a1 a2 :=
  "(uint64_t)lean_array_swap((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_call leaf arrayFGet a0 a1 := "(uint64_t)lean_array_fget((lean_object *)#1, (lean_object *)#2)"
c_call leaf arrayUGet a0 a1 := "(uint64_t)lean_array_uget((lean_object *)#1, (size_t)#2)"
c_call reentrant arrayFSet a0 a1 a2 :=
  "(uint64_t)lean_array_fset((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_call reentrant arrayEnsureExclusive a0 :=
  "(uint64_t)lean_ensure_exclusive_array((lean_object *)#1)"
c_call leaf arrayFSetExclusiveNoDec a0 a1 a2 :=
  "(uint64_t)lean_array_fset_exclusive_no_dec((lean_object *)#1, (lean_object *)#2, \
    (lean_object *)#3)"
c_call leaf arrayUSetExclusiveNoDec a0 a1 a2 :=
  "(uint64_t)lean_array_uset_exclusive_no_dec((lean_object *)#1, (size_t)#2, (lean_object *)#3)"
c_call leaf usizeToNat a0 := "(uint64_t)lean_usize_to_nat((size_t)#1)"
c_call leaf intAdd a0 a1 := "(uint64_t)lean_int_add((lean_object *)#1, (lean_object *)#2)"
c_call leaf intSub a0 a1 := "(uint64_t)lean_int_sub((lean_object *)#1, (lean_object *)#2)"
c_call leaf intMul a0 a1 := "(uint64_t)lean_int_mul((lean_object *)#1, (lean_object *)#2)"
c_call leaf intDecLt a0 a1 := "(uint64_t)lean_int_dec_lt((lean_object *)#1, (lean_object *)#2)"
c_call leaf byteArrayFGet a0 a1 :=
  "(uint64_t)lean_byte_array_fget((lean_object *)#1, (lean_object *)#2)"
c_call leaf byteArrayUGet a0 a1 := "(uint64_t)lean_byte_array_uget((lean_object *)#1, (size_t)#2)"
c_call leaf stringGetFast a0 a1 :=
  "(uint64_t)lean_string_utf8_get_fast((lean_object *)#1, (lean_object *)#2)"
c_call leaf stringNextFast a0 a1 :=
  "(uint64_t)lean_string_utf8_next_fast((lean_object *)#1, (lean_object *)#2)"

end Prims
end Lean.Compiler.Bytecode.Runtime
