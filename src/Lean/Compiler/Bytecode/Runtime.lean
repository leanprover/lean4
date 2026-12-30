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
# The runtime of the bytecode interpreter

This module gives the interpreter loop access to the memory that it shares with C++: the bytecode,
the function table, the frames and the header of the value stack, and closures of bytecode
functions. It also declares the C functions that the loop calls.

A record in memory is a Lean structure, with one function that reads it and one that writes it.
Only this module knows the addresses behind `StackFrame`, `CodePtr`, `ConstantPool` and
`BytecodeFn`.
-/

public section

namespace Lean.Compiler.Bytecode.Runtime

open IR

set_option autoImplicit false

/-!
## Code
-/

/-- The position of an instruction. Code stays fixed while the function runs, so reads are pure. -/
structure CodePtr where
  private mk ::
  private addr : USize
  deriving Inhabited

private instance : Coe CodePtr USize := ⟨CodePtr.addr⟩

namespace CodePtr

@[extern c inline "(uint16_t)*(uint32_t *)#1"] opaque opcode (ip : CodePtr) : UInt16
@[extern c inline "(uint64_t)*(uint32_t *)#1"] private opaque ldWord (a : USize) : UInt64
@[extern c inline "(size_t)((char *)#1 + 4 * (ptrdiff_t)*(int32_t *)#1)"]
private opaque target (a : USize) : CodePtr
@[inline] private def opndAddr (ip : CodePtr) (i : Nat) : USize := ip + 4 * (1 + i.toUSize)
/-- operand `i` of the instruction, counted from 0 -/
@[inline] def opnd (ip : CodePtr) (i : Nat) : UInt64 := ldWord (ip.opndAddr i)
/-- `opnd` for an operand that is a byte offset -/
@[inline] def offset (ip : CodePtr) (i : Nat) : USize := (ip.opnd i).toUSize
/-- the position after the opcode and its `n` operands -/
@[inline] def next (ip : CodePtr) (n : Nat) : CodePtr := ⟨ip.opndAddr n⟩
/-- The target of the jump whose operand `i` holds the distance. -/
@[inline] def jump (ip : CodePtr) (i : Nat) : CodePtr := target (ip.opndAddr i)

end CodePtr

/-- the constant pool of a bytecode function -/
structure ConstantPool where
  private mk ::
  private addr : USize

private instance : Coe ConstantPool USize := ⟨ConstantPool.addr⟩

@[extern c inline "((uint64_t *)#1)[#2]"]
opaque ConstantPool.get (pool : ConstantPool) (i : UInt64) : UInt64
/-- Entry 0 of the pool is the size of the frame in bytes. -/
@[inline] def ConstantPool.frameSize (pool : ConstantPool) : USize := (pool.get 0).toUSize

/-- The state of the loop between two instructions. -/
structure Activation where
  frame : StackFrame
  ip : CodePtr
  pool : ConstantPool
  /-- entry frame, whose `ret` ends the loop -/
  base : StackFrame

abbrev BytecodeInterpM := ReaderT Activation BaseIO

private instance : Coe StackFrame USize := ⟨StackFrame.addr⟩

/-- the frame of a callee, which starts at the end of the active frame -/
@[inline] def calleeFrame : BytecodeInterpM StackFrame :=
  return ⟨(← read).frame + (← read).pool.frameSize⟩

/-!
## The header of the value stack

The value stack starts with a header of eight words. Word 0 is the stack top, where a nested call
of the interpreter puts its frame. Words 1 to 5 are a `ThreadContext`. Words 6 and 7 are unused.
-/

/--
The stack size in bytes is a power of two and each stack starts at a multiple of its size. Masking
with the size minus one gives the byte offset within the stack.
-/
@[extern c inline "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"]
private opaque stackMask : BaseIO USize
@[inline] private def header (f : StackFrame) : BaseIO USize := return f &&& ~~~(← stackMask)

/--
The context of the running interpreter. `constants` is the address of the thread's constant table,
which has `capacity` entries. An entry consists of a cache identifier and a value. It is valid if
its identifier is `cacheId`, which is positive and never reused. The value of an object constant is
borrowed, and so are `env` and `opts`.
-/
structure ThreadContext where
  private constants : USize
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
/-- whether the constant table has a valid entry `i` -/
@[inline] def isLoaded (c : ThreadContext) (i : UInt64) : BaseIO Bool := do
  if i < c.capacity then return (← ld64 (c.entry i)) == c.cacheId else return false
/-- The value of the valid entry `i`. -/
@[inline] def constant (c : ThreadContext) (i : UInt64) : BaseIO UInt64 := ld64 (c.entry i + 8)

end ThreadContext

/-!
## Calls of C and C++

Native code can call back into the interpreter on the same thread. Even a decrement can run a
finalizer. The nested call overwrites the value stack from the stack top on, so the stack top must
be the end of the active frame before such a call.
-/

/--
A call of a C function. `leaf` promises that the call does not enter the interpreter again on this
thread.
-/
inductive NativeCall (α : Type) where
  | leaf (x : BaseIO α)
  | reentrant (x : BaseIO α)

/-- Runs the call. Before a reentrant call, the end of the active frame becomes the stack top. -/
@[inline] def NativeCall.run {α : Type} (c : NativeCall α) : BytecodeInterpM α :=
  match c with
  | .leaf x => x
  | .reentrant x => do
    stAddr (← header (← read).frame) (← calleeFrame)
    x

syntax cParam := ident <|> bracketedBinder
/--
`c_fn` declares an inline C expression in `BaseIO`. Parameters and the result default to `UInt64`.
-/
local syntax (docComment)? ("private ")? "c_fn " ident (ppSpace colGt cParam)* (" : " ident)?
  " := " str : command
/-- `c_call leaf` and `c_call reentrant` do the same for a `NativeCall`. -/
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

/-- Whether a decrement of `o` can free it. This can run a finalizer. -/
private c_fn mayFree (o : Obj) : Bool := "lean_internal_get_rc((lean_object *)#1) <= 1"
private c_fn decRefImpl (o : Obj) : Unit := "(lean_dec_ref((lean_object *)#1), lean_box(0))"
/-- Releases a reference to the heap object `o`. -/
@[inline] def decRef (o : Obj) : BytecodeInterpM Unit := do
  let call : NativeCall Unit :=
    if ← mayFree o then .reentrant (decRefImpl o) else .leaf (decRefImpl o)
  call.run
@[inline] def dec (o : Obj) : BytecodeInterpM Unit := do
  unless o.isScalar do decRef o
/--
Releases the first `m` object fields of the exclusive constructor `o` and overwrites each with
`lean_box(0)`, so that `o` can be freed later.
-/
c_call reentrant releaseFields (o : Obj) m : Unit :=
  "({ for (unsigned i_ = 0; i_ < #2; i_++) \
    lean_ctor_release((lean_object *)#1, i_); lean_box(0); })"

/-!
## Bytecode functions

Each function has a record in the function table, which all threads share. The record starts with
the addresses of the code and the constant pool. Initially the first address leads to a single
`link` instruction inside the record. Linking lowers the function and installs its code and
constant pool.
-/

/-- a bytecode function, represented by the address of its record in the function table -/
structure BytecodeFn where
  private mk ::
  private addr : USize

private instance : Coe BytecodeFn USize := ⟨BytecodeFn.addr⟩

/-- base 2 logarithm of the size of a function record in bytes -/
private abbrev recordLogSize : USize := 5
private abbrev poolOffset : USize := 8
/-- byte offset of the embedded `link` instruction -/
private abbrev linkOffset : USize := 16
private abbrev declOffset : USize := 24
/--
number of leading context arguments of a bytecode closure: the tagged function index, the
declaration, the environment and the options
-/
abbrev closureFixed : USize := 4

/--
C++ calls this function when it initializes the function table, to compare the layouts that both
sides use. The function also verifies that two frames of size `IR.Stack.maxFrame` fit in the
headroom below the guard.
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
/-- the function with index `i` in the function table -/
@[inline] def ofIndex (i : UInt64) : BytecodeFn := ⟨tableAt (i.toUSize <<< recordLogSize)⟩
/-- The function whose `link` instruction is at `ip`. -/
@[inline] def ofLink (ip : CodePtr) : BytecodeFn := ⟨ip - linkOffset⟩
/-- The entry of the function. Linking publishes `pool` before `code`, so read `code` first. -/
@[inline] def code (f : BytecodeFn) : BaseIO CodePtr := return ⟨← ldAcquire f⟩
@[inline] def pool (f : BytecodeFn) : BaseIO ConstantPool := return ⟨← ldAcquire (f + poolOffset)⟩
@[inline] def decl (f : BytecodeFn) : BaseIO Obj := return ⟨← ldAcquire (f + declOffset)⟩

end BytecodeFn

/-- Links `f`, whose arguments are in the frame `frame`. C++ sets the stack top itself. -/
c_fn link (frame : StackFrame) (f : BytecodeFn) : Unit :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); lean_box(0); })"

/-!
## Frames

Each bytecode frame ends with space for the state of its function during a call. The frame of the
callee follows immediately. A tail call keeps the frame and thus the saved state below it.
-/

/-- the state of a function that waits for the result of a call -/
structure Caller where
  frame : StackFrame
  pool : ConstantPool
  /-- where the function resumes -/
  ip : CodePtr
  /-- byte offset of the slot of `frame` that receives the result -/
  dst : USize

/-- size of a saved `Caller` in bytes -/
abbrev callerSize : USize := 32

/-- Saves the caller of the frame `f`. -/
@[inline] def _root_.Lean.IR.StackFrame.setCaller (f : StackFrame) (c : Caller) : BaseIO Unit := do
  let a := f - callerSize
  stAddr a c.frame
  stAddr (a + 8) c.pool
  stAddr (a + 16) c.ip
  stAddr (a + 24) c.dst
@[inline] def _root_.Lean.IR.StackFrame.caller (f : StackFrame) : BaseIO Caller := do
  let a := f - callerSize
  return { frame := ⟨← ldAddr a⟩, pool := ⟨← ldAddr (a + 8)⟩, ip := ⟨← ldAddr (a + 16)⟩
           dst := ← ldAddr (a + 24) }

/-- Copies `n` slots of `src`, from the byte offset `off` on, to the first slots of `dst`. -/
c_fn copySlots (dst src : StackFrame) (off : USize) n : Unit :=
  "(__builtin_memcpy((void *)#1, (void *)(#2 + #3), 8 * #4), lean_box(0))"
/--
Moves up to eight slots in parallel. The first `m` operands name destinations and the next `m`
name sources. All reads precede all writes.
-/
c_fn moveSlots (f : StackFrame) (ip : CodePtr) (m : USize) : Unit :=
  "({ char * f_ = (char *)#1; const uint32_t * o_ = (const uint32_t *)#2 + 1; uint64_t v_[8]; \
    for (size_t i_ = 0; i_ < #3; i_++) v_[i_] = *(uint64_t *)(f_ + o_[#3 + i_]); \
    for (size_t i_ = 0; i_ < #3; i_++) *(uint64_t *)(f_ + o_[i_]) = v_[i_]; \
    lean_box(0); })"
private c_fn checkStackAt (f : StackFrame) (mask : USize) headroom : Unit :=
  "({ if (__builtin_expect((#1 & #2) > #2 - #3, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
/--
Throws a stack overflow exception unless more than `Stack.headroom` bytes follow `f`. Tail calls
inherit the space guarantee.
-/
@[inline] def checkStack (f : StackFrame) : BaseIO Unit := do
  checkStackAt f (← stackMask) IR.Stack.headroom

/-!
## Closures

A bytecode closure captures `closureFixed` context arguments before the user arguments. It points
to a C stub, so that native code can apply it.
-/

private c_fn closureArity (f : Obj) : USize := "(size_t)lean_closure_arity((lean_object *)#1)"
private c_fn closureNumFixed (f : Obj) : USize :=
  "(size_t)lean_closure_num_fixed((lean_object *)#1)"
private c_fn closureFun (f : Obj) : USize := "(size_t)lean_closure_fun((lean_object *)#1)"
private c_fn closureArgs (f : Obj) : USize := "(size_t)lean_closure_arg_cptr((lean_object *)#1)"
/-- Address of the C stub for the total closure arity, which is between 5 and 16 inclusive. -/
private c_fn cstub (arity : USize) : USize :=
  "({ extern void * const bc_cstub_table[]; (size_t)bc_cstub_table[#1]; })"
/--
Frees `f` and releases its context arguments, but not the user arguments. The call is not
reentrant, because the function table and the running interpreter own the context arguments too.
-/
private c_fn freeClosure (f : Obj) : Unit :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#1); \
    lean_dec(x_[1]); lean_dec(x_[2]); lean_dec(x_[3]); \
    lean_free_object((lean_object *)#1); lean_box(0); })"
/-- Copies `n` words without changing reference counts. -/
private c_fn copyWords (dst src n : USize) : Unit :=
  "(__builtin_memcpy((void *)#1, (void *)#2, 8 * #3), lean_box(0))"
/-- Acquires a reference to each of `n` consecutive object values starting at address `a`. -/
private c_fn incWords (a n : USize) : Unit :=
  "({ for (size_t i_ = 0; i_ < #2; i_++) lean_inc(((lean_object **)#1)[i_]); lean_box(0); })"

/-- the context arguments of a bytecode closure -/
structure ClosureContext where
  /-- the tagged function index -/
  index : UInt64
  decl : Obj
  env : Obj
  opts : Obj

@[inline] private def closureContext (f : Obj) : BaseIO ClosureContext := do
  let xs ← closureArgs f
  return { index := ← ld64 xs, decl := ⟨← ldAddr (xs + 8)⟩, env := ⟨← ldAddr (xs + 16)⟩
           opts := ⟨← ldAddr (xs + 24)⟩ }
/-- Installs the context arguments of the closure `f`, which takes its own references. -/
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
The function to enter for the application of `f` to `m` arguments, or `none` to use runtime
application. The arguments must saturate a bytecode closure with total arity at most 16 and the
matching C stub. The captured environment and options must match the active ones by pointer
identity. The function index must still name the captured declaration.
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
Consumes the closure `f`, for which `closureFn?` succeeds. Moves the captured user arguments to the
first slots of `callee` and returns their number.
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

/-- Applies `f` to `m` arguments, which are in the slots of `frame` from byte offset `off` on. -/
c_call reentrant applyN f m (frame : StackFrame) (off : USize) :=
  "(uint64_t)lean_apply_n((lean_object *)#1, #2, (lean_object **)(#3 + #4))"
c_call reentrant apply1 f a0 := "(uint64_t)lean_apply_1((lean_object *)#1, (lean_object *)#2)"
c_call reentrant apply2 f a0 a1 :=
  "(uint64_t)lean_apply_2((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_call reentrant apply3 f a0 a1 a2 :=
  "(uint64_t)lean_apply_3((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4)"
c_call reentrant apply4 f a0 a1 a2 a3 :=
  "(uint64_t)lean_apply_4((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4, (lean_object *)#5)"

/-!
## Other calls
-/

c_call reentrant siteCall (frame : StackFrame) site :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); \
    bc_site_call((void *)#2, (uint64_t *)#1); })"
c_call reentrant loadConst site :=
  "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#1); })"
/--
Declares a native call with `m` object arguments and an object result. Operands 1 through `m` name
the argument slots.
-/
local macro "c_ncall " m:num : command => do
  let m := m.getNat
  let types := ", ".intercalate (List.replicate m "lean_object *")
  let args := ", ".intercalate ((List.range m).map fun i =>
    s!"(lean_object *)*(uint64_t *)(#2 + ((uint32_t *)#3)[{i + 2}])")
  let code := Syntax.mkStrLit s!"(uint64_t)((lean_object * (*)({types}))#1)({args})"
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(c_call reentrant $f fn (frame : StackFrame) (ip : CodePtr) := $code)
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
/-- whether the natural number `i` is an index of the array `a` -/
@[extern c inline "lean_is_scalar((lean_object *)#2) && \
  lean_unbox((lean_object *)#2) < lean_array_size((lean_object *)#1)"]
private opaque inBounds (a i : UInt64) : BaseIO Bool
private c_fn getBorrowed a0 a1 a2 :=
  "(uint64_t)lean_array_get_borrowed((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
/-- Only an access out of bounds panics, which can run an interpreted `stderr` stream. -/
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
