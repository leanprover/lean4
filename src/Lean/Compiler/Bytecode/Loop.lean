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
# Running bytecode

A bytecode function consists of a sequence of instructions and a constant pool. An instruction
occupies one 32-bit code word for the opcode and one for each operand. The opcode determines how
many operands follow and how to interpret them.

A slot operand gives a byte offset from the frame pointer. Instructions that write a result to a
slot name the destination first. A small immediate fits in the instruction. For a pointer or a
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

The loop carries the frame pointer, the instruction pointer and the constant pool from one
instruction to the next. A call to another bytecode function can change all three.
-/

namespace Lean.Compiler.Bytecode.Loop

open IR (FramePtr Obj Width ld64 st64)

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

/-!
## Calls between bytecode functions

A direct call names the callee by index in a function table shared by all threads. Each function
record starts with pointers to the code and constant pool. Initially the code pointer leads to a
single `link` instruction inside the record. Its address tells C++ which function to link. Linking
lowers the function and installs the code and constant pool in the record.

Each bytecode frame ends with space for a return record. Entry 0 of the constant pool gives the
size of the frame in bytes, including this space. The caller saves its state there and places the
callee's arguments immediately above the record. A tail call keeps the same frame pointer, so the
return record below the frame stays in place.
-/

/--
Size in bytes of the return record. Its four words hold the caller's frame pointer, pool address,
address of the next instruction and address of the result slot, in order.
-/
public abbrev record : UInt64 := 32
/-- base 2 logarithm of the function record size in bytes -/
abbrev rtLogSize : USize := 5
/-- byte offset of the constant pool pointer -/
abbrev rtConstsOff : USize := 8
/-- byte offset of the embedded `link` instruction -/
abbrev rtLinkOff : USize := 16
/-- byte offset of the pointer to the IR declaration -/
abbrev rtDeclOff : USize := 24
/--
number of leading context arguments of a bytecode closure: the tagged function index, the
declaration, the environment and the options
-/
public abbrev closureFixed : UInt64 := 4

/--
C++ calls this function when it initializes the function table, to compare the layouts that both
sides use. The function also verifies that two frames of size `IR.Stack.maxFrame` fit in the
headroom below the guard.
-/
@[export lean_bc_layout_matches]
def layoutMatches (headroom guard : UInt64) (rt consts link decl : USize) (fixed : UInt64) : Bool :=
  headroom == IR.Stack.headroom && rt == 1 <<< rtLogSize && consts == rtConstsOff &&
    link == rtLinkOff && decl == rtDeclOff && fixed == closureFixed &&
    2 * IR.Stack.maxFrame ≤ headroom - guard

/-!
## Access to the runtime

Native code can call back into the interpreter on the same thread. The loop and C++ share an
eight-word header at the start of the thread's value stack. The header tells a nested call where
to put its frame. It also lets the loop find the active interpreter's context and recognize cached
values of constants.

* Word 0 gives the stack top for entry from C++.
* Words 1 and 2 give the address and capacity of the thread's constant table. Each
  entry occupies two words, a cache identifier and a value. The value of an
  object constant is borrowed. Capacity counts entries.
* Words 3 and 4 borrow the active environment and options.
* Word 5 identifies the active interpreter's set of caches. The identifier is positive
  and never reused.
* Words 6 and 7 are unused.
-/

syntax cParam := ident <|> bracketedBinder
/--
`c_fn` declares an inline C expression in `BaseIO`. Parameters and the result default to `UInt64`.
-/
local syntax (docComment)? "c_fn " ident (ppSpace colGt cParam)* (" : " ident)? " := " str : command
local macro_rules
  | `($[$doc]? c_fn $f $as* $[: $t]? := $code) => do
    let params ← as.mapM fun
      | `(cParam| $a:ident) => `(bracketedBinder| ($a : UInt64))
      | `(cParam| $b:bracketedBinder) => pure b
      | _ => Macro.throwUnsupported
    let t := t.getD (mkIdent ``UInt64)
    `($[$doc]? @[extern $(mkIdent `c):ident inline $code] opaque $f $params* : BaseIO $t)

/-- Address of the opcode word. Code stays fixed while the function runs, so reads are pure. -/
structure CodePtr where
  addr : USize
  deriving Inhabited

namespace CodePtr

@[extern c inline "*(uint16_t *)(#1)"] opaque op (ip : CodePtr) : Op
@[extern c inline "(uint64_t)*(uint32_t *)(#1)"] opaque ld32 (a : USize) : UInt64
@[extern c inline "(size_t)((char *)(#1) + 4 * (ptrdiff_t)*(int32_t *)(#1))"]
opaque target (a : USize) : CodePtr
/-- operand `i` of the instruction, counted from 0 -/
@[inline] def opnd (ip : CodePtr) (i : Nat) : UInt64 := ld32 (ip.addr + 4 * (1 + i.toUSize))
/-- address past the opcode and its `n` operands -/
@[inline] def next (ip : CodePtr) (n : Nat) : CodePtr := ⟨ip.addr + 4 * (1 + n.toUSize)⟩
/-- The target of the jump whose operand `i` holds the distance. -/
@[inline] def jump (ip : CodePtr) (i : Nat) : CodePtr := target (ip.addr + 4 * (1 + i.toUSize))

end CodePtr

/-- the address of the constant pool of a bytecode function -/
structure ConstantPool where
  addr : USize

@[extern c inline "((uint64_t *)#1)[#2]"]
opaque ConstantPool.get (pool : ConstantPool) (i : UInt64) : UInt64

c_fn moves (fp : FramePtr) (ip : CodePtr) m : Unit :=
  "({ uint64_t * f_ = (uint64_t *)#1; const uint32_t * o_ = (const uint32_t *)(#2 + 4); \
    uint64_t v_[8]; \
    for (unsigned i_ = 0; i_ < #3; i_++) v_[i_] = *(uint64_t *)((char *)f_ + o_[#3 + i_]); \
    for (unsigned i_ = 0; i_ < #3; i_++) *(uint64_t *)((char *)f_ + o_[i_]) = v_[i_]; \
    lean_box(0); })"
/--
A conservative test for whether a decrement can free a heap object and run a finalizer. A
reference count greater than one guarantees that the object survives.
-/
c_fn mayFree (o : Obj) : Bool := "lean_internal_get_rc((lean_object *)#1) <= 1"
/--
Installs the context arguments of the closure `o`. The first one is the tagged function index `i`.
The closure takes its own references to `decl` and to the environment and options from the stack
header at `hdr`.
-/
c_fn setCtx (o : Obj) i decl (hdr : USize) : Unit :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#1); \
    uint64_t * h_ = (uint64_t *)#4; \
    lean_inc((lean_object *)#3); lean_inc((lean_object *)h_[3]); lean_inc((lean_object *)h_[4]); \
    x_[0] = (lean_object *)#2; x_[1] = (lean_object *)#3; \
    x_[2] = (lean_object *)h_[3]; x_[3] = (lean_object *)h_[4]; lean_box(0); })"
c_fn applyN f m (args : USize) :=
  "(uint64_t)lean_apply_n((lean_object *)#1, #2, (lean_object **)#3)"
c_fn apply1 f a0 := "(uint64_t)lean_apply_1((lean_object *)#1, (lean_object *)#2)"
c_fn apply2 f a0 a1 :=
  "(uint64_t)lean_apply_2((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_fn apply3 f a0 a1 a2 :=
  "(uint64_t)lean_apply_3((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4)"
c_fn apply4 f a0 a1 a2 a3 :=
  "(uint64_t)lean_apply_4((lean_object *)#1, (lean_object *)#2, (lean_object *)#3, \
    (lean_object *)#4, (lean_object *)#5)"
c_fn closureArity (f : Obj) := "(uint64_t)lean_closure_arity((lean_object *)#1)"
c_fn closureNumFixed (f : Obj) := "(uint64_t)lean_closure_num_fixed((lean_object *)#1)"
c_fn closureFun (f : Obj) := "(uint64_t)lean_closure_fun((lean_object *)#1)"
c_fn closureArgs (f : Obj) : USize := "(size_t)lean_closure_arg_cptr((lean_object *)#1)"
/--
Address of the C stub that enters the loop for a bytecode closure. The total arity must be between
5 and 16 inclusive.
-/
c_fn cstub arity := "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"
c_fn freeObject (o : Obj) : Unit := "(lean_free_object((lean_object *)#1), lean_box(0))"
/-- Copies `n` eight-byte words between disjoint ranges without changing reference counts. -/
c_fn copyWords (dst src : USize) n : Unit :=
  "(__builtin_memcpy((void *)#1, (void *)#2, 8 * #3), lean_box(0))"
/-- Acquires a reference to each of `n` consecutive object values starting at address `a`. -/
c_fn incWords (a : USize) n : Unit :=
  "({ for (size_t i_ = 0; i_ < #2; i_++) lean_inc(((lean_object **)#1)[i_]); lean_box(0); })"
c_fn siteCall (fp : FramePtr) c :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); \
    bc_site_call((void *)#2, (uint64_t *)#1); })"
c_fn loadConst c := "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#1); })"
/--
Declares a native call with `m` object arguments and an object result. Operands 1 through `m` name
the argument slots.
-/
local macro "c_ncall " m:num : command => do
  let m := m.getNat
  let types := ", ".intercalate (List.replicate m "lean_object *")
  let args := ", ".intercalate ((List.range m).map fun i =>
    s!"*(lean_object **)(#2 + ((uint32_t *)#3)[{i + 2}])")
  let code := Syntax.mkStrLit s!"(uint64_t)((lean_object * (*)({types}))#1)({args})"
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(@[extern $(mkIdent `c):ident inline $code]
    opaque $f (f : UInt64) (fp : FramePtr) (ip : CodePtr) : BaseIO UInt64)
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
c_fn link (fp : FramePtr) (rt : USize) : Unit :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); lean_box(0); })"
c_fn checkMemory : Unit :=
  "({ extern void bc_check_memory(void); bc_check_memory(); lean_box(0); })"
/--
The stack size in bytes is a power of two and each stack starts at a multiple of its size. Masking
with the size minus one gives the byte offset within the stack.
-/
@[extern c inline "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"]
opaque stackMask : BaseIO USize
@[inline] def header (fp : FramePtr) : BaseIO USize := return fp.addr &&& ~~~(← stackMask)
@[inline] def headerWord (fp : FramePtr) (i : USize) : BaseIO UInt64 := do
  ld64 ((← header fp) + 8 * i)
/--
Throws a stack overflow exception unless more than `headroom` bytes of the value stack follow
`fp`. `mask` is `stackMask`.
-/
c_fn checkStackAt (fp : FramePtr) (mask : USize) headroom : Unit :=
  "({ if (__builtin_expect((#1 & #2) > #2 - #3, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
/-- Checks a new frame on entry. Tail calls inherit the space guarantee. -/
@[inline] def checkStack (fp : FramePtr) : BaseIO Unit := do
  checkStackAt fp (← stackMask) IR.Stack.headroom
c_fn unreachable :=
  "({ extern void bc_unreachable(void) __attribute__((noreturn)); bc_unreachable(); (uint64_t)0; })"
/--
Byte address at the offset `off` in the function table. Linking publishes the constant pool of a
record before the code, so read `rtCode` before `rtConsts`.
-/
@[extern c inline "({ extern char * bc_rt_table; (size_t)(bc_rt_table + #1); })"]
opaque rtTableAt (off : USize) : USize
c_fn ldAcquire (a : USize) : USize := "__atomic_load_n((size_t *)(#1), __ATOMIC_ACQUIRE)"
@[inline] def rtOf (i : UInt64) : USize := rtTableAt (i.toUSize <<< rtLogSize)
@[inline] def rtCode (rt : USize) : BaseIO CodePtr := return ⟨← ldAcquire rt⟩
@[inline] def rtConsts (rt : USize) : BaseIO ConstantPool := return ⟨← ldAcquire (rt + rtConstsOff)⟩

namespace Prims

c_fn natAdd a0 a1 := "(uint64_t)lean_nat_add((lean_object *)#1, (lean_object *)#2)"
c_fn natSub a0 a1 := "(uint64_t)lean_nat_sub((lean_object *)#1, (lean_object *)#2)"
c_fn natDecEq a0 a1 := "(uint64_t)lean_nat_dec_eq((lean_object *)#1, (lean_object *)#2)"
c_fn natDecLt a0 a1 := "(uint64_t)lean_nat_dec_lt((lean_object *)#1, (lean_object *)#2)"
c_fn natDecLe a0 a1 := "(uint64_t)lean_nat_dec_le((lean_object *)#1, (lean_object *)#2)"
c_fn uint32ToNat a0 := "(uint64_t)lean_uint32_to_nat((uint32_t)#1)"
c_fn unboxUInt64 a0 := "(uint64_t)lean_unbox_uint64((lean_object *)#1)"
c_fn boxUInt64 a0 := "(uint64_t)lean_box_uint64(#1)"
c_fn arrayGetSize a0 := "(uint64_t)lean_array_get_size((lean_object *)#1)"
/--
Whether the natural number `i` is an index of the array `a`. Only an access with another index
panics.
-/
@[extern c inline "lean_is_scalar((lean_object *)#2) && \
  lean_unbox((lean_object *)#2) < lean_array_size((lean_object *)#1)"]
opaque inBounds (a i : UInt64) : BaseIO Bool
c_fn arrayGetBorrowed a0 a1 a2 :=
  "(uint64_t)lean_array_get_borrowed((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_fn arrayFGetBorrowed a0 a1 :=
  "(uint64_t)lean_array_fget_borrowed((lean_object *)#1, (lean_object *)#2)"
c_fn stringLength a0 := "(uint64_t)lean_string_length((lean_object *)#1)"
c_fn natMul a0 a1 := "(uint64_t)lean_nat_mul((lean_object *)#1, (lean_object *)#2)"
c_fn natMod a0 a1 := "(uint64_t)lean_nat_mod((lean_object *)#1, (lean_object *)#2)"
c_fn intDecEq a0 a1 := "(uint64_t)lean_int_dec_eq((lean_object *)#1, (lean_object *)#2)"
c_fn usizeOfNat a0 := "(uint64_t)lean_usize_of_nat((lean_object *)#1)"
c_fn arrayUGetBorrowed a0 a1 :=
  "(uint64_t)lean_array_uget_borrowed((lean_object *)#1, (size_t)#2)"
c_fn arrayUSet a0 a1 a2 :=
  "(uint64_t)lean_array_uset((lean_object *)#1, (size_t)#2, (lean_object *)#3)"
c_fn arraySet a0 a1 a2 :=
  "(uint64_t)lean_array_set((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_fn arraySwap a0 a1 a2 :=
  "(uint64_t)lean_array_swap((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_fn arrayFGet a0 a1 := "(uint64_t)lean_array_fget((lean_object *)#1, (lean_object *)#2)"
c_fn arrayUGet a0 a1 := "(uint64_t)lean_array_uget((lean_object *)#1, (size_t)#2)"
c_fn arrayFSet a0 a1 a2 :=
  "(uint64_t)lean_array_fset((lean_object *)#1, (lean_object *)#2, (lean_object *)#3)"
c_fn arrayEnsureExclusive a0 := "(uint64_t)lean_ensure_exclusive_array((lean_object *)#1)"
c_fn arrayFSetExclusiveNoDec a0 a1 a2 :=
  "(uint64_t)lean_array_fset_exclusive_no_dec((lean_object *)#1, (lean_object *)#2, \
    (lean_object *)#3)"
c_fn arrayUSetExclusiveNoDec a0 a1 a2 :=
  "(uint64_t)lean_array_uset_exclusive_no_dec((lean_object *)#1, (size_t)#2, (lean_object *)#3)"
c_fn usizeToNat a0 := "(uint64_t)lean_usize_to_nat((size_t)#1)"
c_fn intAdd a0 a1 := "(uint64_t)lean_int_add((lean_object *)#1, (lean_object *)#2)"
c_fn intSub a0 a1 := "(uint64_t)lean_int_sub((lean_object *)#1, (lean_object *)#2)"
c_fn intMul a0 a1 := "(uint64_t)lean_int_mul((lean_object *)#1, (lean_object *)#2)"
c_fn intDecLt a0 a1 := "(uint64_t)lean_int_dec_lt((lean_object *)#1, (lean_object *)#2)"
c_fn byteArrayFGet a0 a1 :=
  "(uint64_t)lean_byte_array_fget((lean_object *)#1, (lean_object *)#2)"
c_fn byteArrayUGet a0 a1 := "(uint64_t)lean_byte_array_uget((lean_object *)#1, (size_t)#2)"
c_fn stringGetFast a0 a1 :=
  "(uint64_t)lean_string_utf8_get_fast((lean_object *)#1, (lean_object *)#2)"
c_fn stringNextFast a0 a1 :=
  "(uint64_t)lean_string_utf8_next_fast((lean_object *)#1, (lean_object *)#2)"

end Prims

/-- The state of the loop between two instructions. -/
structure Activation where
  fp : FramePtr
  ip : CodePtr
  pool : ConstantPool
  /-- entry frame, whose `ret` ends the loop -/
  base : FramePtr

abbrev BytecodeInterpM := ReaderT Activation BaseIO

@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1

@[inline] def getFp : BytecodeInterpM FramePtr := return (← read).fp
@[inline] def opnd (i : Nat) : BytecodeInterpM UInt64 := return (← read).ip.opnd i
/-- contents of the slot named by operand `i` -/
@[inline] def arg (i : Nat) : BytecodeInterpM UInt64 := do
  (← getFp).getSlot (← opnd i).toUSize
@[inline] def obj (i : Nat) : BytecodeInterpM Obj := return .ofBits (← arg i)
@[inline] def const (i : UInt64) : BytecodeInterpM UInt64 := return (← read).pool.get i
/-- first address past the active frame, where a new frame starts -/
@[inline] def frameEnd : BytecodeInterpM FramePtr :=
  return ⟨(← getFp).addr + (← const 0).toUSize⟩
/--
Publishes the end of the frame as the stack top before an operation that can enter the interpreter
again. Even a decrement can run a finalizer that needs the same value stack.
-/
@[inline] def sync : BytecodeInterpM Unit := do
  st64 (← header (← getFp)) (← frameEnd).addr.toUInt64
@[inline] def decRef (o : Obj) : BytecodeInterpM Unit := do
  if ← mayFree o then sync
  o.decRef
@[inline] def dec (o : Obj) : BytecodeInterpM Unit := do
  unless isScalar o.bits do decRef o
/--
Moves up to eight slots in parallel. The first `m` operands name destinations and the next `m`
name sources. All reads precede all writes.
-/
@[inline] def moveSlots (m : Nat) : BytecodeInterpM Unit := do
  moves (← getFp) (← read).ip m.toUInt64

/--
Returns the function record address for direct entry, or zero to use runtime application. For
direct entry, the `m` arguments must saturate a bytecode closure with total arity at most 16 and
the matching C stub. The captured environment and options must match the active ones by pointer
identity. The function index must still name the captured declaration.
-/
@[inline] def papplyRt (f : Obj) (m : UInt64) : BytecodeInterpM USize := do
  if isScalar f.bits then return 0
  let ar ← closureArity f
  if ar != (← closureNumFixed f) + m || ar > 16 then return 0
  if (← closureFun f) != (← cstub ar) then return 0
  let xs ← closureArgs f
  let fp ← getFp
  if (← ld64 (xs + 16)) != (← headerWord fp 3) then return 0
  if (← ld64 (xs + 24)) != (← headerWord fp 4) then return 0
  let rt := rtOf ((← ld64 xs) >>> 1)
  if (← ld64 (xs + 8)) == (← ldAcquire (rt + rtDeclOff)).toUInt64 then return rt else return 0

/-!
## Control transfers

The continuation `k` runs the loop at the next instruction. In `run` each transfer to `k` is a
tail call, so calls between bytecode functions can nest without growing the C stack. A return from
the entry frame ends the loop and delivers the result to C++.
-/

variable (k : BytecodeInterpM UInt64)

@[macro_inline] def goto (fp : FramePtr) (ip : CodePtr) (pool : ConstantPool) :
    BytecodeInterpM UInt64 :=
  withReader (fun a => { a with fp, ip, pool }) k
@[macro_inline] def next (n : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip := a.ip.next n }) k
@[macro_inline] def jump (i : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun a => { a with ip := a.ip.jump i }) k
/-- Stores `v` in the slot named by operand 0 and continues after the `n` operands. -/
@[macro_inline] def put (n : Nat) (v : UInt64) : BytecodeInterpM UInt64 := do
  (← getFp).setSlot (← opnd 0).toUSize v
  next k n
/--
Continues at the start of the function whose record is at `rt`. Its arguments are in the first
slots of `fp`.
-/
@[macro_inline] def enter (fp : FramePtr) (rt : USize) : BytecodeInterpM UInt64 := do
  goto k fp (← rtCode rt) (← rtConsts rt)
/--
Calls the function whose record is at `rt` with arguments already at `frameEnd`. The caller
resumes after the `n` operands with the result in the slot named by operand 0.
-/
@[macro_inline] def call (rt : USize) (n : Nat) : BytecodeInterpM UInt64 := do
  let fp ← frameEnd
  checkStack fp
  let r := fp.addr - record.toUSize
  st64 r (← getFp).addr.toUInt64
  st64 (r + 8) (← read).pool.addr.toUInt64
  st64 (r + 16) ((← read).ip.next n).addr.toUInt64
  st64 (r + 24) ((← getFp).addr.toUInt64 + (← opnd 0))
  enter k fp rt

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
Returns `v` to C++ from the base frame. For any other frame the return record below the frame
determines where to store `v` and where to resume the caller.
-/
@[macro_inline] def ret (v : UInt64) : BytecodeInterpM UInt64 := do
  let fp ← getFp
  if fp == (← read).base then return v
  else
    let r := fp.addr - record.toUSize
    st64 (← ld64 (r + 24)).toUSize v
    goto k ⟨(← ld64 r).toUSize⟩ ⟨(← ld64 (r + 16)).toUSize⟩ ⟨(← ld64 (r + 8)).toUSize⟩

/-- Copies the slot named by operand `i₀ + i` to argument `n + i` of the next call. -/
@[macro_inline] def storeArg (n : UInt64) (i₀ i : Nat) : BytecodeInterpM Unit := do
  (← frameEnd).setSlot (8 * (n + i.toUInt64)).toUSize (← arg (i₀ + i))

/-- Direct bytecode call with one to eight argument slots followed by the function index. -/
@[macro_inline] def pcall (m : Arity) : BytecodeInterpM UInt64 := do
  forN m (storeArg 0 1)
  call k (rtOf (← opnd (1 + m.toNat))) (2 + m.toNat)

/--
Consumes a closure and applies it to one through four arguments. On direct entry the callee
receives the captured user arguments first. An exclusive closure gives up its references to them.
For a shared closure the loop acquires new references.
-/
@[macro_inline] def papply (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← obj 1
  let rt ← papplyRt f m.toNat.toUInt64
  if rt != 0 then
    let xs ← closureArgs f
    let n := (← closureNumFixed f) - closureFixed
    let args := xs + 8 * closureFixed.toUSize
    copyWords (← frameEnd).addr args n
    forN m (storeArg n 2)
    if ← f.isExclusive then
      (Obj.ofBits (← ld64 (xs + 8))).dec
      (Obj.ofBits (← ld64 (xs + 16))).dec
      (Obj.ofBits (← ld64 (xs + 24))).dec
      freeObject f
    else
      incWords args n
      f.decRef
    call k rt (2 + m.toNat)
  else
    sync
    let v ← match m with
      | .a1 => do apply1 f.bits (← arg 2)
      | .a2 => do apply2 f.bits (← arg 2) (← arg 3)
      | .a3 => do apply3 f.bits (← arg 2) (← arg 3) (← arg 4)
      | _ => do apply4 f.bits (← arg 2) (← arg 3) (← arg 4) (← arg 5)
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
  if isScalar o.bits then Obj.allocCtor (c &&& 255) m (← opnd 3)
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
  moveSlots m.toNat
  jump k (2 * m.toNat)
@[macro_inline] def tailcallMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots m.toNat
  enter k (← getFp) (rtOf (← opnd (2 * m.toNat)))

/-- The final operand indexes the native entry address in the constant pool. -/
@[macro_inline] def ncall (m : Arity) : BytecodeInterpM UInt64 := do
  let f ← const (← opnd (1 + m.toNat))
  sync
  let fp ← getFp
  let ip := (← read).ip
  let v ← match m with
    | .a1 => ncall1 f fp ip | .a2 => ncall2 f fp ip | .a3 => ncall3 f fp ip
    | .a4 => ncall4 f fp ip | .a5 => ncall5 f fp ip | .a6 => ncall6 f fp ip
    | .a7 => ncall7 f fp ip | .a8 => ncall8 f fp ip | .a9 => ncall9 f fp ip
    | .a10 => ncall10 f fp ip | .a11 => ncall11 f fp ip | .a12 => ncall12 f fp ip
  put k (2 + m.toNat) v

/--
Applies the unary primitive `f` to the slot named by operand 1 and stores the result in the slot
named by operand 0. The next definitions do the same for more inputs and for other types.
-/
@[macro_inline] def prim1 (f : UInt64 → BaseIO UInt64) : BytecodeInterpM UInt64 := do
  put k 2 (← f (← arg 1))
@[macro_inline] def prim2 (f : UInt64 → UInt64 → BaseIO UInt64) : BytecodeInterpM UInt64 := do
  put k 3 (← f (← arg 1) (← arg 2))
@[macro_inline] def prim3 (f : UInt64 → UInt64 → UInt64 → BaseIO UInt64) :
    BytecodeInterpM UInt64 := do
  put k 4 (← f (← arg 1) (← arg 2) (← arg 3))
@[macro_inline] def u8 (f : UInt8 → UInt8 → UInt8) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f a.toUInt8 b.toUInt8).toUInt64
@[macro_inline] def u32 (f : UInt32 → UInt32 → UInt32) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f a.toUInt32 b.toUInt32).toUInt64
@[macro_inline] def u64 (f : UInt64 → UInt64 → UInt64) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return f a b
@[macro_inline] def f64 (f : Float → Float → Float) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f (.ofBits a) (.ofBits b)).toBits
@[macro_inline] def cmp8 (f : UInt8 → UInt8 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f a.toUInt8 b.toUInt8).toUInt64
@[macro_inline] def cmp32 (f : UInt32 → UInt32 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f a.toUInt32 b.toUInt32).toUInt64
@[macro_inline] def cmp64 (f : UInt64 → UInt64 → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f a b).toUInt64
@[macro_inline] def cmpF64 (f : Float → Float → Bool) : BytecodeInterpM UInt64 :=
  prim2 k fun a b => return (f (.ofBits a) (.ofBits b)).toUInt64

/--
Whether entry `i` of the constant table exists and is valid for the running interpreter. `site` is
the address of this entry.
-/
@[macro_inline] def isLoaded (i : UInt64) (site : USize) : BytecodeInterpM Bool := do
  let fp ← getFp
  if i < (← headerWord fp 2) then return (← ld64 site) == (← headerWord fp 5) else return false

/-- Executes one instruction and passes control to `k` unless the loop exits. -/
@[macro_inline] def step : BytecodeInterpM UInt64 := do
  match (← read).ip.op with
  | .mov => put k 2 (← arg 1)
  | .movi => put k 2 (← opnd 1)
  | .movk => put k 2 (← const (← opnd 1))
  | .load64 => put k 3 (← (← obj 1).load .b8 (← opnd 2).toUSize).bits
  | .load32 => put k 3 (← (← obj 1).load .b4 (← opnd 2).toUSize).bits
  | .load16 => put k 3 (← (← obj 1).load .b2 (← opnd 2).toUSize).bits
  | .load8 => put k 3 (← (← obj 1).load .b1 (← opnd 2).toUSize).bits
  | .store64 => (← obj 0).store .b8 (← opnd 1).toUSize ⟨← arg 2⟩; next k 3
  | .store32 => (← obj 0).store .b4 (← opnd 1).toUSize ⟨← arg 2⟩; next k 3
  | .store16 => (← obj 0).store .b2 (← opnd 1).toUSize ⟨← arg 2⟩; next k 3
  | .store8 => (← obj 0).store .b1 (← opnd 1).toUSize ⟨← arg 2⟩; next k 3
  | .proj_inc =>
    let v ← (← obj 1).load .b8 (← opnd 2).toUSize
    (Obj.ofBits v.bits).inc 1
    put k 3 v.bits
  | .alloc_ctor => put k 4 (← Obj.allocCtor (← opnd 1) (← opnd 2) (← opnd 3)).bits
  | .set_tag => (← obj 0).setTag (← opnd 1); next k 2
  | .reset =>
    let o ← obj 1
    if ← o.isExclusive then
      sync
      o.releaseFields (← opnd 2)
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
  | .tailcall => enter k (← getFp) (rtOf (← opnd 0))
  | .pcall1 => pcall k .a1 | .pcall2 => pcall k .a2 | .pcall3 => pcall k .a3
  | .pcall4 => pcall k .a4 | .pcall5 => pcall k .a5 | .pcall6 => pcall k .a6
  | .pcall7 => pcall k .a7 | .pcall8 => pcall k .a8
  | .pcall_n =>
    copyWords (← frameEnd).addr ((← getFp).addr + (← opnd 1).toUSize) (← opnd 2)
    call k (rtOf (← opnd 3)) 4
  | .apply_n =>
    let f ← arg 1
    sync
    put k 4 (← applyN f (← opnd 2) ((← getFp).addr + (← opnd 3).toUSize))
  | .papply_1 => papply k .a1 | .papply_2 => papply k .a2
  | .papply_3 => papply k .a3 | .papply_4 => papply k .a4
  | .alloc_closure =>
    put k 4 (← Obj.allocClosure (← const (← opnd 3)) (← opnd 1) (← opnd 2)).bits
  | .set_ctx =>
    let decl ← ld64 (rtOf ((← opnd 1) >>> 1) + rtDeclOff)
    setCtx (← obj 0) (← opnd 1) decl (← header (← getFp))
    next k 2
  | .ldconst =>
    let site := (← headerWord (← getFp) 1).toUSize + 16 * (← opnd 1).toUSize
    if ← isLoaded (← opnd 1) site then
      put k 3 (← ld64 (site + 8))
    else
      sync
      put k 3 (← loadConst (← const (← opnd 2)))
  | .link =>
    let rt := (← read).ip.addr - rtLinkOff
    link (← getFp) rt
    enter k (← getFp) rt
  | .site_call =>
    sync
    put k 2 (← siteCall (← getFp) (← const (← opnd 1)))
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
  -- `sync` precedes the functions that can run other code: they release an object or panic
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
  | .arrayUSet => do sync; prim3 k Prims.arrayUSet
  | .arraySet => do sync; prim3 k Prims.arraySet
  | .arraySwap => do sync; prim3 k Prims.arraySwap | .uint64Sub => u64 k (· - ·)
  | .uint64LAnd => u64 k (· &&& ·) | .uint64LOr => u64 k (· ||| ·)
  | .uint64ShiftLeft => u64 k (· <<< ·) | .uint64DecLe => cmp64 k (· ≤ ·)
  | .uint64MixHash => u64 k mixHash | .uint32LAnd => u32 k (· &&& ·)
  | .uint32LOr => u32 k (· ||| ·) | .uint32Xor => u32 k (· ^^^ ·)
  | .uint32ShiftLeft => u32 k (· <<< ·) | .uint8DecEq => cmp8 k (· == ·)
  | .uint8DecLt => cmp8 k (· < ·) | .uint8DecLe => cmp8 k (· ≤ ·)
  | .floatAdd => f64 k (· + ·) | .floatSub => f64 k (· - ·) | .floatMul => f64 k (· * ·)
  | .floatDiv => f64 k (· / ·) | .floatDecLt => cmpF64 k (· < ·)
  | .floatDecLe => cmpF64 k (· ≤ ·) | .arrayFGet => prim2 k Prims.arrayFGet
  | .arrayUGet => prim2 k Prims.arrayUGet | .arrayFSet => do sync; prim3 k Prims.arrayFSet
  | .usizeToNat => prim1 k Prims.usizeToNat | .intAdd => prim2 k Prims.intAdd
  | .intSub => prim2 k Prims.intSub | .intMul => prim2 k Prims.intMul
  | .intDecLt => prim2 k Prims.intDecLt | .byteArrayFGet => prim2 k Prims.byteArrayFGet
  | .byteArrayUGet => prim2 k Prims.byteArrayUGet
  | .stringGetFast => prim2 k Prims.stringGetFast
  | .stringNextFast => prim2 k Prims.stringNextFast | .uint8Add => u8 k (· + ·)
  | .uint8Sub => u8 k (· - ·)
  | .arrayEnsureExclusive => do sync; prim1 k Prims.arrayEnsureExclusive
  | .arrayFSetExclusiveNoDec => prim3 k Prims.arrayFSetExclusiveNoDec
  | .arrayUSetExclusiveNoDec => prim3 k Prims.arrayUSetExclusiveNoDec
  | .arrayGetBorrowed =>
    unless ← Prims.inBounds (← arg 2) (← arg 3) do sync
    prim3 k Prims.arrayGetBorrowed

@[export lean_bc_run]
partial def run (fp : FramePtr) (ip : CodePtr) (pool : ConstantPool) (base : FramePtr) :
    BaseIO UInt64 :=
  step (fun a => run a.fp a.ip a.pool a.base) { fp, ip, pool, base }

/--
C++ supplies the function record address `rt` and the arguments at `fp`. The loop uses `fp` as its
base frame, so the caller needs no return record.
-/
@[export lean_bc_enter]
def enterFromC (fp : FramePtr) (rt : USize) : BaseIO UInt64 := do
  checkStack fp
  run fp (← rtCode rt) (← rtConsts rt) fp

end Lean.Compiler.Bytecode.Loop
