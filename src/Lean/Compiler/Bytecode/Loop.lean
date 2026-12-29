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
The loop of the bytecode interpreter, see `src/library/ir_bytecode.h`. `step` defines the meaning of
each op, and `run` iterates `step`.

As an example, the instruction `load64 A B C` with the operands `A = 16`, `B = 8` and `C = 24` loads
the 8-byte scalar at byte offset 24 of the object in slot 8 into slot 16, then continues with the
next instruction: `step k` is `do put k 3 (← (← obj 1).load .b8 (← opnd 2).toUSize).bits`.
-/

namespace Lean.Compiler.Bytecode.Loop

open IR (StackFrameM FramePtr Obj Width ld64 st64)

set_option autoImplicit false

/--
The ops of the bytecode. `step` gives the operands of each op. The ops from `natAdd` on are
functions of `lean.h`.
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
  | uint64ShiftRight | usizeOfNat | arrayUGetBorrowed | arrayUSet | arraySet
  | arraySwap | uint64Sub | uint64LAnd | uint64LOr
  | uint64ShiftLeft | uint64DecLe | uint64MixHash | uint32LAnd | uint32LOr | uint32Xor
  | uint32ShiftLeft | uint8DecEq | uint8DecLt | uint8DecLe | floatAdd | floatSub | floatMul
  | floatDiv | floatDecLt | floatDecLe | arrayFGet | arrayUGet | arrayFSet | usizeToNat | intAdd
  | intSub | intMul | intDecLt | byteArrayFGet | byteArrayUGet | stringGetFast | stringNextFast
  | uint8Add | uint8Sub | arrayEnsureExclusive | arrayFSetExclusiveNoDec | arrayUSetExclusiveNoDec
  deriving Inhabited

/-- the number of arguments of the `lean.h` function of an op, see `Lower.primOp?` -/
@[inline] public def Op.primArity : Op → Nat
  | .mov | .uint32ToNat | .unboxUInt64 | .boxUInt64 | .arrayGetSize | .stringLength | .usizeOfNat
  | .usizeToNat | .arrayEnsureExclusive => 1
  | .arrayGetBorrowed | .arrayUSet | .arraySet | .arraySwap | .arrayFSet
  | .arrayFSetExclusiveNoDec | .arrayUSetExclusiveNoDec => 3
  | _ => 2

/-- a number of arguments or fields -/
inductive Arity where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

/-! The sizes of frames, instructions and `bc_rt`, see `layoutMatches` -/

/-- The size of the return record of a call: the caller's `fp` and `pool`, the address of the next
instruction and the address of the result slot. It is in the last bytes of the caller's frame. -/
public abbrev record : UInt64 := 32
/-- the binary logarithm of the size of a `bc_rt`, whose code is at offset 0 -/
abbrev rtLogSize : USize := 5
/-- the offset of the constant pool in a `bc_rt` -/
abbrev rtConstsOff : USize := 8
/-- the offset of the op `link` in a `bc_rt` -/
abbrev rtLinkOff : USize := 16
/-- the offset of the declaration in a `bc_rt` -/
abbrev rtDeclOff : USize := 24
/-- the number of fixed arguments of a closure before the arguments of its bytecode function -/
public abbrev closureFixed : UInt64 := 4

/-- whether the constants of `src/library/ir_bytecode.h` are the ones above; a frame and the arguments
of a call after it fit between the start of the headroom and the inaccessible last `guard` bytes of a
value stack -/
@[export lean_bc_layout_matches]
def layoutMatches (headroom guard : UInt64) (rt consts link decl : USize) (fixed : UInt64) : Bool :=
  headroom == IR.Stack.headroom && rt == 1 <<< rtLogSize && consts == rtConstsOff &&
    link == rtLinkOff && decl == rtDeclOff && fixed == closureFixed &&
    2 * IR.Stack.maxFrame ≤ headroom - guard

/-! C code -/

/-- `c_fn f (a : A) b : T := "code"` declares `f (a : A) (b : UInt64) : BaseIO T` as the inline C
expression `code`. The default of `T` is `UInt64`. -/
syntax cParam := ident <|> bracketedBinder
local syntax (docComment)? "c_fn " ident (ppSpace colGt cParam)* (" : " ident)? " := " str : command
local macro_rules
  | `($[$doc]? c_fn $f $as* $[: $t]? := $code) => do
    let params ← as.mapM fun
      | `(cParam| $a:ident) => `(bracketedBinder| ($a : UInt64))
      | `(cParam| $b:bracketedBinder) => pure b
      | _ => Macro.throwUnsupported
    let t := t.getD (mkIdent ``UInt64)
    `($[$doc]? @[extern $(mkIdent `c):ident inline $code] opaque $f $params* : BaseIO $t)

/-- the address of an instruction: the op, and then operands of 4 bytes -/
structure CodePtr where
  addr : USize
  deriving Inhabited

namespace CodePtr

@[extern c inline "*(uint16_t *)(#1)"] opaque op (ip : CodePtr) : Op
@[extern c inline "(uint64_t)*(uint32_t *)(#1)"] opaque ld32 (a : USize) : UInt64
@[extern c inline "(size_t)((char *)(#1) + 4 * (ptrdiff_t)*(int32_t *)(#1))"]
opaque target (a : USize) : CodePtr
/-- the operand `i` -/
@[inline] def opnd (ip : CodePtr) (i : Nat) : UInt64 := ld32 (ip.addr + 4 * (1 + i.toUSize))
/-- the next instruction, after `n` operands -/
@[inline] def next (ip : CodePtr) (n : Nat) : CodePtr := ⟨ip.addr + 4 * (1 + n.toUSize)⟩
/-- the branch target in operand `i` -/
@[inline] def jump (ip : CodePtr) (i : Nat) : CodePtr := target (ip.addr + 4 * (1 + i.toUSize))

end CodePtr

/-- the constants of a function: words that do not fit in an operand -/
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
/-- whether `decRef` can free `o`; also true if `o` is shared between threads or persistent -/
c_fn mayFree (o : Obj) : Bool := "lean_internal_get_rc((lean_object *)#1) <= 1"
/-- stores `i`, `decl` and the words 4 and 5 of the stack header `hdr` as the fixed arguments of `o` -/
c_fn setCtx (o : Obj) i decl (hdr : USize) : Unit :=
  "({ lean_object ** x_ = lean_closure_arg_cptr((lean_object *)#1); \
    uint64_t * h_ = (uint64_t *)#4; \
    lean_inc((lean_object *)#3); lean_inc((lean_object *)h_[4]); lean_inc((lean_object *)h_[5]); \
    x_[0] = (lean_object *)#2; x_[1] = (lean_object *)#3; \
    x_[2] = (lean_object *)h_[4]; x_[3] = (lean_object *)h_[5]; lean_box(0); })"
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
/-- the entry `arity ≤ 16` of `bc_cstub_table` -/
c_fn cstub arity := "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"
c_fn freeObject (o : Obj) : Unit := "(lean_free_object((lean_object *)#1), lean_box(0))"
/-- copies the `n` words at `src` to `dst` -/
c_fn copyWords (dst src : USize) n : Unit :=
  "(__builtin_memcpy((void *)#1, (void *)#2, 8 * #3), lean_box(0))"
/-- increments the reference counts of the `n` objects at `a` -/
c_fn incWords (a : USize) n : Unit :=
  "({ for (size_t i_ = 0; i_ < #2; i_++) lean_inc(((lean_object **)#1)[i_]); lean_box(0); })"
c_fn siteCall (fp : FramePtr) c :=
  "({ extern uint64_t bc_site_call(void *, uint64_t *); \
    bc_site_call((void *)#2, (uint64_t *)#1); })"
c_fn loadConst c := "({ extern uint64_t bc_load_const(void *); bc_load_const((void *)#1); })"
/--
`c_ncall m` declares `ncallm w f a0 a1 …`, the call of the native function `f` with `m` objects. The
result is an integer of `w` bytes or, for `w = 8`, an object. An argument can also be an integer that
is zero-extended to 64 bits, see `Lower.maxUnboxedArgs`. As an example, the code of `ncall2`
for `w = 1` is

  (uint64_t)((uint8_t (*)(lean_object *, lean_object *))f)((lean_object *)a0, (lean_object *)a1)
-/
local macro "c_ncall " m:num : command => do
  let m := m.getNat
  let types := if m == 0 then "void" else ", ".intercalate (List.replicate m "lean_object *")
  let args := ", ".intercalate ((List.range m).map fun i => s!"(lean_object *)#{i + 3}")
  let call (result : String) := s!"(uint64_t)(({result} (*)({types}))#2)({args})"
  let code := "(#1 == 1 ? " ++ call "uint8_t" ++ " : #1 == 2 ? " ++ call "uint16_t" ++
    " : #1 == 4 ? " ++ call "uint32_t" ++ " : " ++ call "uint64_t" ++ ")"
  let as := (Array.range m).map fun i => mkIdent (.mkSimple s!"a{i}")
  let as := #[mkIdent `w, mkIdent `f] ++ as
  let code := Syntax.mkStrLit code
  let f := mkIdent (.mkSimple s!"ncall{m}")
  `(@[extern $(mkIdent `c):ident inline $code] opaque $f ($as* : UInt64) : BaseIO UInt64)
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
c_fn link (fp : FramePtr) (rt : USize) : Unit :=
  "({ extern void bc_link(void *, uint64_t *); bc_link((void *)#2, (uint64_t *)#1); lean_box(0); })"
c_fn checkMemory : Unit :=
  "({ extern void bc_check_memory(void); bc_check_memory(); lean_box(0); })"
/-- the size of a stack minus 1; the stack is aligned to its size -/
@[extern c inline "({ extern uint64_t bc_stack_mask; bc_stack_mask; })"]
opaque stackMask : BaseIO USize
/-- the address of the header of the stack with the frame `fp` -/
@[inline] def header (fp : FramePtr) : BaseIO USize := return fp.addr &&& ~~~(← stackMask)
/-- the word `i` of the header of the stack with the frame `fp`, see `ir_bytecode.h` -/
@[inline] def headerWord (fp : FramePtr) (i : USize) : BaseIO UInt64 := do
  ld64 ((← header fp) + 8 * i)
/-- throws a stack space exception if the offset `fp &&& mask` is greater than `mask - headroom` -/
c_fn checkStackAt (fp : FramePtr) (mask : USize) headroom : Unit :=
  "({ if (__builtin_expect((#1 & #2) > #2 - #3, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
/-- throws a stack space exception if a frame at `fp` overflows the stack -/
@[inline] def checkStack (fp : FramePtr) : BaseIO Unit := do
  checkStackAt fp (← stackMask) IR.Stack.headroom
/-- throws a stack space exception if the native stack pointer is below `limit` -/
c_fn checkNativeStack limit : Unit :=
  "({ if (__builtin_expect((uint64_t)__builtin_frame_address(0) < #1, 0)) { \
    extern void bc_stack_overflow(void) __attribute__((noreturn)); bc_stack_overflow(); } \
    lean_box(0); })"
c_fn unreachable :=
  "({ extern void bc_unreachable(void) __attribute__((noreturn)); bc_unreachable(); (uint64_t)0; })"
/-- the address `bc_rt_table + off` -/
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
/-- whether the natural number `i` is an index of the array `a` -/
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

/-- the control of the bytecode interpreter: where it is in the code, and where it returns to C -/
structure Control where
  /-- the current instruction -/
  ip : CodePtr
  /-- the constants of the current function -/
  pool : ConstantPool
  /-- the frame of the current entry from C, where the return records end -/
  base : FramePtr

abbrev BytecodeInterpM := ReaderT Control StackFrameM

@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1

/-- the current frame -/
@[inline] def getFp : BytecodeInterpM FramePtr := readThe FramePtr
/-- operand `i` of the current instruction -/
@[inline] def opnd (i : Nat) : BytecodeInterpM UInt64 := return (← read).ip.opnd i
/-- the slot of operand `i` -/
@[inline] def arg (i : Nat) : BytecodeInterpM UInt64 := do
  (← getFp).getSlot (← opnd i).toUSize
@[inline] def obj (i : Nat) : BytecodeInterpM Obj := return .ofBits (← arg i)
/-- the constant `i` of the current function; the constant 0 is the size of its frame -/
@[inline] def const (i : UInt64) : BytecodeInterpM UInt64 := return (← read).pool.get i
/-- the end of the current frame, where the frame of a callee starts -/
@[inline] def frameEnd : BytecodeInterpM FramePtr :=
  return ⟨(← getFp).addr + (← const 0).toUSize⟩
/-- stores the end of the current frame in the stack header, before an operation that can run other
code of the interpreter -/
@[inline] def sync : BytecodeInterpM Unit := do
  st64 (← header (← getFp)) (← frameEnd).addr.toUInt64
@[inline] def decRef (o : Obj) : BytecodeInterpM Unit := do
  if ← mayFree o then sync
  o.decRef
@[inline] def dec (o : Obj) : BytecodeInterpM Unit := do
  unless isScalar o.bits do decRef o
/-- the parallel move of the slot of operand `m + i` to the slot of operand `i`, for `i < m` -/
@[inline] def moveSlots (m : Nat) : BytecodeInterpM Unit := do
  moves (← getFp) (← read).ip m.toUInt64

/--
The `bc_rt` of the closure `f` that `papply_m` applies if the op can enter its bytecode, else `0`. The
op can enter it if `f` is a closure of a bytecode function for the current environment and options
(words 4 and 5 of the stack header), misses `m` arguments and has an arity of at most 16. The
fixed arguments of `f` are `[index, decl, env, opts, args...]`, see `bc_call_closure`.
-/
@[inline] def papplyRt (f : Obj) (m : UInt64) : BytecodeInterpM USize := do
  if isScalar f.bits then return 0
  let ar ← closureArity f
  if ar != (← closureNumFixed f) + m || ar > 16 then return 0
  if (← closureFun f) != (← cstub ar) then return 0
  let xs ← closureArgs f
  let fp ← getFp
  if (← ld64 (xs + 16)) != (← headerWord fp 4) then return 0
  if (← ld64 (xs + 24)) != (← headerWord fp 5) then return 0
  let rt := rtOf ((← ld64 xs) >>> 1)
  if (← ld64 (xs + 8)) == (← ld64 (rt + rtDeclOff)) then return rt else return 0

/-! The ops. The definitions up to `step` are `macro_inline`, so that they have no compiled code of
their own. `k` runs the current instruction. -/

variable (k : BytecodeInterpM UInt64)

/-- continues at `ip` in the function with the frame `fp` and the constant pool `pool` -/
@[macro_inline] def goto (fp : FramePtr) (ip : CodePtr) (pool : ConstantPool) :
    BytecodeInterpM UInt64 :=
  withTheReader FramePtr (fun _ => fp) <| withReader (fun c => { c with ip, pool }) k
/-- continues after the current instruction, which has `n` operands -/
@[macro_inline] def next (n : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun c => { c with ip := c.ip.next n }) k
/-- continues at the branch target in operand `i` -/
@[macro_inline] def jump (i : Nat) : BytecodeInterpM UInt64 :=
  withReader (fun c => { c with ip := c.ip.jump i }) k
/-- stores `v` in the slot of operand 0, then `next k n` -/
@[macro_inline] def put (n : Nat) (v : UInt64) : BytecodeInterpM UInt64 := do
  (← getFp).setSlot (← opnd 0).toUSize v
  next k n
/-- enters `rt` on the frame `fp` -/
@[macro_inline] def enter (fp : FramePtr) (rt : USize) : BytecodeInterpM UInt64 := do
  goto k fp (← rtCode rt) (← rtConsts rt)
/-- Enters `rt` on the frame at `frameEnd`. The return record returns to the instruction after the
current one, which has `n` operands, and its result goes to operand 0. -/
@[macro_inline] def call (rt : USize) (n : Nat) : BytecodeInterpM UInt64 := do
  let fp ← frameEnd
  checkStack fp
  let r := fp.addr - record.toUSize
  st64 r (← getFp).addr.toUInt64
  st64 (r + 8) (← read).pool.addr.toUInt64
  st64 (r + 16) ((← read).ip.next n).addr.toUInt64
  st64 (r + 24) ((← getFp).addr.toUInt64 + (← opnd 0))
  enter k fp rt

/-- `f 0; …; f (m - 1)` for `m ≤ 8` -/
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

/-- returns `v` to the caller in the last return record, or to C if there is none -/
@[macro_inline] def ret (v : UInt64) : BytecodeInterpM UInt64 := do
  let fp ← getFp
  if fp == (← read).base then return v
  else
    let r := fp.addr - record.toUSize
    st64 (← ld64 (r + 24)).toUSize v
    goto k ⟨(← ld64 r).toUSize⟩ ⟨(← ld64 (r + 16)).toUSize⟩ ⟨(← ld64 (r + 8)).toUSize⟩

/-- stores the operand `i₀ + i` in the word `n + i` after the end of the frame -/
@[macro_inline] def storeArg (n : UInt64) (i₀ i : Nat) : BytecodeInterpM Unit := do
  (← frameEnd).setSlot (8 * (n + i.toUInt64)).toUSize (← arg (i₀ + i))

/-- `pcallm A X0 … F` -/
@[macro_inline] def pcall (m : Arity) : BytecodeInterpM UInt64 := do
  forN m (storeArg 0 1)
  call k (rtOf (← opnd (1 + m.toNat))) (2 + m.toNat)

/-- `papply_m A B X0 …`. If the op enters the bytecode of the closure `B`, the callee gets the
arguments of the closure and `X0 …`, and the closure is consumed as by `lean_apply_m`. Then no `dec`
frees an object: the environment and the options of the interpreter are those of the closure, and the
environment refers to the declaration. -/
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

/-- stores the operand `i₀ + i` in the field `i` of `o` -/
@[macro_inline] def storeField (o : Obj) (i₀ i : Nat) : BytecodeInterpM Unit := do
  o.setField i (← obj (i₀ + i))

/-- stores the operands `i₀ + i` in the fields of `o`, and `o` in the slot of operand 0 -/
@[macro_inline] def setFields (m : Arity) (i₀ : Nat) (o : Obj) : BytecodeInterpM UInt64 := do
  forN m (storeField o i₀)
  put k (i₀ + m.toNat) o.bits

/-- `ctorm A B C X0 …` -/
@[macro_inline] def ctor (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 3 (← Obj.allocCtor (← opnd 1) m.toNat.toUInt64 (← opnd 2))

/-- the object of `reusem A B C D X0 …` and `reuse_n A B C D E`: the object `B`, with the tag in the low
byte of `C` if `C` has the bit 8, or a new object if `B` is a scalar -/
@[macro_inline] def reuseCell (m : UInt64) : BytecodeInterpM Obj := do
  let o ← obj 1
  let c ← opnd 2
  if isScalar o.bits then Obj.allocCtor (c &&& 255) m (← opnd 3)
  else
    if c >>> 8 != 0 then o.setTag c
    return o

@[macro_inline] def reuse (m : Arity) : BytecodeInterpM UInt64 := do
  setFields k m 4 (← reuseCell m.toNat.toUInt64)

/-- `jmp_movm A1 … B1 … L` and `tailcall_movm A1 … B1 … F` -/
@[macro_inline] def jmpMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots m.toNat
  jump k (2 * m.toNat)
@[macro_inline] def tailcallMov (m : Arity) : BytecodeInterpM UInt64 := do
  moveSlots m.toNat
  enter k (← getFp) (rtOf (← opnd (2 * m.toNat)))

/-- `ncallm_w A X0 … F` -/
@[macro_inline] def ncall (m : Arity) (w : Width) : BytecodeInterpM UInt64 := do
  let f ← const (← opnd (1 + m.toNat))
  let w := match w with
    | .b8 => 8 | .b4 => 4 | .b2 => 2 | .b1 => 1
  sync
  let v ← match m with
    | .a0 => ncall0 w f
    | .a1 => do ncall1 w f (← arg 1)
    | .a2 => do ncall2 w f (← arg 1) (← arg 2)
    | .a3 => do ncall3 w f (← arg 1) (← arg 2) (← arg 3)
    | .a4 => do ncall4 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4)
    | .a5 => do ncall5 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5)
    | .a6 => do ncall6 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6)
    | .a7 => do
      ncall7 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6) (← arg 7)
    | .a8 => do
      ncall8 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6) (← arg 7)
        (← arg 8)
    | .a9 => do
      ncall9 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6) (← arg 7)
        (← arg 8) (← arg 9)
    | .a10 => do
      ncall10 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6)
        (← arg 7) (← arg 8) (← arg 9) (← arg 10)
    | .a11 => do
      ncall11 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6)
        (← arg 7) (← arg 8) (← arg 9) (← arg 10) (← arg 11)
    | .a12 => do
      ncall12 w f (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6)
        (← arg 7) (← arg 8) (← arg 9) (← arg 10) (← arg 11) (← arg 12)
  put k (2 + m.toNat) v

/-- `p A X0 …` for the function `f` of `lean.h` -/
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

/-- whether the constant site `i` at the address `site` holds its value -/
@[macro_inline] def isLoaded (i : UInt64) (site : USize) : BytecodeInterpM Bool := do
  let fp ← getFp
  if i < (← headerWord fp 3) then return (← ld64 site) == (← headerWord fp 6) else return false

/-- One instruction of the bytecode. No two arms have the same code: the compiler merges equal arms,
and then the arms share one dispatch. -/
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
  | .ncall0_u64 => ncall k .a0 .b8 | .ncall0_u32 => ncall k .a0 .b4
  | .ncall0_u16 => ncall k .a0 .b2 | .ncall0_u8 => ncall k .a0 .b1
  | .ncall1_u64 => ncall k .a1 .b8 | .ncall1_u32 => ncall k .a1 .b4
  | .ncall1_u16 => ncall k .a1 .b2 | .ncall1_u8 => ncall k .a1 .b1
  | .ncall2_u64 => ncall k .a2 .b8 | .ncall2_u32 => ncall k .a2 .b4
  | .ncall2_u16 => ncall k .a2 .b2 | .ncall2_u8 => ncall k .a2 .b1
  | .ncall3_u64 => ncall k .a3 .b8 | .ncall3_u32 => ncall k .a3 .b4
  | .ncall3_u16 => ncall k .a3 .b2 | .ncall3_u8 => ncall k .a3 .b1
  | .ncall4_u64 => ncall k .a4 .b8 | .ncall4_u32 => ncall k .a4 .b4
  | .ncall4_u16 => ncall k .a4 .b2 | .ncall4_u8 => ncall k .a4 .b1
  | .ncall5_u64 => ncall k .a5 .b8 | .ncall5_u32 => ncall k .a5 .b4
  | .ncall5_u16 => ncall k .a5 .b2 | .ncall5_u8 => ncall k .a5 .b1
  | .ncall6_u64 => ncall k .a6 .b8 | .ncall6_u32 => ncall k .a6 .b4
  | .ncall6_u16 => ncall k .a6 .b2 | .ncall6_u8 => ncall k .a6 .b1
  | .ncall7_u64 => ncall k .a7 .b8 | .ncall7_u32 => ncall k .a7 .b4
  | .ncall7_u16 => ncall k .a7 .b2 | .ncall7_u8 => ncall k .a7 .b1
  | .ncall8_u64 => ncall k .a8 .b8 | .ncall8_u32 => ncall k .a8 .b4
  | .ncall8_u16 => ncall k .a8 .b2 | .ncall8_u8 => ncall k .a8 .b1
  | .ncall9_u64 => ncall k .a9 .b8 | .ncall9_u32 => ncall k .a9 .b4
  | .ncall9_u16 => ncall k .a9 .b2 | .ncall9_u8 => ncall k .a9 .b1
  | .ncall10_u64 => ncall k .a10 .b8 | .ncall10_u32 => ncall k .a10 .b4
  | .ncall10_u16 => ncall k .a10 .b2 | .ncall10_u8 => ncall k .a10 .b1
  | .ncall11_u64 => ncall k .a11 .b8 | .ncall11_u32 => ncall k .a11 .b4
  | .ncall11_u16 => ncall k .a11 .b2 | .ncall11_u8 => ncall k .a11 .b1
  | .ncall12_u64 => ncall k .a12 .b8 | .ncall12_u32 => ncall k .a12 .b4
  | .ncall12_u16 => ncall k .a12 .b2 | .ncall12_u8 => ncall k .a12 .b1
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
  step (fun c fp => run fp c.ip c.pool c.base) { ip, pool, base } fp

/-- a call from C of the function of `rt` on the frame `fp` -/
@[export lean_bc_enter]
def enterFromC (fp : FramePtr) (rt : USize) : BaseIO UInt64 := do
  checkStack fp
  checkNativeStack (← headerWord fp 2)
  run fp (← rtCode rt) (← rtConsts rt) fp

end Lean.Compiler.Bytecode.Loop
