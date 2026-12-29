/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import all Lean.Compiler.IR.Machine
import Lean.Compiler.Bytecode.Loop
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.While

/-!
The lowering of IR declarations to the bytecode that `Lean.Compiler.Bytecode.Loop.run` executes.

An instruction is a sequence of 32-bit words: the op word, then the word of each operand `i` of
`Loop.step`. The low 16 bits of the op word hold the constructor index of the `Op`, the high 16 bits
are zero. The constant 0 of a function is the size of its frame.

A frame is an array of 8-byte slots, and an operand names a slot by its byte offset. The parameters
take the first slots, and each variable takes the slot after those of the variables in scope. Hence the
arms of a `case` share their slots. The parameters of a join point `j` follow the variables in scope at
its declaration, and the body of `j` shares the slots after them with the code that jumps to `j`. The
temporaries of an instruction follow the variables in scope at the instruction. The last `record` bytes
of the frame hold the return record of a call. As an example, the body of `f x_1 x_2`

  case x_1 of
  | 0 => let x_3 : obj := proj[1] x_2; ret x_3
  | 1 => let x_4 : obj := proj[0] x_2; ret x_4

becomes

  br_tag_eq 0 0 L; load64 16 8 8; ret 16; L: load64 16 8 16; ret 16

because `x_3` and `x_4` both take the slot at byte offset 16, and the field `i` of an object is at byte
offset `8 + 8 * i`.
-/

namespace Lean.Compiler.Bytecode.Lower

open IR

open Bytecode.Loop (Op record)
open Obj (fieldOffset)

set_option autoImplicit false

/-- the index of the bytecode function of `d` -/
@[extern "lean_bc_fn_index"] opaque getFnIndex (d : @& Decl) : BaseIO UInt32
/-- a call site of `fn` for the op `site_call`, or a partial application if `pap`; `args` are slots -/
@[extern "lean_bc_site"]
opaque newSite (fn mod : @& Name) (args : @& Array UInt32) (pap : Bool) : BaseIO UInt64
/-- a site of the constant `fn` of type `ty` for the op `ldconst` -/
@[extern "lean_bc_const_site"]
opaque newConstSite (fn mod : @& Name) (ty : @& IRType) : BaseIO UInt64
/-- the index of a constant site in the constant table of a thread -/
@[extern "lean_bc_const_index"] opaque constIndex (site : UInt64) : UInt32
/-- the C function of a closure of arity `arity` of a bytecode function -/
@[extern "lean_bc_cstub_addr"] opaque cstubAddr (arity : UInt32) : UInt64
/-- whether the process has a memory limit -/
@[extern "lean_bc_has_memory_limit"] opaque hasMemoryLimit : BaseIO Bool

/-! The output: the words and the constant pool of the function that is lowered -/

/-- appends a word -/
@[extern "lean_bc_word"] opaque word (w : UInt32) : BaseIO Unit
/-- appends `v` to the constant pool and the index of `v` to the words -/
@[extern "lean_bc_const"] opaque const (v : UInt64) : BaseIO Unit
@[extern "lean_bc_num_words"] opaque numWords : BaseIO UInt32
@[extern "lean_bc_word_at"] opaque wordAt (i : UInt32) : BaseIO UInt32
/-- sets the word `i` to `w` -/
@[extern "lean_bc_patch"] opaque patch (i w : UInt32) : BaseIO Unit
/-- removes the words from the word `n` on -/
@[extern "lean_bc_shrink"] opaque shrink (n : UInt32) : BaseIO Unit

@[extern c inline "(uint32_t)#1"] opaque opNum (op : Op) : UInt32
/-- the op of the `lean.h` function `fn`; a `USize` is a `UInt64` -/
def primOp? : String → Option Op
  | "lean_nat_add" => some .natAdd | "lean_nat_sub" => some .natSub
  | "lean_nat_dec_eq" => some .natDecEq | "lean_nat_dec_lt" => some .natDecLt
  | "lean_nat_dec_le" => some .natDecLe | "lean_uint32_add" => some .uint32Add
  | "lean_uint32_sub" => some .uint32Sub | "lean_uint32_dec_eq" => some .uint32DecEq
  | "lean_uint32_dec_lt" => some .uint32DecLt | "lean_uint32_to_nat" => some .uint32ToNat
  | "lean_uint64_dec_eq" | "lean_usize_dec_eq" => some .uint64DecEq
  | "lean_uint64_dec_lt" | "lean_usize_dec_lt" => some .uint64DecLt
  | "lean_unbox_uint64" => some .unboxUInt64 | "lean_box_uint64" => some .boxUInt64
  | "lean_array_get_size" => some .arrayGetSize
  | "lean_array_get_borrowed" => some .arrayGetBorrowed
  | "lean_array_fget_borrowed" => some .arrayFGetBorrowed
  | "lean_string_length" => some .stringLength | "lean_nat_mul" => some .natMul
  | "lean_nat_mod" => some .natMod | "lean_int_dec_eq" => some .intDecEq
  | "lean_uint32_mul" => some .uint32Mul | "lean_uint32_shift_right" => some .uint32ShiftRight
  | "lean_uint32_dec_le" => some .uint32DecLe
  | "lean_uint64_add" | "lean_usize_add" => some .uint64Add
  | "lean_uint64_mul" | "lean_usize_mul" => some .uint64Mul
  | "lean_uint64_xor" | "lean_usize_xor" => some .uint64Xor
  | "lean_uint64_shift_right" | "lean_usize_shift_right" => some .uint64ShiftRight
  | "lean_uint64_to_usize" => some .mov | "lean_usize_of_nat" => some .usizeOfNat
  | "lean_array_uget_borrowed" => some .arrayUGetBorrowed | "lean_array_uset" => some .arrayUSet
  | "lean_array_set" => some .arraySet | "lean_array_swap" => some .arraySwap
  | "lean_uint64_sub" | "lean_usize_sub" => some .uint64Sub
  | "lean_uint64_land" | "lean_usize_land" => some .uint64LAnd
  | "lean_uint64_lor" | "lean_usize_lor" => some .uint64LOr
  | "lean_uint64_shift_left" | "lean_usize_shift_left" => some .uint64ShiftLeft
  | "lean_uint64_dec_le" | "lean_usize_dec_le" => some .uint64DecLe
  | "lean_uint64_mix_hash" => some .uint64MixHash | "lean_uint32_land" => some .uint32LAnd
  | "lean_uint32_lor" => some .uint32LOr | "lean_uint32_xor" => some .uint32Xor
  | "lean_uint32_shift_left" => some .uint32ShiftLeft | "lean_uint8_dec_eq" => some .uint8DecEq
  | "lean_uint8_dec_lt" => some .uint8DecLt | "lean_uint8_dec_le" => some .uint8DecLe
  | "lean_float_add" => some .floatAdd | "lean_float_sub" => some .floatSub
  | "lean_float_mul" => some .floatMul | "lean_float_div" => some .floatDiv
  | "lean_float_decLt" => some .floatDecLt | "lean_float_decLe" => some .floatDecLe
  | "lean_array_fget" => some .arrayFGet | "lean_array_uget" => some .arrayUGet
  | "lean_array_fset" => some .arrayFSet | "lean_usize_to_nat" => some .usizeToNat
  | "lean_int_add" => some .intAdd | "lean_int_sub" => some .intSub | "lean_int_mul" => some .intMul
  | "lean_int_dec_lt" => some .intDecLt | "lean_byte_array_fget" => some .byteArrayFGet
  | "lean_byte_array_uget" => some .byteArrayUGet
  | "lean_string_utf8_get_fast" => some .stringGetFast
  | "lean_string_utf8_next_fast" => some .stringNextFast | "lean_uint8_add" => some .uint8Add
  | "lean_uint8_sub" => some .uint8Sub | "lean_ensure_exclusive_array" => some .arrayEnsureExclusive
  | "lean_array_fset_exclusive_no_dec" => some .arrayFSetExclusiveNoDec
  | "lean_array_uset_exclusive_no_dec" => some .arrayUSetExclusiveNoDec
  | _ => none

/-- the C name of the standard `extern` entry of `d` for the C backend -/
@[export lean_bc_extern_c_name]
def externCName? : Decl → Option String
  | .extern _ _ _ ext => match getExternEntryFor ext `c with
    | some (.standard _ fn) => some fn
    | _ => none
  | _ => none

/-- What the interpreter knows about a declaration. An address `0` stands for a missing function. -/
structure Symbol where
  decl : Decl
  /-- the native function that takes and returns boxed values -/
  boxedAddr : USize := 0
  /-- the native function that takes and returns unboxed values, if `ncallm` can call it -/
  addr : USize := 0
  /-- whether the declaration is `extern` or compiled; if not, the other fields have their default
  values -/
  native : Bool := false
  /-- the function of `lean.h` if it has an op -/
  primOp? : Option Op := none

/-- whether the native code of `d` takes no argument for a parameter of type `ty`; a C function has
no erased parameters, but a compiled Lean function has them -/
@[inline] def skips (d : @& Decl) (ty : @& IRType) : Bool :=
  ty.isVoid || ty.isErased && (externCName? d).isSome

/--
The largest number of arguments that `ncallm` can pass to the native function of `d`. In the C type of
the call, all parameters are objects and the result is an integer. The parameters of `d` can also be
integers, and its result can be an object. The call relies on the calling convention, which passes
integers and objects in the same registers and stack slots;
`script/ubsan-ignorelist.txt` exempts these calls from the type check of the sanitizer. Apple's ABI
for arm64 packs integers narrower than 64 bits after the first 8 arguments on the stack.
-/
def maxUnboxedArgs (d : @& Decl) : Nat :=
  if d.params.any (·.ty matches .uint8 | .uint16 | .uint32) then 8 else 12

@[export lean_bc_mk_symbol]
def mkSymbol (d : Decl) (boxedAddr addr : USize) : Option Symbol :=
  if boxedAddr == 0 then some { decl := d, native := d.isExtern } else
  let float (ty : IRType) := ty matches .float | .float32
  let arity := d.params.countP (!skips d ·.ty)
  let direct := arity ≤ maxUnboxedArgs d && !float d.resultType && !d.params.any (float ·.ty)
  some {
    decl := d, boxedAddr, native := true
    addr := if direct then addr else 0
    primOp? := externCName? d >>= primOp? |>.filter (·.primArity == arity) }

/-- the symbol `fn` of the module `mod`, if the current interpreter knows it -/
@[extern "lean_bc_symbol"] opaque getSymbol (fn mod : @& Name) : BaseIO (Option Symbol)

/--
A branch target. The label `0` is the entry of the function, the label `j + 1` is the join point `j`,
and the labels after these come from `newLabels`.
-/
abbrev Label := Nat

structure State where
  /--
  The last branch operand with the target `l` for each label `l` that is not placed yet, or `0`. This
  operand holds the index of the previous branch operand with the same target, see `place`.
  -/
  labels : Array UInt32
  /-- the slot of the first parameter and the number of parameters of each declared join point; the
  parameters have consecutive slots -/
  jps : Array (Option (UInt32 × Nat))
  /-- the value of `numWords` after the last `jmp`, or `0` if a label follows it -/
  jmpEnd : UInt32 := 0
  /-- the slot of each declared variable, or `noSlot` -/
  slots : Array UInt32
  /-- the number of slots of the variables in scope -/
  numVars : UInt32 := 0
  /-- the number of slots in use: those of the variables in scope and the temporaries -/
  numSlots : UInt32 := 0
  /-- the maximum of `numSlots` so far -/
  maxSlots : UInt32 := 0
  /-- whether the lowering does not support the declaration -/
  failed : Bool := false

/-- no byte offset of a slot, because these are multiples of 8 -/
abbrev noSlot : UInt32 := 1

/-- lowers the body of the function in the reader -/
abbrev LowerM := ReaderT FunId (StateRefT State BaseIO)

def unsupported : LowerM Unit := modify fun s => { s with failed := true }

/-! Emission of instructions -/

def emit0 (op : Op) : LowerM Unit := word (opNum op)
def emit1 (op : Op) (a : UInt32) : LowerM Unit := do word (opNum op); word a
def emit2 (op : Op) (a b : UInt32) : LowerM Unit := do word (opNum op); word a; word b
def emit3 (op : Op) (a b c : UInt32) : LowerM Unit := do word (opNum op); word a; word b; word c
def emit4 (op : Op) (a b c d : UInt32) : LowerM Unit := do emit3 op a b c; word d
/-- the op `opn` of the consecutive ops `op1`, `op2`, … -/
def emitN (op1 : Op) (n : Nat) : LowerM Unit := word (opNum op1 + n.toUInt32 - 1)

/-! Further operands of the last instruction -/

/--
The branch operand with the target `l`. A branch operand holds the distance from itself to its target
in words.
-/
def target (l : Label) : LowerM Unit := do
  let i ← numWords
  if l == 0 then word (0 - i)
  else word (← modifyGet fun s => (s.labels[l]!, { s with labels := s.labels.set! l i }))

/-! Labels -/

/-- `n` new labels with consecutive numbers; the result is the first one -/
def newLabels (n : Nat) : LowerM Label :=
  modifyGet fun s => (s.labels.size, { s with labels := Nat.iterate (·.push 0) n s.labels })

def jmp (l : Label) : LowerM Unit := do
  emit0 .jmp
  target l
  let size ← numWords
  modify fun s => { s with jmpEnd := size }

/-- sets the target of the branch operands in the chain from `i`, see `State.labels`, to `pos` -/
partial def resolve (i pos : UInt32) : BaseIO Unit := do
  if i != 0 then
    let prev ← wordAt i
    patch i (pos - i)
    resolve prev pos

/-- places `l` after the last word; a `jmp l` directly before it is removed -/
def place (l : Label) : LowerM Unit := do
  let size ← numWords
  let (i, afterJmp) ← modifyGet fun s =>
    ((s.labels[l]!, s.jmpEnd == size), { s with labels := s.labels.set! l 0, jmpEnd := 0 })
  if afterJmp && i + 1 == size then
    let prev ← wordAt i
    let size := i - 1
    shrink size
    resolve prev size
  else resolve i size

/-! Slots and moves -/

/-- the slot of `x`: the byte offset in the frame -/
def slot (x : VarId) : LowerM UInt32 := do
  let i := (← get).slots[x.idx]?.getD noSlot
  if i == noSlot then unsupported
  return i

/-- a new temporary -/
def temp : LowerM UInt32 :=
  modifyGet fun s =>
    let n := s.numSlots + 1
    (s.numSlots * 8, { s with numSlots := n, maxSlots := max s.maxSlots n })

/-- makes the first `n` slots a part of the frame that no temporary uses -/
def reserve (n : UInt32) : LowerM Unit :=
  modify fun s =>
    let n := max s.numSlots n
    { s with numSlots := n, maxSlots := max s.maxSlots n }

/-- ends the use of all temporaries -/
def freeTemps : LowerM Unit := modify fun s => { s with numSlots := s.numVars }

/-- brings `x` into scope and ends the use of all temporaries; the result is the slot of `x` -/
def declare (x : VarId) : LowerM UInt32 := do
  unless x.idx < (← get).slots.size do unsupported
  modifyGet fun s =>
    let i := s.numVars * 8
    let n := s.numVars + 1
    (i, { s with
      slots := s.slots.setIfInBounds x.idx i, numVars := n, numSlots := n, maxSlots := max s.maxSlots n })

/-- frees all slots but the first `n`, which belong to variables in scope -/
def leaveScope (n : UInt32) : LowerM Unit := modify fun s => { s with numVars := n, numSlots := n }

/-- the slot of `a`; an erased argument becomes a temporary with the value `box 0` -/
def argSlot : Arg → LowerM UInt32
  | .var x => slot x
  | .erased => do let t ← temp; emit2 .movi t 1; return t

/-- `dst := a` -/
def moveArg (dst : UInt32) : Arg → LowerM Unit
  | .var x => do let x ← slot x; if x != dst then emit2 .mov dst x
  | .erased => emit2 .movi dst 1

/-- moves `args` to consecutive temporaries; the result is the first one -/
def moveToTemps (args : @& Array Arg) : LowerM UInt32 := do
  let ts ← args.mapM fun _ => temp
  for h : i in *...args.size do moveArg ts[i]! args[i]
  return ts[0]!

/-- the parallel move of `args[i]` to the slot `dst + 8 * i` by `mov` and `movi` -/
def parallelMove (dst : UInt32) (args : @& Array Arg) : LowerM Unit := do
  let dstEnd := dst + 8 * args.size.toUInt32
  let slots := (← get).slots
  let conflict := args.size.any fun i h => match args[i] with
    | .var x =>
      let x := slots[x.idx]?.getD noSlot
      x != dst + 8 * i.toUInt32 && dst ≤ x && x < dstEnd
    | .erased => false
  if conflict then
    let t ← moveToTemps args
    for i in *...args.size do emit2 .mov (dst + 8 * i.toUInt32) (t + 8 * i.toUInt32)
  else
    for h : i in *...args.size do moveArg (dst + 8 * i.toUInt32) args[i]

/--
The parallel move of `args[i]` to the slot `dst + 8 * i` and a transfer of control. For at most eight arguments, the moves
between different slots become one instruction, the op `opMov1` for one move and the following ops for
more, and `finish` emits its last operand. Without such an instruction, `plain` runs after the moves.
-/
@[inline] def moveThen (opMov1 : Op) (dst : UInt32) (args : @& Array Arg)
    (finish plain : LowerM Unit) : LowerM Unit := do
  reserve (dst / 8 + args.size.toUInt32)
  if args.size ≤ 8 then
    let xs ← args.mapM argSlot
    let moves := (Array.range xs.size).filter fun i => xs[i]! != dst + 8 * i.toUInt32
    if moves.isEmpty then plain
    else
      emitN opMov1 moves.size
      moves.forM fun i => word (dst + 8 * i.toUInt32)
      moves.forM fun i => word xs[i]!
      finish
  else
    parallelMove dst args
    plain

/-! Expressions -/

def emitConst (dst : UInt32) (v : UInt64) : LowerM Unit :=
  if v ≤ 0xffffffff then emit2 .movi dst v.toUInt32
  else do emit1 .movk dst; const v

/-- the position of `ty` in the op families from `load64`, `store64` and `ncallm_u64` on -/
def widthIdx (ty : IRType) : Nat := ty.width.ctorIdx

/-- stores `args` in the object in the slot `dst` from the byte offset `off` on -/
def storeFields (dst off : UInt32) (args : @& Array Arg) : LowerM Unit := do
  for h : i in *...args.size do emit3 .store64 dst (off + 8 * i.toUInt32) (← argSlot args[i])

/-- whether the op family `ctorn` or `reusen` covers `c` -/
def hasCtorOp (c : @& CtorInfo) (args : @& Array Arg) : Bool :=
  1 ≤ args.size && args.size ≤ 8 && args.size == c.size

/--
`dst := fn args`, evaluated in C++, or `dst := pap fn args` if `pap`. The instruction looks `fn` up when
it runs, and throws if the interpreter does not know `fn` then. The call also throws if `fn` is an
`extern` declaration without native code.
-/
def emitSiteCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg)
    (pap := false) : LowerM Unit := do
  let args ← args.mapM argSlot
  emit1 .site_call dst; const (← newSite fn mod args pap)

/-- `dst := box x` for the value of the scalar type `ty` in the slot `x` -/
def emitBox (dst : UInt32) (ty : @& IRType) (x : UInt32) : LowerM Unit :=
  match ty with
  | .uint8 | .uint16 | .uint32 => emit2 .box dst x
  | .uint64 | .usize => emit2 .boxUInt64 dst x
  | .float => emit2 .box_float dst x
  | .float32 => emit2 .box_float32 dst x
  | _ => unsupported

/-- `dst := unbox x` for the scalar type `ty` and the object in the slot `x` -/
def emitUnbox (dst : UInt32) (ty : @& IRType) (x : UInt32) : LowerM Unit :=
  match ty with
  | .uint8 => emit2 .unbox8 dst x
  | .uint16 => emit2 .unbox16 dst x
  | .uint32 => emit2 .unbox dst x
  | .uint64 | .usize => emit2 .unboxUInt64 dst x
  | .float => emit2 .unbox_float dst x
  | .float32 => emit2 .unbox_float32 dst x
  | _ => unsupported

/--
`dst := addr args` for the native function of `d` that takes and returns boxed values. It consumes
its arguments. As an example, `x_3 : u8 := UInt8.mul x_1 x_2` becomes

  box t1 x_1; box t2 x_2; ncall2_u64 t3 t1 t2 F; unbox8 x_3 t3
-/
def emitBoxedCall (dst : UInt32) (addr : USize) (d : @& Decl) (args : @& Array Arg) :
    LowerM Unit := do
  let xs ← d.params.zip args |>.mapM fun (p, a) => do
    let x ← argSlot a
    if a matches .erased then return x
    if p.ty.isScalar then
      let t ← temp
      emitBox t p.ty x
      return t
    if p.borrow then emit1 .inc x
    return x
  let ret := d.resultType
  let res ← if ret.isScalar then temp else pure dst
  emitN .ncall0_u64 (4 * args.size + 1); word res; xs.forM (word ·); const addr.toUInt64
  if ret.isScalar then
    emitUnbox dst ret res
    if ret matches .uint64 | .usize | .float | .float32 then emit1 .dec res

/-- the arguments of the parameters that native code takes -/
@[inline] def nativeArgs (d : @& Decl) (args : Array Arg) : Array Arg := Id.run do
  let ps := d.params
  unless ps.any (skips d ·.ty) do return args
  let mut xs := #[]
  for h : i in *...ps.size do
    unless skips d ps[i].ty do xs := xs.push args[i]!
  return xs

def lowerCall (dst : UInt32) (sym : @& Symbol) (fn : @& FunId) (mod : @& Name)
    (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  unless d.params.size == args.size do return ← unsupported
  if sym.native then
    let xs := nativeArgs d args
    if let some op := sym.primOp? then
      let xs ← xs.mapM argSlot
      word (opNum op); word dst; xs.forM (word ·)
      return
    if sym.addr != 0 then
      let xs ← xs.mapM argSlot
      emitN .ncall0_u64 (4 * xs.size + widthIdx d.resultType + 1)
      word dst; xs.forM (word ·); const sym.addr.toUInt64
      return
    if sym.boxedAddr != 0 && args.size ≤ 12 then
      return ← emitBoxedCall dst sym.boxedAddr d args
    emitSiteCall dst fn mod args
  else
    let f ← getFnIndex d
    if args.size ≤ 8 then
      let xs ← args.mapM argSlot
      emitN .pcall1 args.size; word dst; xs.forM (word ·); word f
    else emit4 .pcall_n dst (← moveToTemps args) args.size.toUInt32 f

/-- see `Loop.closureFixed` -/
abbrev closureFixed : UInt32 := Loop.closureFixed.toUInt32

def lowerPap (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) : LowerM Unit := do
  let some sym ← getSymbol fn mod | emitSiteCall dst fn mod args (pap := true)
  let d := sym.decl
  let arity := d.params.size.toUInt32
  let n := args.size.toUInt32
  let argsOffset := 24
  if sym.boxedAddr != 0 then
    emit3 .alloc_closure dst arity n; const sym.boxedAddr.toUInt64
    storeFields dst argsOffset args
  else if sym.native then emitSiteCall dst fn mod args (pap := true)
  else
    let f ← getFnIndex d
    emit3 .alloc_closure dst (arity + closureFixed) (n + closureFixed)
    const (cstubAddr (arity + closureFixed))
    emit2 .set_ctx dst (f * 2 + 1)
    storeFields dst (argsOffset + 8 * closureFixed) args

def lowerExpr (dst : UInt32) (ty : @& IRType) (e : @& IR.Expr) : LowerM Unit := do
  freeTemps
  match e with
  | .ctor c args =>
    if c.isScalar then emitConst dst (2 * c.cidx.toUInt64 + 1)
    else if hasCtorOp c args then
      let xs ← args.mapM argSlot
      emitN .ctor1 args.size; word dst; word c.cidx.toUInt32; word c.scalarSize; xs.forM (word ·)
    else
      emit4 .alloc_ctor dst c.cidx.toUInt32 c.size.toUInt32 c.scalarSize
      storeFields dst (fieldOffset 0) args
  | .reset n x => emit3 .reset dst (← slot x) n.toUInt32
  | .reuse x c update args =>
    let x ← slot x
    if hasCtorOp c args then
      let xs ← args.mapM argSlot
      emitN .reuse1 args.size; word dst; word x
      word (c.cidx.toUInt32 ||| if update then 0x100 else 0); word c.scalarSize; xs.forM (word ·)
    else
      emit4 .reuse_n dst x (c.cidx.toUInt32 ||| if update then 0x100 else 0) c.scalarSize
      word c.size.toUInt32
      storeFields dst (fieldOffset 0) args
  | .proj i x | .uproj i x => emit3 .load64 dst (← slot x) (fieldOffset i)
  | .sproj n off x =>
    emitN .load64 (widthIdx ty + 1)
    word dst; word (← slot x); word (fieldOffset n + off.toUInt32)
  | .fap fn args mod =>
    if args.isEmpty then
      let site ← newConstSite fn mod ty
      emit2 .ldconst dst (constIndex site); const site
    else if let some sym ← getSymbol fn mod then lowerCall dst sym fn mod args
    else emitSiteCall dst fn mod args
  | .pap fn args mod => lowerPap dst fn mod args
  | .ap f args =>
    let f ← slot f
    if args.isEmpty then return ← unsupported
    if args.size ≤ 4 then
      let xs ← args.mapM argSlot
      emitN .papply_1 args.size; word dst; word f; xs.forM (word ·)
    else emit4 .apply_n dst f args.size.toUInt32 (← moveToTemps args)
  | .box ty x => emitBox dst ty (← slot x)
  | .unbox x => emitUnbox dst ty (← slot x)
  | .lit v =>
    let (v, isObj) := v.bits ty
    if isObj then emit1 .movk dst; const v; emit1 .inc_ref dst else emitConst dst v
  | .isShared x => emit2 .is_shared dst (← slot x)

/-! Function bodies -/

/-- lowers `dst := fn args; ret dst` -/
def lowerTailCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  freeTemps
  if fn == (← read) then
    return ← moveThen .jmp_mov1 0 args (target 0) (jmp 0)
  let some sym ← getSymbol fn mod
    | emitSiteCall dst fn mod args; emit1 .ret dst
  if sym.native || sym.decl.params.size != args.size then
    lowerCall dst sym fn mod args
    emit1 .ret dst
  else
    let f ← getFnIndex sym.decl
    moveThen .tailcall_mov1 0 args (word f) (emit1 .tailcall f)

partial def lowerBody (b : @& FnBody) : LowerM Unit := do
  match b with
  | .vdecl x ty e b =>
    let dst ← declare x
    if let (.fap fn args mod, .ret (.var y)) := (e, b) then
      if !args.isEmpty && x == y then
        return ← lowerTailCall dst fn mod args
    if let .proj i y := e then
      if let .inc z 1 _ _ b := b then
        if z == x then
          emit3 .proj_inc dst (← slot y) (fieldOffset i)
          return ← lowerBody b
    lowerExpr dst ty e
    lowerBody b
  | .jdecl j xs v b =>
    unless j.idx < (← get).jps.size do return ← unsupported
    let firstParam := (← get).numVars * 8
    xs.forM fun x => discard <| declare x.x
    modify fun s => { s with jps := s.jps.set! j.idx (some (firstParam, xs.size)) }
    let n := (← get).numVars
    lowerBody b
    place (j.idx + 1)
    leaveScope n
    lowerBody v
  | .set x i y b => freeTemps; emit3 .store64 (← slot x) (fieldOffset i) (← argSlot y); lowerBody b
  | .setTag x cidx b => emit2 .set_tag (← slot x) cidx.toUInt32; lowerBody b
  | .uset x i y b => emit3 .store64 (← slot x) (fieldOffset i) (← slot y); lowerBody b
  | .sset x i off y ty b =>
    emitN .store64 (widthIdx ty + 1)
    word (← slot x); word (fieldOffset i + off.toUInt32); word (← slot y)
    lowerBody b
  | .inc x n c _ b =>
    let x ← slot x
    if n == 1 then emit1 (if c then .inc else .inc_ref) x
    else if n > 1 then emit2 (if c then .inc_n else .inc_ref_n) x n.toUInt32
    lowerBody b
  | .dec x n c _ b =>
    let x ← slot x
    n.forM fun _ _ => emit1 (if c then .dec else .dec_ref) x
    lowerBody b
  | .del x b => emit1 .del (← slot x); lowerBody b
  | .case _ x ty alts =>
    let x ← slot x
    -- the last alternative that can match follows the tests of the others
    let some last := alts.findIdx? Alt.isDefault <|> (if alts.isEmpty then none else some (alts.size - 1))
      | emit0 .unreachable
    let op : Op := if ty.isScalar then .br_eq else .br_tag_eq
    let label ← newLabels last
    let n := (← get).numVars
    for i in *...last do
      if let .ctor c _ := alts[i]! then emit2 op x c.cidx.toUInt32; target (label + i)
    lowerBody alts[last]!.body
    for i in *...last do
      place (label + i)
      leaveScope n
      lowerBody alts[i]!.body
  | .ret (.var x) => emit1 .ret (← slot x)
  | .ret .erased => emit1 .reti 1
  | .jmp j args =>
    let some (some (firstParam, numParams)) := (← get).jps[j.idx]? | unsupported
    unless numParams == args.size do return ← unsupported
    let l := j.idx + 1
    freeTemps
    moveThen .jmp_mov1 firstParam args (target l) (jmp l)
  | .unreachable => emit0 .unreachable

/-! Functions -/

/-- lowers the body of `d`; the result is the size of its frame, or `0` if it cannot be lowered -/
@[export lean_bc_lower]
def lower (d : Decl) : BaseIO UInt32 := do
  let .fdecl f xs _ b info := d | return 0
  -- `info` does not count the parameters of a declaration from `mkDummyExternDecl`
  let maxVar := xs.foldl (max · ·.x.idx) info.maxVar
  if maxVar > Stack.maxVars then return 0
  let lower : LowerM Unit := do
    xs.forM fun x => discard <| declare x.x
    if ← hasMemoryLimit then emit0 .check_memory
    lowerBody b
  let ((), s) ← (lower f).run {
    slots := Array.replicate (maxVar + 1) noSlot
    labels := Array.replicate (info.maxJp + 2) 0
    jps := Array.replicate (info.maxJp + 1) none }
  let frame := s.maxSlots.toUInt64 * 8 + record
  return if s.failed || frame > Stack.maxFrame then 0 else frame.toUInt32

end Lean.Compiler.Bytecode.Lower
