/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import Lean.Compiler.IR.BytecodeLoop
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.Data.Slice.Array
import Init.While

/-!
The lowering of IR declarations to the bytecode that `Lean.IR.BytecodeLoop.run` executes.

An instruction is a sequence of 32-bit words: the op word, then the word of each operand `i` of
`BytecodeLoop.step`. The low 16 bits of the op word hold the constructor index of
the `Op`, the high 16 bits are zero. The variable `x_i` lives in the frame slot at byte offset
`8 * (i - 1)`, temporaries follow the variables, and the last `record` bytes of the frame hold the
return record of a call. The constant 0 of a function is the size of its frame. As an example,
`let x_3 : obj := proj[1] x_2; ret x_3` becomes

  load64 16 8 16; ret 16

because the field `1` of an object is at byte offset `8 + 8 * 1`.
-/

namespace Lean.IR.BytecodeLower

open BytecodeLoop (Op Prim record maxFrame maxVars)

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
@[extern c inline "(uint32_t)#1"] opaque primNum (p : Prim) : UInt32
@[extern c inline "(uint64_t)#2"] opaque objAddr {α : Type} (a : @& α) : UInt64


/-- the `Prim` of the `lean.h` function `fn` -/
def prim? : String → Option Prim
  | "lean_nat_add" => some .natAdd | "lean_nat_sub" => some .natSub
  | "lean_nat_dec_eq" => some .natDecEq | "lean_nat_dec_lt" => some .natDecLt
  | "lean_nat_dec_le" => some .natDecLe | "lean_uint32_add" => some .uint32Add
  | "lean_uint32_sub" => some .uint32Sub | "lean_uint32_dec_eq" => some .uint32DecEq
  | "lean_uint32_dec_lt" => some .uint32DecLt | "lean_uint32_to_nat" => some .uint32ToNat
  | "lean_uint64_dec_eq" => some .uint64DecEq | "lean_uint64_dec_lt" => some .uint64DecLt
  | "lean_unbox_uint64" => some .unboxUInt64 | "lean_box_uint64" => some .boxUInt64
  | "lean_array_get_size" => some .arrayGetSize
  | "lean_array_get_borrowed" => some .arrayGetBorrowed
  | "lean_array_fget_borrowed" => some .arrayFGetBorrowed
  | "lean_string_length" => some .stringLength | "lean_nat_mul" => some .natMul
  | "lean_nat_mod" => some .natMod | "lean_int_dec_eq" => some .intDecEq
  | "lean_uint32_mul" => some .uint32Mul | "lean_uint32_shift_right" => some .uint32ShiftRight
  | "lean_uint32_dec_le" => some .uint32DecLe | "lean_uint64_add" => some .uint64Add
  | "lean_uint64_mul" => some .uint64Mul | "lean_uint64_xor" => some .uint64Xor
  | "lean_uint64_shift_right" => some .uint64ShiftRight
  | "lean_uint64_to_usize" => some .uint64ToUSize | "lean_usize_add" => some .usizeAdd
  | "lean_usize_sub" => some .usizeSub | "lean_usize_land" => some .usizeLAnd
  | "lean_usize_dec_lt" => some .usizeDecLt | "lean_usize_of_nat" => some .usizeOfNat
  | "lean_array_uget_borrowed" => some .arrayUGetBorrowed | "lean_array_uset" => some .arrayUSet
  | "lean_array_set" => some .arraySet | "lean_array_swap" => some .arraySwap
  | "lean_usize_mul" => some .usizeMul | "lean_usize_lor" => some .usizeLOr
  | "lean_usize_xor" => some .usizeXor | "lean_usize_shift_left" => some .usizeShiftLeft
  | "lean_usize_shift_right" => some .usizeShiftRight | "lean_usize_dec_eq" => some .usizeDecEq
  | "lean_usize_dec_le" => some .usizeDecLe | "lean_uint64_sub" => some .uint64Sub
  | "lean_uint64_land" => some .uint64LAnd | "lean_uint64_lor" => some .uint64LOr
  | "lean_uint64_shift_left" => some .uint64ShiftLeft | "lean_uint64_dec_le" => some .uint64DecLe
  | "lean_uint64_mix_hash" => some .uint64MixHash | "lean_uint32_land" => some .uint32LAnd
  | "lean_uint32_lor" => some .uint32LOr | "lean_uint32_xor" => some .uint32Xor
  | "lean_uint32_shift_left" => some .uint32ShiftLeft | "lean_uint8_dec_eq" => some .uint8DecEq
  | "lean_uint8_dec_lt" => some .uint8DecLt | "lean_uint8_dec_le" => some .uint8DecLe
  | "lean_float_add" => some .floatAdd | "lean_float_sub" => some .floatSub
  | "lean_float_mul" => some .floatMul | "lean_float_div" => some .floatDiv
  | "lean_float_decLt" => some .floatDecLt | "lean_float_decLe" => some .floatDecLe
  | "lean_array_fget" => some .arrayFGet | "lean_array_uget" => some .arrayUGet
  | "lean_array_fset" => some .arrayFSet | "lean_usize_to_nat" => some .usizeToNat
  | "lean_int_add" => some .intAdd | "lean_int_sub" => some .intSub
  | "lean_int_mul" => some .intMul | "lean_int_dec_lt" => some .intDecLt
  | "lean_byte_array_fget" => some .byteArrayFGet | "lean_byte_array_uget" => some .byteArrayUGet
  | "lean_string_utf8_get_fast" => some .stringGetFast
  | "lean_string_utf8_next_fast" => some .stringNextFast | "lean_uint8_add" => some .uint8Add
  | "lean_uint8_sub" => some .uint8Sub
  | "lean_ensure_exclusive_array" => some .arrayEnsureExclusive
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
  /-- the native function that takes and returns unboxed values; `0` also if one of them is a float -/
  addr : USize := 0
  /-- whether the declaration is `extern` or compiled; the fields below are valid only in this case -/
  native : Bool := false
  /-- the function of `lean.h` if it has an op -/
  prim? : Option Prim := none
  /-- the largest number of arguments that an unboxed call can pass, see `maxUnboxedArgs` -/
  maxArgs : Nat := 0
  deriving Inhabited

/-- whether native code takes no argument for a parameter of type `ty` of `d` -/
@[inline] def skips (d : @& Decl) (ty : @& IRType) : Bool :=
  ty.isVoid || d.isExtern && ty.isErased

/--
The largest number of arguments that `ncallm` can pass to the native function of `d`. `ncallm` passes
objects and returns an object or an integer. The C types of the call and of the function are the same
if all parameters of `d` are objects. For integer parameters the call relies on the calling
convention, which passes integers and objects in the same way; `script/ubsan-ignorelist.txt`
exempts these calls from the type check of the sanitizer. Apple's ABI for arm64 packs
integers narrower than 64 bits after the first 8 arguments on the stack.
-/
def maxUnboxedArgs (d : @& Decl) : Nat :=
  if d.params.any (·.ty matches .uint8 | .uint16 | .uint32) then 8 else 12

@[export lean_bc_mk_symbol]
def mkSymbol (d : Decl) (boxedAddr addr : USize) : Option Symbol :=
  if !d.isExtern && boxedAddr == 0 then some { decl := d } else
  let float (ty : IRType) := ty matches .float | .float32
  let arity := d.params.countP (!skips d ·.ty)
  some {
    decl := d, boxedAddr, native := true
    addr := if float d.resultType || d.params.any (float ·.ty) then 0 else addr
    prim? := externCName? d >>= prim? |>.filter (·.arity == arity)
    maxArgs := maxUnboxedArgs d }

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
  /-- the parameters of each join point in scope -/
  jps : Array (Array Param)
  /-- the value of `numWords` after the last `jmp`, or `0` if a label follows it -/
  jmpEnd : UInt32 := 0
  temps : UInt32 := 0
  maxTemps : UInt32 := 0
  /-- whether the lowering does not support the declaration -/
  failed : Bool := false

structure Context where
  self : FunId
  numVars : UInt32

abbrev LowerM := ReaderT Context (StateRefT State BaseIO)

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

@[inline] def slot (x : VarId) : UInt32 := (x.idx.toUInt32 - 1) * 8

def temp : LowerM UInt32 := do
  let n := (← read).numVars
  modifyGet fun s =>
    let t := s.temps + 1
    ((n + s.temps) * 8, { s with temps := t, maxTemps := max s.maxTemps t })

/-- ends the use of all temporaries -/
def freeTemps : LowerM Unit := modify fun s => { s with temps := 0 }

/-- the slot of `a`; an erased argument becomes a temporary with the value `box 0` -/
def argSlot : Arg → LowerM UInt32
  | .var x => return slot x
  | .erased => do let t ← temp; emit2 .movi t 1; return t

/-- `dst := a` -/
def moveArg (dst : UInt32) : Arg → LowerM Unit
  | .var x => do emit2 .mov dst (slot x)
  | .erased => emit2 .movi dst 1

/-- `args` with a temporary in place of each erased argument, see `argSlot` -/
def withTemps (args : @& Array Arg) : LowerM (Array Arg) :=
  if args.any (· matches .erased) then
    args.mapM fun a => return .var ⟨(← argSlot a).toNat / 8 + 1⟩
  else return args

/-- the slots of `args`, which has no erased argument -/
def slotsOf (args : @& Array Arg) : LowerM Unit :=
  args.forM fun
    | .var x => word (slot x)
    | .erased => return

/-- folds `f` over the destination and the source of each move `dst i := args[i]` with different slots -/
@[inline] def foldMoves {β : Type} (dst : Nat → UInt32) (args : @& Array Arg) (init : β)
    (f : β → UInt32 → UInt32 → LowerM β) : LowerM β := do
  let mut b := init
  for h : i in *...args.size do
    if let .var x := args[i] then
      if slot x != dst i then b ← f b (dst i) (slot x)
  return b

/-- the parallel move `dsts[i] := args[i]` by `mov` and `movi` -/
def parallelMove (dsts : Array UInt32) (args : @& Array Arg) : LowerM Unit := do
  let conflict := args.size.any fun i h => match args[i] with
    | .var x => slot x != dsts[i]! && dsts.contains (slot x)
    | .erased => false
  if conflict then
    let maxDst := dsts.foldl max 0
    let mut tmps := #[]
    for a in args do
      let mut t ← temp
      while t ≤ maxDst do t ← temp
      tmps := tmps.push t
      moveArg t a
    for h : i in *...args.size do emit2 .mov dsts[i]! tmps[i]!
  else
    for h : i in *...args.size do
      let d := dsts[i]!
      match args[i] with
      | .erased => emit2 .movi d 1
      | .var x => let x := slot x; if x != d then emit2 .mov d x

/--
The parallel move `dst i := args[i]` and a transfer of control. Up to eight moves become one
instruction, the op `opMov1` for one move and the following ops for more, and `finish` emits its last
operand. Without such an instruction, `plain` runs after the moves.
-/
@[inline] def moveThen (opMov1 : Op) (dst : Nat → UInt32) (args : @& Array Arg)
    (finish plain : LowerM Unit) : LowerM Unit := do
  if args.size ≤ 8 then
    let args ← withTemps args
    let n ← foldMoves dst args 0 fun n _ _ => return n + 1
    if n == 0 then plain
    else
      emitN opMov1 n
      foldMoves dst args () fun _ d _ => word d
      foldMoves dst args () fun _ _ x => word x
      finish
  else
    parallelMove (Array.ofFn fun i : Fin args.size => dst i) args
    plain

/-! Expressions -/

def emitConst (dst : UInt32) (v : UInt64) : LowerM Unit :=
  if v ≤ 0x7fffffff then emit2 .movi dst v.toUInt32
  else do emit1 .movk dst; const v

/-- the object `a` of the declaration, which lives as long as its bytecode -/
def emitObj {α : Type} (dst : UInt32) (a : @& α) : LowerM Unit := do
  let v := objAddr a
  if v &&& 1 == 1 then emitConst dst v
  else emit1 .movk dst; const v; emit1 .inc_ref dst

/-- the byte offset of the field `i` of a constructor object -/
@[inline] def fieldOffset (i : Nat) : UInt32 := 8 + 8 * i.toUInt32
/-- the byte offset of the fixed argument `i` of a closure -/
@[inline] def closureOffset (i : UInt32) : UInt32 := 24 + 8 * i

def scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

/-- the position of `ty` in the op families from `load64`, `store64` and `ncallm_u64` on -/
def widthIdx : IRType → Nat
  | .uint32 | .float32 => 1
  | .uint16 => 2
  | .uint8 => 3
  | _ => 0

def allocCtor (dst : UInt32) (c : @& CtorInfo) : LowerM Unit :=
  emit4 .alloc_ctor dst c.cidx.toUInt32 c.size.toUInt32 (scalarSize c)

def storeFields (dst : UInt32) (args : @& Array Arg) : LowerM Unit := do
  for h : i in *...args.size do emit3 .store64 dst (fieldOffset i) (← argSlot args[i])

/-- whether the op family `ctorn` or `reusen` covers `c` -/
def hasCtorOp (c : @& CtorInfo) (args : @& Array Arg) : Bool :=
  1 ≤ args.size && args.size ≤ 8 && args.size == c.size

/--
`dst := fn args`, evaluated in C++. If the interpreter does not know `fn`, the call throws. If `pap`,
the result is a closure.
-/
def emitSiteCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg)
    (pap := false) : LowerM Unit := do
  let args ← args.mapM argSlot
  emit1 .site_call dst; const (← newSite fn mod args pap)

/-- `dst := p args` -/
def emitPrim (dst : UInt32) (p : Prim) (args : @& Array Arg) : LowerM Unit := do
  word (opNum .natAdd + primNum p); word dst; slotsOf args

/-- `dst := addr args` for a native function, see `maxUnboxedArgs` -/
def emitNativeCall (dst : UInt32) (addr : USize) (ret : @& IRType) (args : @& Array Arg) :
    LowerM Unit := do
  emitN .ncall0_u64 (4 * args.size + widthIdx ret + 1); word dst; slotsOf args
  const addr.toUInt64

/-- `dst := box x` for `x` of the scalar type `ty` -/
def emitBox (dst : UInt32) (ty : @& IRType) (x : VarId) : LowerM Unit :=
  match ty with
  | .uint8 | .uint16 | .uint32 => emit2 .box dst (slot x)
  | .uint64 | .usize => emit2 .boxUInt64 dst (slot x)
  | .float => emit2 .box_float dst (slot x)
  | .float32 => emit2 .box_float32 dst (slot x)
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
    let .var x := a | argSlot a
    if p.ty.isScalar then
      let t ← temp
      emitBox t p.ty x
      return t
    if p.borrow then emit1 .inc (slot x)
    return slot x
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

/-- moves `args` to consecutive temporaries; the result is the first one -/
def moveToTemps (args : @& Array Arg) : LowerM UInt32 := do
  let ts ← args.mapM fun _ => temp
  for h : i in *...args.size do moveArg ts[i]! args[i]
  return ts[0]!

def lowerCall (dst : UInt32) (sym : @& Symbol) (fn : @& FunId) (mod : @& Name)
    (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  unless d.params.size == args.size do return ← unsupported
  if sym.native then
    let xs := nativeArgs d args
    if let some p := sym.prim? then
      return ← emitPrim dst p (← withTemps xs)
    if sym.addr != 0 && xs.size ≤ sym.maxArgs then
      return ← emitNativeCall dst sym.addr d.resultType (← withTemps xs)
    if sym.boxedAddr != 0 && args.size ≤ 12 then
      return ← emitBoxedCall dst sym.boxedAddr d args
    emitSiteCall dst fn mod args
  else
    let f ← getFnIndex d
    if args.size ≤ 8 then
      let xs ← withTemps args
      emitN .pcall1 args.size; word dst; slotsOf xs; word f
    else emit4 .pcall_n dst (← moveToTemps args) args.size.toUInt32 f

/-- see `BytecodeLoop.closureFixed` -/
abbrev closureFixed : UInt32 := BytecodeLoop.closureFixed.toUInt32

def lowerPap (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) : LowerM Unit := do
  let some sym ← getSymbol fn mod | emitSiteCall dst fn mod args (pap := true)
  let d := sym.decl
  let arity := d.params.size.toUInt32
  let n := args.size.toUInt32
  let storeArgs (fixed : UInt32) : LowerM Unit := do
    for h : i in *...args.size do
      emit3 .store64 dst (closureOffset (i.toUInt32 + fixed)) (← argSlot args[i])
  if sym.boxedAddr != 0 then
    emit3 .alloc_closure dst arity n; const sym.boxedAddr.toUInt64
    storeArgs 0
  else if sym.native then emitSiteCall dst fn mod args (pap := true)
  else
    let f ← getFnIndex d
    emit3 .alloc_closure dst (arity + closureFixed) (n + closureFixed)
    const (cstubAddr (arity + closureFixed))
    emit2 .set_ctx dst (f * 2 + 1)
    storeArgs closureFixed

/-- the value of a scalar literal of type `ty` -/
@[inline] def scalarLit? (ty : @& IRType) : @& LitVal → Option UInt64
  | .num n =>
    match ty with
    | .float => some (Float.ofNat n).toBits
    | .float32 => some (Float32.ofNat n).toBits.toUInt64
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => some n.toUInt64
    | _ => none
  | .float bits => some bits
  | .float32 bits => some bits.toUInt64
  | _ => none

/-- calls `f` on the object of a literal -/
@[inline] def withObjLit {β : Type} [Inhabited β] (v : @& LitVal) (f : {α : Type} → @& α → β) : β :=
  match v with
  | .num n => f n
  | .str s => f s
  | .byteArray b => f b
  | _ => default

def lowerExpr (dst : UInt32) (ty : @& IRType) (e : @& Expr) : LowerM Unit := do
  freeTemps
  match e with
  | .ctor c args =>
    if c.isScalar then emitConst dst (2 * c.cidx.toUInt64 + 1)
    else if hasCtorOp c args then
      let xs ← withTemps args
      emitN .ctor1 args.size; word dst; word c.cidx.toUInt32; word (scalarSize c); slotsOf xs
    else allocCtor dst c; storeFields dst args
  | .reset n x => emit3 .reset dst (slot x) n.toUInt32
  | .reuse x c update args =>
    let x := slot x
    if hasCtorOp c args then
      let xs ← withTemps args
      emitN .reuse1 args.size; word dst; word x
      word (c.cidx.toUInt32 ||| if update then 0x100 else 0); word (scalarSize c); slotsOf xs
    else
      emit4 .reuse_n dst x (c.cidx.toUInt32 ||| if update then 0x100 else 0) (scalarSize c)
      word c.size.toUInt32
      storeFields dst args
  | .proj i x | .uproj i x => emit3 .load64 dst (slot x) (fieldOffset i)
  | .sproj n off x =>
    emitN .load64 (widthIdx ty + 1)
    word dst; word (slot x); word (fieldOffset n + off.toUInt32)
  | .fap fn args mod =>
    if args.isEmpty then
      let site ← newConstSite fn mod ty
      emit2 .ldconst dst (constIndex site); const site
    else if let some sym ← getSymbol fn mod then lowerCall dst sym fn mod args
    else emitSiteCall dst fn mod args
  | .pap fn args mod => lowerPap dst fn mod args
  | .ap f args =>
    let f := slot f
    if args.isEmpty then return ← unsupported
    if args.size ≤ 4 then
      let xs ← withTemps args
      emitN .papply_1 args.size; word dst; word f; slotsOf xs
    else emit4 .apply_n dst f args.size.toUInt32 (← moveToTemps args)
  | .box ty x => emitBox dst ty x
  | .unbox x => emitUnbox dst ty (slot x)
  | .lit v =>
    if let some v := scalarLit? ty v then emitConst dst v else withObjLit v (emitObj dst)
  | .isShared x => emit2 .is_shared dst (slot x)

/-! Function bodies -/

/-- whether `b` returns `x` -/
def returns (b : @& FnBody) (x : VarId) : Bool :=
  match b with
  | .ret (.var y) => x == y
  | _ => false

/-- lowers `dst := fn args; ret dst` -/
def lowerTailCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  freeTemps
  let param (i : Nat) := 8 * i.toUInt32
  if fn == (← read).self then
    return ← moveThen .jmp_mov1 param args (target 0) (jmp 0)
  let some sym ← getSymbol fn mod
    | emitSiteCall dst fn mod args; emit1 .ret dst
  if sym.native || sym.decl.params.size != args.size then
    lowerCall dst sym fn mod args
    emit1 .ret dst
  else
    let f ← getFnIndex sym.decl
    moveThen .tailcall_mov1 param args (word f) (emit1 .tailcall f)

partial def lowerBody (b : @& FnBody) : LowerM Unit := do
  match b with
  | .vdecl x ty e b =>
    if let .fap fn args mod := e then
      if !args.isEmpty && returns b x then
        return ← lowerTailCall (slot x) fn mod args
    if let .proj i y := e then
      if let .inc z 1 _ _ b := b then
        if z == x then
          emit3 .proj_inc (slot x) (slot y) (fieldOffset i)
          return ← lowerBody b
    lowerExpr (slot x) ty e
    lowerBody b
  | .jdecl j xs v b =>
    modify fun s => { s with jps := s.jps.set! j.idx xs }
    lowerBody b
    place (j.idx + 1)
    lowerBody v
  | .set x i y b => freeTemps; emit3 .store64 (slot x) (fieldOffset i) (← argSlot y); lowerBody b
  | .setTag x cidx b => emit2 .set_tag (slot x) cidx.toUInt32; lowerBody b
  | .uset x i y b => emit3 .store64 (slot x) (fieldOffset i) (slot y); lowerBody b
  | .sset x i off y ty b =>
    emitN .store64 (widthIdx ty + 1)
    word (slot x); word (fieldOffset i + off.toUInt32); word (slot y)
    lowerBody b
  | .inc x n c _ b =>
    let x := slot x
    if n == 1 then emit1 (if c then .inc else .inc_ref) x
    else if n > 1 then emit2 (if c then .inc_n else .inc_ref_n) x n.toUInt32
    lowerBody b
  | .dec x n c _ b =>
    let x := slot x
    n.forM fun _ _ => emit1 (if c then .dec else .dec_ref) x
    lowerBody b
  | .del x b => emit1 .del (slot x); lowerBody b
  | .case _ x ty alts =>
    let x := slot x
    -- the last alternative that can match follows the tests of the others
    let some last := alts.findIdx? Alt.isDefault <|> (if alts.isEmpty then none else some (alts.size - 1))
      | emit0 .unreachable
    let op : Op := if ty.isScalar then .br_eq else .br_tag_eq
    let label ← newLabels last
    for i in *...last do
      if let .ctor c _ := alts[i]! then emit2 op x c.cidx.toUInt32; target (label + i)
    lowerBody alts[last]!.body
    for i in *...last do
      place (label + i)
      lowerBody alts[i]!.body
  | .ret (.var x) => emit1 .ret (slot x)
  | .ret .erased => emit1 .reti 1
  | .jmp j args =>
    let ps := (← get).jps[j.idx]!
    unless ps.size == args.size do return ← unsupported
    let l := j.idx + 1
    freeTemps
    moveThen .jmp_mov1 (fun i => slot ps[i]!.x) args (target l) (jmp l)
  | .unreachable => emit0 .unreachable

/-! Functions -/

/-- lowers the body of `d`; the result is the size of its frame, or `0` if it cannot be lowered -/
@[export lean_bc_lower]
def lower (d : Decl) : BaseIO UInt32 := do
  let .fdecl f xs _ b info := d | return 0
  if info.maxVar > maxVars then return 0
  let numVars := info.maxVar.toUInt32
  let lower : LowerM Unit := do
    for h : i in *...xs.size do
      if xs[i].x.idx != i + 1 then return ← unsupported
    if ← hasMemoryLimit then emit0 .check_memory
    lowerBody b
  let ((), s) ← (lower { self := f, numVars }).run {
    labels := Array.replicate (info.maxJp + 2) 0
    jps := Array.replicate (info.maxJp + 1) #[] }
  let frame := (numVars.toUInt64 + s.maxTemps.toUInt64) * 8 + record
  return if s.failed || frame > maxFrame then 0 else frame.toUInt32

end Lean.IR.BytecodeLower
