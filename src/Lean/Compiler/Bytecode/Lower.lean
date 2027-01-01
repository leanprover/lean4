/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.Bytecode.Op
import Lean.Compiler.Bytecode.Runtime
import Init.Data.ByteArray.Wide
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.While

/-!
# Lowering λRC to bytecode

Lowering translates the λRC declaration of a function to bytecode. The introduction in
`Lean.Compiler.Bytecode` shows the result for two functions without branches, and `Op` lists all
instructions. Here is a function with a branch:
```
def h (x_1 : u8) (x_2 : @& tobj) (x_3 : @& tobj) : tobj :=
  case x_1 : u8 of
  Bool.false → inc x_3; ret x_3
  Bool.true → inc x_2; ret x_2
```
Its bytecode is the following, as `set_option trace.compiler.bytecode true` prints it. The number in
front of each instruction is its position in bytes.
```
 0: br_eq 14 0 0
 6: inc 1
10: ret 1
14: inc 2
18: ret 2
```
The instruction `br_eq 14 0 0` jumps to position 14 if stack slot 0, which contains `x_1`, is equal
to 0, the constructor index of `Bool.false`. In memory, the operand for the target contains the
distance from the jump. Every instruction begins at an even position, so the distance counts units
of two bytes, and the operand contains the number 7. If `x_1` is not equal to 0, the interpreter
continues with the next instruction, which begins the alternative for `Bool.true`.

`lower` visits the λRC code once and appends instructions to the bytecode. On the way, it answers
two questions:

* *Which stack slot contains a variable?* A new variable gets the first stack slot that is free.
  When the scope of a variable ends, its stack slot becomes free again. The two alternatives of `h`
  could thus use the same stack slots for their variables.
* *Where does a jump go?* When `lower` appends `br_eq`, it has not lowered the alternative for
  `Bool.false` yet and does not know its position. It leaves a gap for the distance and puts the
  alternative on a list of *pending blocks*. When it lowers this block later, it fills the gap. The
  body of a join point is a pending block too.

C++ holds a lock while it calls `lower`. Interpreted code can wait for the same lock, so `lower`
must never run interpreted code. In particular it must not panic, because the message can go to a
`stderr` stream that is interpreted code.
-/

namespace Lean.Compiler.Bytecode.Lower

open IR

open Bytecode.Runtime (callerSize)

set_option autoImplicit false

/-- The index of the function `d` in the function table. -/
@[extern "lean_bc_fn_index"] opaque getFnIndex (d : @& Decl) : BaseIO UInt32
/--
The address of a new *site*. A site describes an application of a function that C++ finds by its
name when it executes the application. We use it if `getSymbol` finds no symbol, or if we cannot
call the native function directly. `pap` says whether the application is partial. The instruction
`site_call` performs the application.
-/
@[extern "lean_bc_site"]
opaque newSite (fn mod : @& Name) (pap : Bool) : BaseIO UInt64
/--
The address of a new site for the Lean constant `fn` of type `ty`. The instruction `ldconst` reads
the value of the constant.
-/
@[extern "lean_bc_const_site"]
opaque newConstSite (fn mod : @& Name) (ty : @& IRType) : BaseIO UInt64
/--
The index of the entry for `site` in the table of evaluated constants of each thread. Two sites have
different entries, even for the same Lean constant. See `Runtime.ThreadContext`.
-/
@[extern "lean_bc_const_index"] opaque constIndex (site : UInt64) : UInt32
/--
The address of the stub for a closure of a bytecode function. `arity` includes the `ClosureContext`.
-/
@[extern "lean_bc_cstub_addr"] opaque cstubAddr (arity : UInt32) : UInt64
/--
Whether the process has a memory limit. If so, every function starts with `check_memory`. `lean`
sets the limit before it runs interpreted code, so the result is the same for all functions.
-/
@[extern "lean_bc_has_memory_limit"] opaque hasMemoryLimit : BaseIO Bool

/-!
## Byte arrays

The bytecode and the constant pool are byte arrays. Numbers in them have the byte order of the
machine, which is little-endian on all supported platforms.
-/

/-- Appends the four bytes of `w`. -/
@[extern c inline "({ lean_object * a_ = #1; uint32_t w_ = #2; size_t n_ = lean_sarray_size(a_); \
    if (LEAN_LIKELY(lean_is_exclusive(a_) && n_ + 4 <= lean_sarray_capacity(a_))) { \
      __builtin_memcpy(lean_sarray_cptr(a_) + n_, &w_, 4); lean_sarray_set_size(a_, n_ + 4); \
    } else for (int i_ = 0; i_ < 32; i_ += 8) a_ = lean_byte_array_push(a_, (uint8_t)(w_ >> i_)); \
    a_; })"]
def _root_.ByteArray.pushWord (a : ByteArray) (w : UInt32) : ByteArray :=
  a.push w.toUInt8 |>.push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
/-- Appends the two bytes of `w`. -/
@[extern c inline "({ lean_object * a_ = #1; uint16_t w_ = #2; size_t n_ = lean_sarray_size(a_); \
    if (LEAN_LIKELY(lean_is_exclusive(a_) && n_ + 2 <= lean_sarray_capacity(a_))) { \
      __builtin_memcpy(lean_sarray_cptr(a_) + n_, &w_, 2); lean_sarray_set_size(a_, n_ + 2); \
    } else for (int i_ = 0; i_ < 16; i_ += 8) a_ = lean_byte_array_push(a_, (uint8_t)(w_ >> i_)); \
    a_; })"]
def _root_.ByteArray.pushHalf (a : ByteArray) (w : UInt16) : ByteArray :=
  a.push w.toUInt8 |>.push (w >>> 8).toUInt8
/-- Removes all bytes from position `n` on. -/
@[extern c inline "({ lean_object * a_ = lean_sarray_ensure_exclusive(#1); \
    lean_sarray_set_size(a_, #2); a_; })"]
def truncate (a : ByteArray) (n : UInt32) : ByteArray := a.extract 0 n.toNat
def codeSize (a : ByteArray) : UInt32 := a.usize.toUInt32
/-- The four bytes at position `i` as a number. -/
def wordAt (a : ByteArray) (i : UInt32) : UInt32 :=
  let i := i.toNat
  if h : i + 4 ≤ a.size then a.getUInt32LE i else 0
/-- The two bytes at position `i` as a number. -/
def halfAt (a : ByteArray) (i : UInt32) : UInt16 :=
  let i := i.toNat
  if h : i + 2 ≤ a.size then a.getUInt16LE i else 0
/-- Overwrites the two bytes at position `i` with `w`. -/
def setHalf (a : ByteArray) (i : UInt32) (w : UInt16) : ByteArray :=
  let i := i.toNat
  if h : i + 2 ≤ a.size then a.setUInt16LE i w else a
/-- Overwrites the four bytes at position `i` with `w`. -/
def setWord (a : ByteArray) (i w : UInt32) : ByteArray :=
  let i := i.toNat
  if h : i + 4 ≤ a.size then a.setUInt32LE i w else a

/--
The opcode that replaces a call of the C function with the given name. `primOpFor?` checks whether
the declaration permits this.
-/
def primOp? : String → Option Op
  | "lean_nat_add" => some .nat_add | "lean_nat_sub" => some .nat_sub
  | "lean_nat_dec_eq" => some .nat_dec_eq | "lean_nat_dec_lt" => some .nat_dec_lt
  | "lean_nat_dec_le" => some .nat_dec_le | "lean_uint32_add" => some .uint32_add
  | "lean_uint32_sub" => some .uint32_sub | "lean_uint32_dec_eq" => some .uint32_dec_eq
  | "lean_uint32_dec_lt" => some .uint32_dec_lt | "lean_uint32_to_nat" => some .uint32_to_nat
  | "lean_uint64_dec_eq" | "lean_usize_dec_eq" => some .uint64_dec_eq
  | "lean_uint64_dec_lt" | "lean_usize_dec_lt" => some .uint64_dec_lt
  | "lean_unbox_uint64" => some .unbox_uint64 | "lean_box_uint64" => some .box_uint64
  | "lean_array_get_size" => some .array_get_size
  | "lean_array_get_borrowed" => some .array_get_borrowed
  | "lean_array_fget_borrowed" => some .array_fget_borrowed
  | "lean_string_length" => some .string_length | "lean_nat_mul" => some .nat_mul
  | "lean_nat_mod" => some .nat_mod | "lean_int_dec_eq" => some .int_dec_eq
  | "lean_uint32_mul" => some .uint32_mul | "lean_uint32_shift_right" => some .uint32_shift_right
  | "lean_uint32_dec_le" => some .uint32_dec_le
  | "lean_uint64_add" | "lean_usize_add" => some .uint64_add
  | "lean_uint64_mul" | "lean_usize_mul" => some .uint64_mul
  | "lean_uint64_xor" | "lean_usize_xor" => some .uint64_xor
  | "lean_uint64_shift_right" | "lean_usize_shift_right" => some .uint64_shift_right
  | "lean_uint64_to_usize" => some .mov | "lean_usize_of_nat" => some .usize_of_nat
  | "lean_array_uget_borrowed" => some .array_uget_borrowed | "lean_array_uset" => some .array_uset
  | "lean_array_set" => some .array_set | "lean_array_swap" => some .array_swap
  | "lean_uint64_sub" | "lean_usize_sub" => some .uint64_sub
  | "lean_uint64_land" | "lean_usize_land" => some .uint64_land
  | "lean_uint64_lor" | "lean_usize_lor" => some .uint64_lor
  | "lean_uint64_shift_left" | "lean_usize_shift_left" => some .uint64_shift_left
  | "lean_uint64_dec_le" | "lean_usize_dec_le" => some .uint64_dec_le
  | "lean_uint64_mix_hash" => some .uint64_mix_hash | "lean_uint32_land" => some .uint32_land
  | "lean_uint32_lor" => some .uint32_lor | "lean_uint32_xor" => some .uint32_xor
  | "lean_uint32_shift_left" => some .uint32_shift_left | "lean_uint8_dec_eq" => some .uint8_dec_eq
  | "lean_uint8_dec_lt" => some .uint8_dec_lt | "lean_uint8_dec_le" => some .uint8_dec_le
  | "lean_float_add" => some .float_add | "lean_float_sub" => some .float_sub
  | "lean_float_mul" => some .float_mul | "lean_float_div" => some .float_div
  | "lean_float_decLt" => some .float_dec_lt | "lean_float_decLe" => some .float_dec_le
  | "lean_array_fget" => some .array_fget | "lean_array_uget" => some .array_uget
  | "lean_array_fset" => some .array_fset | "lean_usize_to_nat" => some .usize_to_nat
  | "lean_int_add" => some .int_add | "lean_int_sub" => some .int_sub
  | "lean_int_mul" => some .int_mul
  | "lean_int_dec_lt" => some .int_dec_lt | "lean_byte_array_fget" => some .byte_array_fget
  | "lean_byte_array_uget" => some .byte_array_uget
  | "lean_string_utf8_get_fast" => some .string_utf8_get_fast
  | "lean_string_utf8_next_fast" => some .string_utf8_next_fast
  | "lean_uint8_add" => some .uint8_add
  | "lean_uint8_sub" => some .uint8_sub
  | "lean_ensure_exclusive_array" => some .ensure_exclusive_array
  | "lean_array_fset_exclusive_no_dec" => some .array_fset_exclusive_no_dec
  | "lean_array_uset_exclusive_no_dec" => some .array_uset_exclusive_no_dec
  | _ => none

/-- The name of the C function of an `extern` declaration. -/
def externCName? : Decl → Option String
  | .extern _ _ _ ext => match getExternEntryFor ext `c with
    | some (.standard _ fn) => some fn
    | _ => none
  | _ => none

/-- What lowering needs to know about a declaration in order to call it. -/
structure Symbol where
  decl : Decl
  /--
  The address of the native function, or 0 if there is none. The parameters and the result of the
  native function are objects.
  -/
  nativeAddr : USize
  /--
  Whether the native function consumes all arguments, also those of borrowed parameters. A wrapper
  that the compiler generates, with a name that ends in `_boxed`, does so.
  -/
  consumesBorrowed : Bool
  /-- Whether `decl` has a native function or is an `extern` declaration. -/
  native : Bool
  /-- The opcode that replaces a call. -/
  primOp? : Option Op := none

/--
The elements of `args` for which the C function has a parameter. It has none for parameters that are
erased or have the type `void`.
-/
@[inline] def externArgs {α : Type} (ps : @& Array Param) (args : Array α) : Array α :=
  if ps.any skips then ps.zip args |>.filterMap fun (p, a) => if skips p then none else some a
  else args
where
  skips (p : Param) : Bool := p.ty.isVoid || p.ty.isErased

/--
The opcode that replaces a call of the C function `fn` with the parameters `ps` and the result type
`ret`. The opcode must have the types of the declaration and consume the same objects. An `extern`
declaration can give other types to a C function. For example, `lean_uint64_sub` with the result type
`UInt8` would leave bits in a stack slot that `Scalar` requires to be 0.
-/
def primOpFor? (fn : String) (ps : Array Param) (ret : IRType) : Option Op := do
  let op ← primOp? fn
  let (inputs, result) ← op.signature?
  let ps := externArgs ps ps
  guard <| ps.toList.map (normalize ·.ty) == inputs && normalize ret == result &&
    ps.size.all fun i _ => ps[i].ty.isScalar || ps[i].borrow != op.consumes i
  return op
where
  /-- The type that stands for `ty` in `Op.signature?`. -/
  normalize (ty : IRType) : IRType :=
    if ty.isObj then .object else if ty matches .usize then .uint64 else ty

@[export lean_bc_mk_symbol]
def mkSymbol (d : Decl) (nativeAddr : USize) (consumesBorrowed : Bool) : Option Symbol :=
  let native := nativeAddr != 0
  some { decl := d, nativeAddr, consumesBorrowed, native := native || d.isExtern
         primOp? := guard native *> externCName? d >>= (primOpFor? · d.params d.resultType) }

/--
The symbol of `fn`. The result is `none` if there is no such declaration, or if C++ must wait for
another thread in order to find it. The other thread can itself wait for the lock that C++ holds
during lowering, and then both threads would wait forever. A call without a symbol becomes a site.
-/
@[extern "lean_bc_symbol"] opaque getSymbol (fn mod : @& Name) : BaseIO (Option Symbol)

/--
A jump target. Label 0 is the start of the function, and label `j + 1` is the join point with the
index `j`. The labels after those are for the alternatives of `case`.
-/
abbrev Label := Nat

/-- A part of the function that is not lowered yet. -/
structure Block where
  /-- The target of the jumps to the block. -/
  label : Label
  /-- The value of `State.numVars` at the start of the block. -/
  numVars : UInt32
  body : FnBody

structure State where
  /-- The pending blocks. The last one is lowered next. -/
  blocks : Array Block := #[]
  /--
  For each label the position of the last gap, or 0 if there is none. The section "Jumps" explains
  gaps.
  -/
  labels : Array UInt32
  /--
  For each declared join point the stack slot of its first parameter and the number of parameters.
  -/
  jps : Array (Option (UInt32 × Nat))
  /-- The position after the last `jmp`, or 0 if a label was placed after it. -/
  jmpEnd : UInt32 := 0
  /--
  The stack slot of each variable, or `noSlot` before its declaration. The entries of variables that
  are no longer in scope stay.
  -/
  slots : Array UInt32
  /--
  The index of the stack slot after the variables in scope. The parameters of join points and the
  low stack slots are in front of it too.
  -/
  numVars : UInt32 := 0
  /-- The index of the stack slot for the next temporary. It is at least `numVars`. -/
  numSlots : UInt32 := 0
  /-- The maximum of `numSlots` so far. -/
  maxSlots : UInt32 := 0
  /-- The number of low stack slots in use. The section "Low stack slots" explains them. -/
  numLow : UInt32 := 0
  /-- Whether lowering has failed, because the λRC code is not supported or malformed. -/
  failed : Bool := false

/-- Stands for the stack slot of a variable that is not declared. -/
abbrev noSlot : UInt32 := 0xffffffff

structure Context where
  /-- The name of the function. A tail call of `fn` becomes a jump to the start. -/
  fn : FunId
  /-- The bytecode. -/
  code : IO.Ref ByteArray
  /-- The constant pool. -/
  pool : IO.Ref ByteArray
  /-- The first low stack slot, or 0 if there are none. -/
  low : UInt32

abbrev LowerM := ReaderT Context (StateRefT State BaseIO)

/-- Lets lowering fail. -/
def unsupported : LowerM Unit := modify fun s => { s with failed := true }

/-!
## Appending instructions

`emit0 op`, `emit1 op a`, …, `emit4 op a b c d` append an instruction whose operands have 8 bits. If
the number of operands is odd, they also append an unused byte. `half` and `word` then append the
larger operands. For example, `d := ldconst c i` is
```
emit1 .ldconst d; half c; word i
```
If an operand does not fit, lowering fails.
-/

@[inline] def modifyCode (f : ByteArray → ByteArray) : LowerM Unit := do
  (← read).code.modify f
/-- The position after the last instruction. -/
@[inline] def getPos : LowerM UInt32 := return codeSize (← (← read).code.get)
/-- Lets lowering fail if a position in the bytecode does not fit in 32 bits. -/
def checkSize : LowerM Unit := do
  if (← (← read).code.get).usize > 0xffffffff then unsupported
def emit0 (op : Op) : LowerM Unit := modifyCode (·.pushHalf (op.toCode))
/-- The four bytes of the opcode `op` and of two operands with 8 bits. -/
@[inline] def opWord (op : Op) (a b : UInt32) : UInt32 :=
  (op.toCode).toUInt32 ||| a <<< 16 ||| b <<< 24
def emit1 (op : Op) (a : UInt32) : LowerM Unit :=
  if a ≤ 0xff then modifyCode (·.pushWord (opWord op a 0)) else unsupported
def emit2 (op : Op) (a b : UInt32) : LowerM Unit :=
  if a ||| b ≤ 0xff then modifyCode (·.pushWord (opWord op a b)) else unsupported
def emit3 (op : Op) (a b c : UInt32) : LowerM Unit :=
  if a ||| b ||| c ≤ 0xff then modifyCode (·.pushWord (opWord op a b) |>.pushHalf c.toUInt16)
  else unsupported
def emit4 (op : Op) (a b c d : UInt32) : LowerM Unit :=
  if a ||| b ||| c ||| d ≤ 0xff then
    modifyCode (·.pushWord (opWord op a b) |>.pushHalf (c ||| d <<< 8).toUInt16)
  else unsupported
/-- Whether all operands fit in 8 bits. -/
@[inline] def fitsByte (as bs : Array UInt32) : Bool :=
  bs.foldl (· ||| ·) (as.foldl (· ||| ·) 0) ≤ 0xff
/-- Appends the 8-bit operands `as` and `bs`, and an unused byte if the size is odd. -/
@[inline] def pushOperands (code : ByteArray) (as bs : Array UInt32) : ByteArray :=
  let code := bs.foldl (·.push ·.toUInt8) (as.foldl (·.push ·.toUInt8) code)
  if (as.size + bs.size) % 2 == 1 then code.push 0 else code
/--
Appends an instruction of a numbered family, with the operands `as` and `bs`. For example,
`emitN .call1 3` appends `call3`.
-/
def emitN (op1 : Op) (n : Nat) (as bs : Array UInt32) : LowerM Unit := do
  if fitsByte as bs then
    modifyCode fun code => pushOperands (code.pushHalf (op1.toCode + n.toUInt16 - 1)) as bs
  else unsupported
/-- Appends an operand with 32 bits to the last instruction. -/
def word (w : UInt32) : LowerM Unit := modifyCode (·.pushWord w)
/-- Appends an operand with 16 bits to the last instruction. -/
def half (w : UInt32) : LowerM Unit :=
  if w ≤ 0xffff then modifyCode (·.pushHalf w.toUInt16) else unsupported
/-- The same as `emit1 op a; half w`. -/
def emit1Half (op : Op) (a w : UInt32) : LowerM Unit :=
  if a ≤ 0xff && w ≤ 0xffff then
    modifyCode (·.pushWord (opWord op a 0) |>.pushHalf w.toUInt16)
  else unsupported
/-- The same as `emit2 op a b; half w`. -/
def emit2Half (op : Op) (a b w : UInt32) : LowerM Unit :=
  if a ||| b ≤ 0xff && w ≤ 0xffff then
    modifyCode (·.pushWord (opWord op a b) |>.pushHalf w.toUInt16)
  else unsupported
/-- Appends `d := mov x`, or `d := wide_mov x` if an operand does not fit in 8 bits. -/
def emitMov (d x : UInt32) : LowerM Unit :=
  if d ||| x ≤ 0xff then modifyCode (·.pushWord (opWord .mov d x))
  else modifyCode (·.pushHalf (Op.toCode .wide_mov) |>.pushWord d |>.pushWord x)
/-- Appends `d := movi n`, or `d := wide_movi n` if an operand does not fit in 8 bits. -/
def emitMovi (d n : UInt32) : LowerM Unit :=
  if d ||| n ≤ 0xff then modifyCode (·.pushWord (opWord .movi d n))
  else modifyCode (·.pushHalf (Op.toCode .wide_movi) |>.pushWord d |>.pushWord n)
/-- Adds `v` to the constant pool and returns the index of `v`. -/
def const (v : UInt64) : LowerM UInt32 := do
  (← read).pool.modifyGet fun pool =>
    ((pool.usize >>> 3).toUInt32, pool.pushWord v.toUInt32 |>.pushWord (v >>> 32).toUInt32)
/-- Adds `v` to the constant pool and appends the index of `v` as an operand. -/
def constOperand (v : UInt64) : LowerM Unit := do half (← const v)

/-!
## Jumps

A jump contains the distance from its opcode to its target. At a jump to a pending block, the target
is unknown, so the 16 bits for the distance are a *gap* that is filled later. Several jumps can have
the same target. We store the list of their gaps in the gaps themselves.

For example, suppose that the gaps at the positions 10 and 40 belong to jumps to label 3.
* `labels[3]` is 40, the position of the last gap.
* The gap at position 40 contains 30, the number of bytes from the gap before it.
* The gap at position 10 contains 0, which ends the list.

When label 3 is placed at position 100, the list tells us which gaps to fill. The jump with the gap
at position 40 has its opcode at position 38. It is 62 bytes in front of the target, so the gap gets
the distance 31. The gap at position 10 gets the distance 46.

A distance that does not fit in 16 bits goes to the constant pool, and the jump becomes a *far
jump*. It has another opcode, for example `far_jmp` for `jmp`, and its gap contains the index of the
constant. The size of the jump stays the same. There are three reasons for a far jump:
* The target is the start of the function and is too far away.
* `place` finds that a jump is too far away from the target. It then changes the opcode in the
  bytecode.
* The gap before the gap of the jump is more than 65,535 bytes away. The constant then contains the
  position of the gap before it, until `place` replaces it with the distance.

-/

/-- The opcode of the far jump for the jump `op`. -/
@[inline] def farOp (op : UInt16) : UInt16 := op + (Op.toCode .far_jmp - Op.toCode .jmp)

/-- Adds a constant for a far jump and returns its index. -/
def farConst (v : UInt32) : LowerM UInt16 := do
  let i ← const v.toUInt64
  if i > 0xffff then unsupported
  return i.toUInt16

/--
Appends the opcode of a jump to `l` and its first operand. `op` is the opcode if the jump is not
far.
-/
def jumpTo (op : UInt16) (l : Label) : LowerM Unit := do
  let pos ← getPos
  if l == 0 then
    let distance := -(pos >>> 1)
    if pos ≤ 0xffff then near distance else far distance
  else
    let gap := pos + 2
    let prev ← modifyGet fun s => (s.labels[l]!, { s with labels := s.labels.set! l gap })
    if prev == 0 then near 0
    else if gap - prev ≤ 0xffff then near (gap - prev)
    else far prev
where
  near (v : UInt32) : LowerM Unit := modifyCode (·.pushWord (op.toUInt32 ||| v <<< 16))
  far (v : UInt32) : LowerM Unit := do
    let i ← farConst v
    modifyCode (·.pushHalf (farOp op) |>.pushHalf i)

/-- Appends the conditional jump `op l x n`. -/
def branch (op : Op) (l : Label) (x n : UInt32) : LowerM Unit := do
  jumpTo (op.toCode) l
  if x ||| n ≤ 0xff then modifyCode (·.pushHalf (x ||| n <<< 8).toUInt16) else unsupported

/-- Creates `n` consecutive labels and returns the first one. -/
def newLabels (n : Nat) : LowerM Label :=
  modifyGet fun s => (s.labels.size, { s with labels := Nat.iterate (·.push 0) n s.labels })

/-- Appends a jump to `l`. -/
def jmp (l : Label) : LowerM Unit := do
  jumpTo (Op.toCode .jmp) l
  let size ← getPos
  modify fun s => { s with jmpEnd := size }

/-- The position of the gap before the one at position `i`, whose content is `back`. -/
@[inline] def gapBefore (i : UInt32) (back : UInt16) : UInt32 :=
  if back == 0 then 0 else i - back.toUInt32

/--
Fills the gap at position `i`, and all gaps before it in the list, with the distance to position
`pos`. There is no far jump in the list, and all distances fit in 16 bits.
-/
partial def fillGaps (code : ByteArray) (i pos : UInt32) : ByteArray :=
  if i == 0 then code
  else
    let back := halfAt code i -- read before the update, so that `setHalf` need not copy `code`
    fillGaps (setHalf code i ((pos - (i - 2)) >>> 1).toUInt16) (gapBefore i back) pos

/-- Does the same as `fillGaps` for any list and any distances. -/
partial def fillFarGaps (i pos : UInt32) : LowerM Unit := do
  if i == 0 then return
  let code ← (← read).code.get
  let op := halfAt code (i - 2)
  let gap := halfAt code i
  let distance := (pos - (i - 2)) >>> 1
  if op ≥ Op.toCode .far_jmp then
    let entry := 8 * gap.toUInt32
    let prev ← (← read).pool.modifyGet fun pool =>
      let prev := wordAt pool entry -- read before the update
      (prev, setWord pool entry distance)
    fillFarGaps prev pos
  else
    if distance ≤ 0x7fff then modifyCode (setHalf · i distance.toUInt16)
    else
      let n ← farConst distance
      modifyCode fun code => setHalf (setHalf code (i - 2) (farOp op)) i n
    fillFarGaps (gapBefore i gap) pos

/--
Makes the current position the target of `l`. If the last instruction is a `jmp` to `l`, then
`place` removes this instruction, because its target is the next instruction anyway. If more than
65,535 bytes precede the current position, the `jmp` stays.
-/
def place (l : Label) : LowerM Unit := do
  let size ← getPos
  let (i, afterJmp) ← modifyGet fun s =>
    ((s.labels[l]!, s.jmpEnd == size), { s with labels := s.labels.set! l 0, jmpEnd := 0 })
  if size > 0xffff then fillFarGaps i size
  else modifyCode fun code =>
    if afterJmp && i + 2 == size then
      let back := halfAt code i
      fillGaps (truncate code (i - 2)) (gapBefore i back) (i - 2)
    else fillGaps code i size

/-!
## Stack slots

The stack slots of the variables in scope come first. The next ones are *temporaries*, which contain
values only during one λRC instruction. For example, the arguments of `call_n` must be in
consecutive stack slots, so lowering copies them to temporaries.

A variable keeps its stack slot until its scope ends, even if its last use is earlier. A liveness
analysis of the λRC code can find the last uses, so that later variables can use the same stack
slots.

In this section and in the following ones, a parameter or result of type `UInt32` with a name such
as `dst` is the index of a stack slot.
-/

/-- The stack slot of `x`. If `x` is not declared, lowering fails. -/
def slot (x : VarId) : LowerM UInt32 := do
  let i := (← get).slots[x.idx]?.getD noSlot
  if i == noSlot then unsupported
  return i

/-- A new temporary. -/
def temp : LowerM UInt32 :=
  modifyGet fun s =>
    let n := s.numSlots + 1
    (s.numSlots, { s with numSlots := n, maxSlots := max s.maxSlots n })

/--
Lets the temporaries start after the first `n` stack slots. A tail call copies its arguments to the
first stack slots, and there can be more arguments than variables in scope.
-/
def reserve (n : UInt32) : LowerM Unit :=
  modify fun s =>
    let n := max s.numSlots n
    { s with numSlots := n, maxSlots := max s.maxSlots n }

/-- Frees all temporaries. -/
def freeTemps : LowerM Unit := modify fun s => { s with numSlots := s.numVars, numLow := 0 }

/-- Frees all temporaries and assigns the next stack slot to `x`. -/
def declare (x : VarId) : LowerM UInt32 :=
  modifyGet fun s =>
    if h : x.idx < s.slots.size then
      let i := s.numVars
      let n := s.numVars + 1
      (i, { s with
        slots := s.slots.set x.idx i, numVars := n, numSlots := n, maxSlots := max s.maxSlots n
        numLow := 0 })
    else (noSlot, { s with failed := true })

/-- Frees all stack slots except the first `n`. -/
def leaveScope (n : UInt32) : LowerM Unit := modify fun s =>
  { s with numVars := n, numSlots := n, numLow := 0 }

/-!
## Low stack slots

In a function with many variables, a variable can have a stack slot above 255, which does not fit in
an operand with 8 bits. If the largest variable number is at least 200, then lowering reserves 16
*low* stack slots after the parameters. They contain no variables, but copies that are necessary
during one λRC instruction. A function with smaller variable numbers needs no low stack slots,
because its temporaries for operands with 8 bits also have stack slots below 256.

For example, let `f` have two parameters. Its low stack slots are 2 to 17. Let the variables `x`,
`y` and `z` be in the stack slots 1, 300 and 301. For `let z := Nat.add y x`, lowering appends
```
3 := wide_mov 300
2 := nat_add 3 1
301 := wide_mov 2
```

If `f` has more than 240 parameters, then the low stack slots are 240 to 255. A caller stores
parameters there, so `f` begins with instructions that move these parameters to stack slots behind
all other parameters. A tail call of `f` to itself stores its arguments in the same place as a
caller does. It jumps to the start of `f`, so the same instructions move them.
-/

/-- The number of low stack slots. -/
abbrev maxLow : UInt32 := 16

/-- An unused low stack slot. -/
def newLow : LowerM UInt32 := do
  let low := (← read).low
  let n ← modifyGet fun s => (s.numLow, { s with numLow := s.numLow + 1 })
  if low == 0 || n ≥ maxLow then unsupported
  return low + n

/-- The stack slot `x` if it is below 256, or a low stack slot with a copy of its content. -/
@[inline] def toLow (x : UInt32) : LowerM UInt32 := do
  if x ≤ 0xff then return x
  let r ← newLow
  emitMov r x
  return r

/-- The same as `slot`, but below 256. -/
def lowSlot (x : VarId) : LowerM UInt32 := do toLow (← slot x)

/-- A new temporary below 256. -/
def lowTemp : LowerM UInt32 := do
  if (← get).numSlots ≤ 0xff then temp else newLow

/-- Runs `act` and then frees the temporaries of `act`. -/
@[inline] def withTemps (act : LowerM Unit) : LowerM Unit := do
  let s ← get
  let numSlots := s.numSlots
  let numLow := s.numLow
  act
  modify fun s => { s with numSlots, numLow }

/--
The stack slot of an argument. For an erased argument, it is a temporary that contains the tagged
scalar 0.
-/
def argSlot : Arg → LowerM UInt32
  | .var x => slot x
  | .erased => do let t ← temp; emitMovi t 1; return t

/-- The same as `argSlot`, but below 256. -/
def lowArg : Arg → LowerM UInt32
  | .var x => lowSlot x
  | .erased => do let t ← lowTemp; emit2 .movi t 1; return t

/-- Copies an argument to `dst`. -/
def moveArg (dst : UInt32) : Arg → LowerM Unit
  | .var x => do let x ← slot x; if x != dst then emitMov dst x
  | .erased => emitMovi dst 1

/--
Copies the arguments to consecutive temporaries and returns the first one. `args` is not empty.
-/
def moveToTemps (args : @& Array Arg) : LowerM UInt32 := do
  let ts ← args.mapM fun _ => temp
  for h : i in *...args.size do moveArg ts[i]! args[i]
  return ts[0]!

/--
Copies the arguments to consecutive stack slots, starting with `dst`. If the destination of one
argument is the source of another one, then all arguments are copied to temporaries first. The
destinations must not be temporaries.
-/
def parallelMove (dst : UInt32) (args : @& Array Arg) : LowerM Unit := do
  let dstEnd := dst + args.size.toUInt32
  let slots := (← get).slots
  let conflict := args.size.any fun i h => match args[i] with
    | .var x =>
      let x := slots[x.idx]?.getD noSlot
      x != dst + i.toUInt32 && dst ≤ x && x < dstEnd
    | .erased => false
  if conflict then
    let t ← moveToTemps args
    for i in *...args.size do emitMov (dst + i.toUInt32) (t + i.toUInt32)
  else
    for h : i in *...args.size do moveArg (dst + i.toUInt32) args[i]

/--
Copies the arguments to consecutive stack slots, starting with `dst`, and then performs a jump or a
tail call. For example, let `f x_1 x_2` end with the tail call `f x_2 x_1`. This becomes the single
instruction `jmp_mov2 t 0 1 1 0`, which exchanges the stack slots 0 and 1 and jumps to the start `t`
of `f`. Arguments that are already in the correct stack slot are not copied.

`moveAnd ds xs` appends this instruction, where `ds` are the destinations and `xs` the sources. If
there is nothing to copy, then `plain` appends the jump or the tail call. If there are more than 8
arguments, or if a stack slot can be too large for 8 bits, then separate instructions copy the
arguments first.
-/
@[inline] def moveThen (dst : UInt32) (args : @& Array Arg) (plain : LowerM Unit)
    (moveAnd : (ds xs : Array UInt32) → LowerM Unit) : LowerM Unit := do
  let dstEnd := dst + args.size.toUInt32
  reserve dstEnd
  let s ← get
  -- at most 8 erased arguments need a temporary
  let fits := s.numSlots ≤ 0xf8 || dstEnd ≤ 0x100 && args.all fun
    | .var x => s.slots[x.idx]?.getD noSlot ≤ 0xff
    | .erased => false
  if args.size ≤ 8 && fits then
    let xs ← args.mapM argSlot
    let moves := (Array.range xs.size).filter fun i => xs[i]! != dst + i.toUInt32
    if moves.isEmpty then plain
    else moveAnd (moves.map fun i => dst + i.toUInt32) (moves.map fun i => xs[i]!)
  else
    parallelMove dst args
    plain

/-- Copies the arguments to consecutive stack slots, starting with `dst`, and jumps to `l`. -/
def moveJump (dst : UInt32) (args : @& Array Arg) (l : Label) : LowerM Unit :=
  moveThen dst args (jmp l) fun ds xs => do
    jumpTo (Op.toCode .jmp_mov1 + ds.size.toUInt16 - 1) l
    if fitsByte ds xs then modifyCode (pushOperands · ds xs) else unsupported

/-!
## Expressions

The following functions append the instructions for an expression. `dst` is the stack slot for its
value.
-/

/-- Stores the number `v` in `dst`. -/
def emitConst (dst : UInt32) (v : UInt64) : LowerM Unit :=
  if v ≤ 0xffffffff then emitMovi dst v.toUInt32
  else do emit1Half .movk dst (← const v)

/-- The position of the width of `ty` in the family that starts with `load64` or `store64`. -/
def widthIdx (ty : IRType) : Nat := ty.width.ctorIdx

/--
Stores the arguments in consecutive fields of the object in `dst`. The first field begins `off`
bytes after the start of the object.
-/
def storeFields (dst off : UInt32) (args : @& Array Arg) : LowerM Unit := do
  for h : i in *...args.size do
    withTemps do emit2Half .store64 dst (← lowArg args[i]) (off + 8 * i.toUInt32)

/-- Whether one instruction of the family `ctor1` or `reuse1` can store all object fields. -/
def hasCtorOp (c : @& CtorInfo) (args : @& Array Arg) : Bool :=
  1 ≤ args.size && args.size ≤ 8 && args.size == c.size && c.scalarSize ≤ 0xff

/-- Applies a function that C++ finds by its name. See `newSite`. -/
def emitSiteCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg)
    (pap := false) : LowerM Unit := do
  let x ← if args.isEmpty then pure 0 else moveToTemps args
  emit1Half .site_call dst (← const (← newSite fn mod pap)); word x; word args.size.toUInt32

/-- Boxes the scalar of type `ty` in `x`. -/
def emitBox (dst : UInt32) (ty : @& IRType) (x : UInt32) : LowerM Unit :=
  match ty with
  | .uint8 | .uint16 | .uint32 => emit2 .box dst x
  | .uint64 | .usize => emit2 .box_uint64 dst x
  | .float => emit2 .box_float dst x
  | .float32 => emit2 .box_float32 dst x
  | _ => unsupported

/-- Unboxes the object in `x`, which is borrowed, to a scalar of type `ty`. -/
def emitUnbox (dst : UInt32) (ty : @& IRType) (x : UInt32) : LowerM Unit :=
  match ty with
  | .uint8 => emit2 .unbox8 dst x
  | .uint16 => emit2 .unbox16 dst x
  | .uint32 => emit2 .unbox dst x
  | .uint64 | .usize => emit2 .unbox_uint64 dst x
  | .float => emit2 .unbox_float dst x
  | .float32 => emit2 .unbox_float32 dst x
  | _ => unsupported

/--
Calls a native function with at most 12 arguments. The parameters and the result of the native
function are objects, but those of the λRC declaration can be scalars. We therefore box scalar
arguments and unbox a scalar result. If the native function consumes the argument for a borrowed
parameter, then we acquire a reference to this argument before the call.
-/
def emitBoxedCall (dst : UInt32) (sym : @& Symbol) (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  let xs ← d.params.zip args |>.mapM fun (p, a) => do
    let .var y := a | lowArg a
    if p.ty.isScalar then
      let x ← slot y
      let t ← lowTemp -- also contains the copy of `x`, because there are only 16 low stack slots
      if x ≤ 0xff then emitBox t p.ty x else emitMov t x; emitBox t p.ty t
      return t
    let x ← lowSlot y
    if p.borrow && sym.consumesBorrowed then emit1 .inc x
    return x
  let ret := d.resultType
  let res ← if ret.isScalar then lowTemp else pure dst
  emitN .ncall1 args.size #[res] xs; constOperand sym.nativeAddr.toUInt64
  if ret.isScalar then
    emitUnbox dst ret res
    if ret matches .uint64 | .usize | .float | .float32 then emit1 .dec res

/-- Calls the declaration of `sym` with all its arguments. -/
def lowerCall (dst : UInt32) (sym : @& Symbol) (fn : @& FunId) (mod : @& Name)
    (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  unless d.params.size == args.size do return ← unsupported
  if sym.native then
    if let some op := sym.primOp? then
      match externArgs d.params args with
      | #[x] => emit2 op dst (← lowArg x)
      | #[x, y] => emit3 op dst (← lowArg x) (← lowArg y)
      | #[x, y, z] => emit4 op dst (← lowArg x) (← lowArg y) (← lowArg z)
      | _ => unsupported -- `Op.signature?` has at most 3 inputs
      return
    if sym.nativeAddr != 0 && args.size ≤ 12 then
      return ← emitBoxedCall dst sym args
    emitSiteCall dst fn mod args
  else
    let f ← getFnIndex d
    if args.size ≤ 8 then
      let xs ← args.mapM lowArg
      emitN .call1 args.size #[dst] xs; word f
    else
      let x ← moveToTemps args
      emit1 .call_n dst; word f; word x; word args.size.toUInt32

abbrev closureFixed : UInt32 := Runtime.closureFixed.toUInt32
def fieldOffset (i : Nat) : UInt32 := (Obj.fieldOffset i.toUSize).toUInt32

/-- Applies `fn` partially. -/
def lowerPap (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  let some sym ← getSymbol fn mod | emitSiteCall dst fn mod args (pap := true)
  let d := sym.decl
  -- the captured arguments in front of `args`
  let fixed := if sym.native then 0 else closureFixed
  let arity := d.params.size.toUInt32 + fixed
  -- the runtime stores the arity in 16 bits
  if arity > 0xffff then return ← unsupported
  -- `store64` has 16 bits for the position of an argument in the closure
  if args.size > 0x1000 || sym.native && sym.nativeAddr == 0 then
    return ← emitSiteCall dst fn mod args (pap := true)
  emit1 .alloc_closure dst; half arity; half (args.size.toUInt32 + fixed)
  constOperand (if sym.native then sym.nativeAddr.toUInt64 else cstubAddr arity)
  unless sym.native do
    let f ← getFnIndex d
    emit1 .set_ctx dst; word (f * 2 + 1)
  storeFields dst (24 + 8 * fixed) args

/-- Stores the value of the expression `e` of type `ty` in `dst`. -/
def lowerExpr (dst : UInt32) (ty : @& IRType) (e : @& IR.Expr) : LowerM Unit := do
  match e with
  | .ctor c args =>
    if c.isScalar then emitConst dst (2 * c.cidx.toUInt64 + 1)
    else if hasCtorOp c args then
      let xs ← args.mapM lowArg
      emitN .ctor1 args.size #[dst, c.cidx.toUInt32, c.scalarSize] xs
    else
      emit3 .alloc_ctor dst c.cidx.toUInt32 c.size.toUInt32; half c.scalarSize
      storeFields dst (fieldOffset 0) args
  | .reset n x => emit3 .reset dst (← lowSlot x) n.toUInt32
  | .reuse x c _ args =>
    let x ← lowSlot x
    if hasCtorOp c args then
      let xs ← args.mapM lowArg
      emitN .reuse1 args.size #[dst, x, c.cidx.toUInt32, c.scalarSize] xs
    else
      emit4 .reuse_n dst x c.cidx.toUInt32 c.size.toUInt32; half c.scalarSize
      storeFields dst (fieldOffset 0) args
  | .proj i x | .uproj i x => emit2Half .load64 dst (← lowSlot x) (fieldOffset i)
  | .sproj n off x =>
    emitN .load64 (widthIdx ty + 1) #[dst, ← lowSlot x] #[]
    half (fieldOffset n + off.toUInt32)
  | .fap fn args mod =>
    if args.isEmpty then
      if ty matches .struct .. | .union .. then return ← unsupported
      let site ← newConstSite fn mod ty
      emit1Half .ldconst dst (← const site); word (constIndex site)
    else if let some sym ← getSymbol fn mod then lowerCall dst sym fn mod args
    else emitSiteCall dst fn mod args
  | .pap fn args mod => lowerPap dst fn mod args
  | .ap f args =>
    let f ← lowSlot f
    if args.isEmpty then return ← unsupported
    if args.size ≤ 4 then
      let xs ← args.mapM lowArg
      emitN .apply1 args.size #[dst, f] xs
    else
      let x ← moveToTemps args
      emit2 .apply_n dst f; word args.size.toUInt32; word x
  | .box ty x => emitBox dst ty (← lowSlot x)
  | .unbox x => emitUnbox dst ty (← lowSlot x)
  | .lit v =>
    let (v, isObj) := v.bits ty
    if isObj then emit1Half .movk dst (← const v); emit1 .inc_ref dst else emitConst dst v
  | .isShared x => emit2 .is_shared dst (← lowSlot x)

/-!
## Function bodies

The bytecode begins with the body of the declaration, and the pending blocks follow. After a `case`,
the first block is the default alternative, or the last alternative if there is no default. The
tests of all other alternatives are in front of it, so it needs no test and no jump. In the example
`h`, this is the alternative for `Bool.true`.
-/

/--
Lowers `let x := fn args; ret x`, where `dst` is the stack slot of `x`:
* If `fn` is the function itself, the call becomes a jump to the start.
* If `fn` is another bytecode function, the call becomes a `tailcall`, and `fn` takes over the stack
  frame.
* Otherwise the call is followed by a `ret`.
-/
def lowerTailCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  if fn == (← read).fn then
    return ← moveJump 0 args 0
  let some sym ← getSymbol fn mod
    | emitSiteCall dst fn mod args; emit1 .ret dst
  if sym.native || sym.decl.params.size != args.size then
    lowerCall dst sym fn mod args
    emit1 .ret dst
  else
    let f ← getFnIndex sym.decl
    moveThen 0 args (do emit0 .tailcall; word f) fun ds xs => do
      emitN .tailcall_mov1 ds.size ds xs; word f

/-- Lowers the code `b` up to its `ret`, `jmp`, `case` or `unreachable`. -/
partial def lowerBlock (b : @& FnBody) : LowerM Unit := do
  if (← read).low != 0 then freeTemps
  match b with
  | .vdecl x ty e b =>
    let slot ← declare x
    let dst ← if slot ≤ 0xff then pure slot else newLow
    if let (.fap fn args mod, .ret (.var y)) := (e, b) then
      if !args.isEmpty && x == y then
        return ← lowerTailCall dst fn mod args
    if let .proj i y := e then
      if let .inc z 1 _ _ b := b then
        if z == x then
          emit2Half .proj_inc dst (← lowSlot y) (fieldOffset i)
          if dst != slot then emitMov slot dst
          return ← lowerBlock b
    lowerExpr dst ty e
    if dst != slot then emitMov slot dst
    lowerBlock b
  | .jdecl j xs v b =>
    unless j.idx < (← get).jps.size do return ← unsupported
    let firstParam := (← get).numVars
    xs.forM fun x => discard <| declare x.x
    modify fun s => { s with jps := s.jps.set! j.idx (some (firstParam, xs.size)) }
    modify fun s =>
      { s with blocks := s.blocks.push { label := j.idx + 1, numVars := s.numVars, body := v } }
    lowerBlock b
  | .set x i y b =>
    freeTemps
    emit2Half .store64 (← lowSlot x) (← lowArg y) (fieldOffset i)
    lowerBlock b
  | .setTag x cidx b => emit2 .set_tag (← lowSlot x) cidx.toUInt32; lowerBlock b
  | .uset x i y b => emit2Half .store64 (← lowSlot x) (← lowSlot y) (fieldOffset i); lowerBlock b
  | .sset x i off y ty b =>
    emitN .store64 (widthIdx ty + 1) #[← lowSlot x, ← lowSlot y] #[]
    half (fieldOffset i + off.toUInt32)
    lowerBlock b
  -- an `inc` or `dec` that is marked as `persistent` is necessary, see "The contract with C++"
  | .inc x n c _ b =>
    let x ← lowSlot x
    if n == 1 then emit1 (if c then .inc else .inc_ref) x
    else
      (n / 0xff).forM fun _ _ => emit2 (if c then .inc_n else .inc_ref_n) x 0xff
      if n % 0xff != 0 then emit2 (if c then .inc_n else .inc_ref_n) x (n % 0xff).toUInt32
    lowerBlock b
  | .dec x n c _ b =>
    let x ← lowSlot x
    n.forM fun _ _ => emit1 (if c then .dec else .dec_ref) x
    lowerBlock b
  | .del x b => emit1 .del (← lowSlot x); lowerBlock b
  | .case _ x ty alts =>
    freeTemps
    let x ← lowSlot x
    -- the last alternative that can match follows the tests of the others
    let some last := alts.findIdx? Alt.isDefault <|>
        (if alts.isEmpty then none else some (alts.size - 1))
      | emit0 .unreachable
    let op : Op := if ty.isScalar then .br_eq else .br_tag_eq
    let label ← newLabels (last + 1)
    for i in *...last do
      if let .ctor c _ := alts[i]! then
        if c.cidx ≤ 0xff then branch op (label + i) x c.cidx.toUInt32
        else withTemps do
          let t ← lowTemp
          -- a heap object has a smaller index, so `x` can only match as a tagged scalar
          emitConst t (if ty.isScalar then c.cidx.toUInt64 else 2 * c.cidx.toUInt64 + 1)
          emit3 .uint64_dec_eq t x t
          branch .br_eq (label + i) t 1
    let numVars := (← get).numVars -- a reference to `s` in `fold` would cause a copy of `s.blocks`
    modify fun s =>
      { s with blocks := (last + 1).fold (init := s.blocks) fun i _ blocks =>
          blocks.push { label := label + i, numVars, body := alts[i]!.body } }
  | .ret (.var x) => emit1 .ret (← lowSlot x)
  | .ret .erased => emit1 .reti 1
  | .jmp j args =>
    let some (some (firstParam, numParams)) := (← get).jps[j.idx]? | unsupported
    unless numParams == args.size do return ← unsupported
    freeTemps
    moveJump firstParam args (j.idx + 1)
  | .unreachable => emit0 .unreachable

/-! ## Declarations -/

/-- The result of lowering. -/
structure Bytecode where
  code : ByteArray
  pool : ByteArray

/--
Lowers the declaration `d`. The result is `none` in each of the following cases:
* `d` has no body, or the body is not supported or malformed.
* The number of a variable is greater than `Stack.maxVars`.
* The stack frame needs more than `Stack.maxFrame` bytes.
* The bytecode has 4 GiB or more.
* An operand does not fit in its number of bits. For example, the constant pool can have at most
  65,536 entries.
-/
@[export lean_bc_lower]
def lower (d : Decl) : BaseIO (Option Bytecode) := do
  let .fdecl f xs _ b info := d | return none
  -- `info` does not count the parameters of a declaration from `mkDummyExternDecl`
  let maxVar := xs.foldl (max · ·.x.idx) info.maxVar
  if maxVar > Stack.maxVars then return none
  -- 0 means that there are no low stack slots
  let low := if maxVar < 200 then 0 else max 1 (min xs.size 240)
  let lower : LowerM Unit := do
    xs.forM fun x => discard <| declare x.x
    if low != 0 then
      let free := max (← get).numVars (low.toUInt32 + maxLow)
      -- the parameters in the low stack slots move behind the others
      let moved := xs.extract low (low + maxLow.toNat)
      for h : i in *...moved.size do
        let dst := free + i.toUInt32
        emitMov dst (low + i).toUInt32
        modify fun s => { s with slots := s.slots.set! moved[i].x.idx dst }
      let n := free + moved.size.toUInt32
      modify ({ · with numVars := n, numSlots := n, maxSlots := n })
    if ← hasMemoryLimit then emit0 .check_memory
    lowerBlock b
    checkSize
    -- after a failure, the gaps are possibly wrong
    while !(← get).failed do
      let some { label, numVars, body } := (← get).blocks.back? | break
      modify fun s => { s with blocks := s.blocks.pop }
      place label
      leaveScope numVars
      lowerBlock body
      checkSize
  let code ← IO.mkRef (.emptyWithCapacity (16 * maxVar + 32))
  let pool ← IO.mkRef (ByteArray.emptyWithCapacity (2 * maxVar + 64) |>.pushWord 0 |>.pushWord 0)
  let ((), s) ← (lower { fn := f, code, pool, low := low.toUInt32 }).run {
    slots := Array.replicate (maxVar + 1) noSlot
    labels := Array.replicate (info.maxJp + 2) 0
    jps := Array.replicate (info.maxJp + 1) none }
  let frame := s.maxSlots.toUInt64 * 8 + callerSize.toUInt64
  -- a gap is still open if a jump is outside the scope of its join point
  if s.failed || s.labels.any (· != 0) || frame > Stack.maxFrame then return none
  return some { code := ← code.get, pool := setWord (← pool.swap .empty) 0 frame.toUInt32 }

end Lean.Compiler.Bytecode.Lower
