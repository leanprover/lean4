/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.Bytecode.Loop
import Init.Data.ByteArray.Wide
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.While

/-!
# Lowering from λRC to bytecode

`lower` translates an IR declaration to a bytecode function. It visits the body once and answers
two questions on the way: in which slot does a variable live, and where does a jump go?

The variables in scope occupy the first slots of the frame, in the order of their declaration.
When a scope ends, its slots become free. So the alternatives of a `case` use the same slots. A
join point reserves slots for its parameters in the same way.

An alternative of a `case` or the body of a join point becomes a block. A block waits until all
code that jumps to it is complete. The following example leaves out reference counting and the
check of the memory limit:
```
f x_1 x_2 := case x_1 of | c_0 → ret x_2 | c_1 → ret x_1
```
The parameters have the slots at the byte offsets 0 and 8. This is the bytecode, with the position
of each instruction in code words:
```
0: br_tag_eq 0 0 3
4: ret 0
6: ret 8
```
`br_tag_eq` compares the constructor index of the object in slot 0 with the number 0. If they are
equal, it jumps to the first alternative at position 6, which is 3 code words after the operand at
position 3. The last alternative needs no test and follows directly.

C++ holds the lock of the interpreter state while it calls `lower`. Interpreted code can wait for
the same lock, so lowering must not run any. In particular, it must not panic, because the message
can go to an interpreted `stderr` stream.
-/

namespace Lean.Compiler.Bytecode.Lower

open IR

open Bytecode.Loop (Op)
open Bytecode.Runtime (callerSize)

set_option autoImplicit false

/--
Returns the function index of `d` for the active setting of `interpreter.prefer_native`. C++
records the callee, which keeps the bytecode of `d` alive as long as the bytecode of the caller.
-/
@[extern "lean_bc_fn_index"] opaque getFnIndex (d : @& Decl) : BaseIO UInt32
/--
Address of a new site. A site describes an application that C++ resolves by name at execution
time, here a full or partial application of `fn`. `args` lists byte offsets of argument slots. The
site borrows both names from the caller's IR.
-/
@[extern "lean_bc_site"]
opaque newSite (fn mod : @& Name) (args : @& Array UInt32) (pap : Bool) : BaseIO UInt64
/--
Address of a new site for the constant `fn`. The type tells C++ how to read a native constant.
-/
@[extern "lean_bc_const_site"]
opaque newConstSite (fn mod : @& Name) (ty : @& IRType) : BaseIO UInt64
/-- index of a constant site in each thread's constant table -/
@[extern "lean_bc_const_index"] opaque constIndex (site : UInt64) : UInt32
/-- address of the C stub for the total closure arity, including the context arguments -/
@[extern "lean_bc_cstub_addr"] opaque cstubAddr (arity : UInt32) : UInt64
/--
Whether a memory limit is in force. In this case, a function checks memory at entry, and a
recursive jump to entry repeats the check.
-/
@[extern "lean_bc_has_memory_limit"] opaque hasMemoryLimit : BaseIO Bool

/-!
## Buffers

The bytecode and the constant pool grow in byte arrays, in the byte order of the machine. All
supported platforms are little-endian. The position of a code word is its index in the bytecode.
-/

/-- Appends the four bytes of `w`. -/
@[extern c inline "({ lean_object * a_ = #1; uint32_t w_ = #2; size_t n_ = lean_sarray_size(a_); \
    if (LEAN_LIKELY(lean_is_exclusive(a_) && n_ + 4 <= lean_sarray_capacity(a_))) { \
      __builtin_memcpy(lean_sarray_cptr(a_) + n_, &w_, 4); lean_sarray_set_size(a_, n_ + 4); \
    } else for (int i_ = 0; i_ < 32; i_ += 8) a_ = lean_byte_array_push(a_, (uint8_t)(w_ >> i_)); \
    a_; })"]
def _root_.ByteArray.pushWord (a : ByteArray) (w : UInt32) : ByteArray :=
  a.push w.toUInt8 |>.push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
/-- Truncates the code to `n` words. -/
@[extern c inline "({ lean_object * a_ = lean_sarray_ensure_exclusive(#1); \
    lean_sarray_set_size(a_, 4 * (size_t)#2); a_; })"]
def truncate (a : ByteArray) (n : UInt32) : ByteArray := a.extract 0 (4 * n.toNat)
def numWords (a : ByteArray) : UInt32 := (a.usize >>> 2).toUInt32
def wordAt (a : ByteArray) (i : UInt32) : UInt32 :=
  let i := 4 * i.toNat
  if h : i + 4 ≤ a.size then a.getUInt32LE i else 0
/-- Overwrites the code word at position `i` with `w`. -/
def setWord (a : ByteArray) (i w : UInt32) : ByteArray :=
  let i := 4 * i.toNat
  if h : i + 4 ≤ a.size then a.setUInt32LE i w else a

@[extern c inline "(uint32_t)#1"] opaque opNum (op : Op) : UInt32
/-- candidate primitive instruction for a C symbol -/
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

def externCName? : Decl → Option String
  | .extern _ _ _ ext => match getExternEntryFor ext `c with
    | some (.standard _ fn) => some fn
    | _ => none
  | _ => none

/-- A declaration and the way to call it. -/
structure Symbol where
  decl : Decl
  /-- address of the native function that takes and returns objects, or `0` if unavailable -/
  nativeAddr : USize
  /--
  whether the native function is a `_boxed` wrapper, which consumes the arguments of borrowed
  parameters too
  -/
  consumesBorrowed : Bool
  /-- whether `decl` has a native function or is an `extern` whose address is unknown -/
  native : Bool
  primOp? : Option Op := none

/-- Drops the entries for `void` and erased parameters, which the C function omits. -/
@[inline] def externArgs {α : Type} (ps : @& Array Param) (args : Array α) : Array α :=
  if ps.any skips then ps.zip args |>.filterMap fun (p, a) => if skips p then none else some a
  else args
where
  skips (p : Param) : Bool := p.ty.isVoid || p.ty.isErased

/--
A primitive can replace a call only if the arity matches and the primitive agrees with the
declaration on which objects it consumes.
-/
def primOpFor? (fn : String) (ps : Array Param) : Option Op := do
  let op ← primOp? fn
  let ps := externArgs ps ps
  guard <| ps.size == op.primArity &&
    ps.size.all fun i _ => ps[i].ty.isScalar || ps[i].borrow != op.consumes i
  return op

@[export lean_bc_mk_symbol]
def mkSymbol (d : Decl) (nativeAddr : USize) (consumesBorrowed : Bool) : Option Symbol :=
  let native := nativeAddr != 0
  some { decl := d, nativeAddr, consumesBorrowed, native := native || d.isExtern
         primOp? := guard native *> externCName? d >>= (primOpFor? · d.params) }

/--
The symbol of `fn`, or `none` if lookup fails or would wait for another task. That task could need
the lock that C++ holds during lowering. A call without a symbol becomes a site.
-/
@[extern "lean_bc_symbol"] opaque getSymbol (fn mod : @& Name) : BaseIO (Option Symbol)

/--
Zero denotes function entry. Join point `j` has label `j.idx + 1`. Case alternatives use labels
above the range reserved for join points.
-/
abbrev Label := Nat

/-- A pending body and the number of variable slots to keep when lowering resumes at `label`. -/
structure Block where
  label : Label
  numVars : UInt32
  body : FnBody

structure State where
  /-- pending blocks, with the next block at the end -/
  blocks : Array Block := #[]
  /-- position of the latest operand that waits for each label, or zero if none -/
  labels : Array UInt32
  /-- first parameter byte offset and parameter count for each join point once declared -/
  jps : Array (Option (UInt32 × Nat))
  /-- position after the latest `jmp`, reset to zero whenever we place a label -/
  jmpEnd : UInt32 := 0
  /-- slot of each variable by its index, or `noSlot` if undeclared -/
  slots : Array UInt32
  /-- number of slots reserved for variables, including join point parameters -/
  numVars : UInt32 := 0
  /-- number of slots reserved at this point, including temporaries -/
  numSlots : UInt32 := 0
  /-- largest value of `numSlots` so far -/
  maxSlots : UInt32 := 0
  /-- whether lowering met unsupported or malformed IR -/
  failed : Bool := false

/-- marker for a variable with no slot, distinct from every multiple of eight -/
abbrev noSlot : UInt32 := 1

structure Context where
  /-- the name of the function, which identifies recursive tail calls -/
  fn : FunId
  code : IO.Ref ByteArray
  /-- the constant pool, whose entry 0 is the frame size -/
  pool : IO.Ref ByteArray

abbrev LowerM := ReaderT Context (StateRefT State BaseIO)

def unsupported : LowerM Unit := modify fun s => { s with failed := true }

/-!
## Instructions

`emit0` to `emit4` append an instruction with the given number of operands.
-/

@[inline] def modifyCode (f : ByteArray → ByteArray) : LowerM Unit := do
  (← read).code.modify f
@[inline] def getNumWords : LowerM UInt32 := return numWords (← (← read).code.get)
def emit0 (op : Op) : LowerM Unit := modifyCode (·.pushWord (opNum op))
def emit1 (op : Op) (a : UInt32) : LowerM Unit :=
  modifyCode (·.pushWord (opNum op) |>.pushWord a)
def emit2 (op : Op) (a b : UInt32) : LowerM Unit :=
  modifyCode (·.pushWord (opNum op) |>.pushWord a |>.pushWord b)
def emit3 (op : Op) (a b c : UInt32) : LowerM Unit :=
  modifyCode (·.pushWord (opNum op) |>.pushWord a |>.pushWord b |>.pushWord c)
def emit4 (op : Op) (a b c d : UInt32) : LowerM Unit :=
  modifyCode (·.pushWord (opNum op) |>.pushWord a |>.pushWord b |>.pushWord c |>.pushWord d)
/--
Emits the instruction at position `n` in the family of `op1`, counting `op1` as one, with the
operands `as` and `bs`.
-/
def emitN (op1 : Op) (n : Nat) (as bs : Array UInt32) : LowerM Unit := modifyCode fun code =>
  bs.foldl (·.pushWord ·) (as.foldl (·.pushWord ·) (code.pushWord (opNum op1 + n.toUInt32 - 1)))
/-- Appends one more operand. -/
def operand (w : UInt32) : LowerM Unit := modifyCode (·.pushWord w)
/-- Appends `v` to the constant pool and emits its index as one operand. -/
def const (v : UInt64) : LowerM Unit := do
  let i ← (← read).pool.modifyGet fun pool =>
    ((pool.usize >>> 3).toUInt32, pool.pushWord v.toUInt32 |>.pushWord (v >>> 32).toUInt32)
  operand i

/-!
## Jump targets

An operand that refers to a label contains the distance from the operand to the label. Only label
0 has a known position when a jump to it is emitted. All other jumps go forward, and the operands
that wait for the same label form a chain. Suppose that the operands at the positions 5 and 12
refer to label 3. Then `labels[3]` is 12, the operand at 12 contains 5, and the operand at 5
contains 0. The number 0 ends the chain, because position 0 always contains an opcode. When label
3 is placed at position 20, the two operands become the distances 15 and 8.
-/

/-- Appends an operand that refers to `l`. -/
def target (l : Label) : LowerM Unit := do
  let i ← getNumWords
  if l == 0 then operand (0 - i)
  else operand (← modifyGet fun s => (s.labels[l]!, { s with labels := s.labels.set! l i }))

/-!
## Labels

The label of a block is placed when its block is lowered, after all jumps to it.
-/

/-- Reserves `n` consecutive labels and returns the first. -/
def newLabels (n : Nat) : LowerM Label :=
  modifyGet fun s => (s.labels.size, { s with labels := Nat.iterate (·.push 0) n s.labels })

def jmp (l : Label) : LowerM Unit := do
  emit0 .jmp
  target l
  let size ← getNumWords
  modify fun s => { s with jmpEnd := size }

/-- Replaces the operands in the chain from position `i` on by their distances to `pos`. -/
partial def resolve (code : ByteArray) (i pos : UInt32) : ByteArray :=
  if i == 0 then code
  else
    let prev := wordAt code i -- read before the update, so that `setWord` need not copy `code`
    resolve (setWord code i (pos - i)) prev pos

/--
Places `l` at the end of the bytecode. If the bytecode ends with a `jmp` to `l`, this `jmp` has no
effect and is removed first.
-/
def place (l : Label) : LowerM Unit := do
  let size ← getNumWords
  let (i, afterJmp) ← modifyGet fun s =>
    ((s.labels[l]!, s.jmpEnd == size), { s with labels := s.labels.set! l 0, jmpEnd := 0 })
  modifyCode fun code =>
    if afterJmp && i + 1 == size then
      let prev := wordAt code i
      resolve (truncate code (i - 1)) prev (i - 1)
    else resolve code i size

/-!
## Slots

From here on, a slot is given by its byte offset. The slots after the variables in scope hold
temporaries, which are values that only one IR instruction needs.

Jumps to join points and tail calls copy arguments to parameter slots of the same frame. The
copies take effect at the same time, since a destination can also hold another argument.
-/

/-- The slot of `x`. If `x` is not declared, lowering fails. -/
def slot (x : VarId) : LowerM UInt32 := do
  let i := (← get).slots[x.idx]?.getD noSlot
  if i == noSlot then unsupported
  return i

/-- Reserves a temporary and returns its byte offset. -/
def temp : LowerM UInt32 :=
  modifyGet fun s =>
    let n := s.numSlots + 1
    (s.numSlots * 8, { s with numSlots := n, maxSlots := max s.maxSlots n })

/--
Protects the first `n` slots from temporary allocation. A tail call can need more parameter slots
than the caller has variables.
-/
def reserve (n : UInt32) : LowerM Unit :=
  modify fun s =>
    let n := max s.numSlots n
    { s with numSlots := n, maxSlots := max s.maxSlots n }

def freeTemps : LowerM Unit := modify fun s => { s with numSlots := s.numVars }

/-- Assigns the next variable slot to `x`. Any previous temporaries must be dead. -/
def declare (x : VarId) : LowerM UInt32 :=
  modifyGet fun s =>
    if h : x.idx < s.slots.size then
      let i := s.numVars * 8
      let n := s.numVars + 1
      (i, { s with
        slots := s.slots.set x.idx i, numVars := n, numSlots := n, maxSlots := max s.maxSlots n })
    else (noSlot, { s with failed := true })

def leaveScope (n : UInt32) : LowerM Unit := modify fun s => { s with numVars := n, numSlots := n }

/-- The slot of an argument. An erased argument needs a temporary holding boxed zero. -/
def argSlot : Arg → LowerM UInt32
  | .var x => slot x
  | .erased => do let t ← temp; emit2 .movi t 1; return t

def moveArg (dst : UInt32) : Arg → LowerM Unit
  | .var x => do let x ← slot x; if x != dst then emit2 .mov dst x
  | .erased => emit2 .movi dst 1

/--
Copies a nonempty argument vector to consecutive temporaries and returns the first byte offset.
-/
def moveToTemps (args : @& Array Arg) : LowerM UInt32 := do
  let ts ← args.mapM fun _ => temp
  for h : i in *...args.size do moveArg ts[i]! args[i]
  return ts[0]!

/--
Emits a parallel assignment starting at byte offset `dst`. The caller must reserve the destination
range, so that temporaries used to preserve source values lie outside it.
-/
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
Emits the copies of `parallelMove`, followed by a jump or a tail call.

One instruction of the family `opMov1` can do both. Its operands are the destinations, the sources
and a last one, which `finish` appends. For example, let `f x_1 x_2` call itself as `f x_2 x_1`.
Then `jmp_mov2 0 8 8 0` swaps the slots 0 and 8, and `finish` appends the distance to the start of
`f`. An argument that is already in its destination needs no copy.

If no copies are necessary or if `args` has more than 8 elements, `plain` emits the jump or the
tail call as an instruction of its own.
-/
@[inline] def moveThen (opMov1 : Op) (dst : UInt32) (args : @& Array Arg)
    (finish plain : LowerM Unit) : LowerM Unit := do
  reserve (dst / 8 + args.size.toUInt32)
  if args.size ≤ 8 then
    let xs ← args.mapM argSlot
    let moves := (Array.range xs.size).filter fun i => xs[i]! != dst + 8 * i.toUInt32
    if moves.isEmpty then plain
    else
      emitN opMov1 moves.size (moves.map fun i => dst + 8 * i.toUInt32) (moves.map fun i => xs[i]!)
      finish
  else
    parallelMove dst args
    plain

/-!
## Expressions

The following functions emit the code for an expression whose value goes to the slot `dst`.
-/

def emitConst (dst : UInt32) (v : UInt64) : LowerM Unit :=
  if v ≤ 0xffffffff then emit2 .movi dst v.toUInt32
  else do emit1 .movk dst; const v

/-- index within the load and store families, counting from zero -/
def widthIdx (ty : IRType) : Nat := ty.width.ctorIdx

/--
Emits stores of `args` to consecutive fields of the object in slot `dst`, from the byte offset
`off` on.
-/
def storeFields (dst off : UInt32) (args : @& Array Arg) : LowerM Unit := do
  for h : i in *...args.size do emit3 .store64 dst (off + 8 * i.toUInt32) (← argSlot args[i])

/-- whether a single constructor or reuse instruction can initialize all the object fields -/
def hasCtorOp (c : @& CtorInfo) (args : @& Array Arg) : Bool :=
  1 ≤ args.size && args.size ≤ 8 && args.size == c.size

def emitSiteCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg)
    (pap := false) : LowerM Unit := do
  let args ← args.mapM argSlot
  emit1 .site_call dst; const (← newSite fn mod args pap)

def emitBox (dst : UInt32) (ty : @& IRType) (x : UInt32) : LowerM Unit :=
  match ty with
  | .uint8 | .uint16 | .uint32 => emit2 .box dst x
  | .uint64 | .usize => emit2 .boxUInt64 dst x
  | .float => emit2 .box_float dst x
  | .float32 => emit2 .box_float32 dst x
  | _ => unsupported

/-- Emits code that unboxes the object in slot `x`, which is borrowed, to a scalar of type `ty`. -/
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
Adapts a call with one to twelve arguments to a native function that takes and returns objects. A
consuming wrapper gets its own reference to each borrowed object. If a scalar result arrives in a
heap box, the box is released after unboxing.
-/
def emitBoxedCall (dst : UInt32) (sym : @& Symbol) (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  let xs ← d.params.zip args |>.mapM fun (p, a) => do
    let x ← argSlot a
    if a matches .erased then return x
    if p.ty.isScalar then
      let t ← temp
      emitBox t p.ty x
      return t
    if p.borrow && sym.consumesBorrowed then emit1 .inc x
    return x
  let ret := d.resultType
  let res ← if ret.isScalar then temp else pure dst
  emitN .ncall1 args.size #[res] xs; const sym.nativeAddr.toUInt64
  if ret.isScalar then
    emitUnbox dst ret res
    if ret matches .uint64 | .usize | .float | .float32 then emit1 .dec res

def lowerCall (dst : UInt32) (sym : @& Symbol) (fn : @& FunId) (mod : @& Name)
    (args : @& Array Arg) : LowerM Unit := do
  let d := sym.decl
  unless d.params.size == args.size do return ← unsupported
  if sym.native then
    if let some op := sym.primOp? then
      let xs ← externArgs d.params args |>.mapM argSlot
      emitN op 1 #[dst] xs
      return
    if sym.nativeAddr != 0 && args.size ≤ 12 then
      return ← emitBoxedCall dst sym args
    emitSiteCall dst fn mod args
  else
    let f ← getFnIndex d
    if args.size ≤ 8 then
      let xs ← args.mapM argSlot
      emitN .pcall1 args.size #[dst] xs; operand f
    else emit4 .pcall_n dst (← moveToTemps args) args.size.toUInt32 f

abbrev closureFixed : UInt32 := Runtime.closureFixed.toUInt32
def fieldOffset (i : Nat) : UInt32 := (Obj.fieldOffset i).toUInt32

def lowerPap (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  let some sym ← getSymbol fn mod | emitSiteCall dst fn mod args (pap := true)
  let d := sym.decl
  let arity := d.params.size.toUInt32
  let n := args.size.toUInt32
  let argsOffset := 24
  if sym.nativeAddr != 0 then
    emit3 .alloc_closure dst arity n; const sym.nativeAddr.toUInt64
    storeFields dst argsOffset args
  else if sym.native then emitSiteCall dst fn mod args (pap := true)
  else
    -- the runtime stores the arity in 16 bits
    if arity + closureFixed > 0xffff then return ← unsupported
    let f ← getFnIndex d
    emit3 .alloc_closure dst (arity + closureFixed) (n + closureFixed)
    const (cstubAddr (arity + closureFixed))
    emit2 .set_ctx dst (f * 2 + 1)
    storeFields dst (argsOffset + 8 * closureFixed) args

def lowerExpr (dst : UInt32) (ty : @& IRType) (e : @& IR.Expr) : LowerM Unit := do
  match e with
  | .ctor c args =>
    if c.isScalar then emitConst dst (2 * c.cidx.toUInt64 + 1)
    else if hasCtorOp c args then
      let xs ← args.mapM argSlot
      emitN .ctor1 args.size #[dst, c.cidx.toUInt32, c.scalarSize] xs
    else
      emit4 .alloc_ctor dst c.cidx.toUInt32 c.size.toUInt32 c.scalarSize
      storeFields dst (fieldOffset 0) args
  | .reset n x => emit3 .reset dst (← slot x) n.toUInt32
  | .reuse x c update args =>
    let x ← slot x
    let tag := c.cidx.toUInt32 ||| if update then 0x100 else 0
    if hasCtorOp c args then
      let xs ← args.mapM argSlot
      emitN .reuse1 args.size #[dst, x, tag, c.scalarSize] xs
    else
      emit4 .reuse_n dst x tag c.scalarSize; operand c.size.toUInt32
      storeFields dst (fieldOffset 0) args
  | .proj i x | .uproj i x => emit3 .load64 dst (← slot x) (fieldOffset i)
  | .sproj n off x =>
    emitN .load64 (widthIdx ty + 1) #[dst, ← slot x, fieldOffset n + off.toUInt32] #[]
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
      emitN .papply_1 args.size #[dst, f] xs
    else emit4 .apply_n dst f args.size.toUInt32 (← moveToTemps args)
  | .box ty x => emitBox dst ty (← slot x)
  | .unbox x => emitUnbox dst ty (← slot x)
  | .lit v =>
    let (v, isObj) := v.bits ty
    if isObj then emit1 .movk dst; const v; emit1 .inc_ref dst else emitConst dst v
  | .isShared x => emit2 .is_shared dst (← slot x)

/-!
## Function bodies

The body of a declaration comes first in the bytecode. The blocks inside it follow, and each block
is followed by the blocks inside it. The default alternative of a `case`, or else its last
alternative, is lowered first. It follows the tests of the other alternatives and needs no test
itself.
-/

/--
A tail call to the same function jumps to the entry. A direct tail call to another bytecode
function reuses the frame. Other calls need an explicit return.
-/
def lowerTailCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  if fn == (← read).fn then
    return ← moveThen .jmp_mov1 0 args (target 0) (jmp 0)
  let some sym ← getSymbol fn mod
    | emitSiteCall dst fn mod args; emit1 .ret dst
  if sym.native || sym.decl.params.size != args.size then
    lowerCall dst sym fn mod args
    emit1 .ret dst
  else
    let f ← getFnIndex sym.decl
    moveThen .tailcall_mov1 0 args (operand f) (emit1 .tailcall f)

/-- Emits a block through its final case, jump, return or unreachable instruction. -/
partial def lowerBlock (b : @& FnBody) : LowerM Unit := do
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
          return ← lowerBlock b
    lowerExpr dst ty e
    lowerBlock b
  | .jdecl j xs v b =>
    unless j.idx < (← get).jps.size do return ← unsupported
    let firstParam := (← get).numVars * 8
    xs.forM fun x => discard <| declare x.x
    modify fun s => { s with jps := s.jps.set! j.idx (some (firstParam, xs.size)) }
    modify fun s =>
      { s with blocks := s.blocks.push { label := j.idx + 1, numVars := s.numVars, body := v } }
    lowerBlock b
  | .set x i y b => freeTemps; emit3 .store64 (← slot x) (fieldOffset i) (← argSlot y); lowerBlock b
  | .setTag x cidx b => emit2 .set_tag (← slot x) cidx.toUInt32; lowerBlock b
  | .uset x i y b => emit3 .store64 (← slot x) (fieldOffset i) (← slot y); lowerBlock b
  | .sset x i off y ty b =>
    emitN .store64 (widthIdx ty + 1) #[← slot x, fieldOffset i + off.toUInt32, ← slot y] #[]
    lowerBlock b
  | .inc x n c _ b =>
    let x ← slot x
    if n == 1 then emit1 (if c then .inc else .inc_ref) x
    else if n > 1 then emit2 (if c then .inc_n else .inc_ref_n) x n.toUInt32
    lowerBlock b
  | .dec x n c _ b =>
    let x ← slot x
    n.forM fun _ _ => emit1 (if c then .dec else .dec_ref) x
    lowerBlock b
  | .del x b => emit1 .del (← slot x); lowerBlock b
  | .case _ x ty alts =>
    let x ← slot x
    -- the last alternative that can match follows the tests of the others
    let some last := alts.findIdx? Alt.isDefault <|>
        (if alts.isEmpty then none else some (alts.size - 1))
      | emit0 .unreachable
    let op : Op := if ty.isScalar then .br_eq else .br_tag_eq
    let label ← newLabels (last + 1)
    for i in *...last do
      if let .ctor c _ := alts[i]! then emit2 op x c.cidx.toUInt32; target (label + i)
    modify fun s =>
      { s with blocks := (last + 1).fold (init := s.blocks) fun i _ blocks =>
          blocks.push { label := label + i, numVars := s.numVars, body := alts[i]!.body } }
  | .ret (.var x) => emit1 .ret (← slot x)
  | .ret .erased => emit1 .reti 1
  | .jmp j args =>
    let some (some (firstParam, numParams)) := (← get).jps[j.idx]? | unsupported
    unless numParams == args.size do return ← unsupported
    let l := j.idx + 1
    freeTemps
    moveThen .jmp_mov1 firstParam args (target l) (jmp l)
  | .unreachable => emit0 .unreachable

/-!
## Declarations

After the last block, the largest number of slots in use is known. The frame needs these slots and
space for the caller of a function that it calls.
-/

/-- bytecode and constant pool -/
structure Bytecode where
  code : ByteArray
  pool : ByteArray

/--
Translates `d`. The result is `none` if the declaration has no supported body or exceeds the stack
limits.
-/
@[export lean_bc_lower]
def lower (d : Decl) : BaseIO (Option Bytecode) := do
  let .fdecl f xs _ b info := d | return none
  -- `info` does not count the parameters of a declaration from `mkDummyExternDecl`
  let maxVar := xs.foldl (max · ·.x.idx) info.maxVar
  if maxVar > Stack.maxVars then return none
  let lower : LowerM Unit := do
    xs.forM fun x => discard <| declare x.x
    if ← hasMemoryLimit then emit0 .check_memory
    lowerBlock b
    while true do
      let some { label, numVars, body } := (← get).blocks.back? | break
      modify fun s => { s with blocks := s.blocks.pop }
      place label
      leaveScope numVars
      lowerBlock body
  let code ← IO.mkRef (.emptyWithCapacity (32 * maxVar + 64))
  let pool ← IO.mkRef (ByteArray.emptyWithCapacity (2 * maxVar + 64) |>.pushWord 0 |>.pushWord 0)
  let ((), s) ← (lower { fn := f, code, pool }).run {
    slots := Array.replicate (maxVar + 1) noSlot
    labels := Array.replicate (info.maxJp + 2) 0
    jps := Array.replicate (info.maxJp + 1) none }
  let frame := s.maxSlots.toUInt64 * 8 + callerSize.toUInt64
  if s.failed || frame > Stack.maxFrame then return none
  return some { code := ← code.get, pool := setWord (← pool.swap .empty) 0 frame.toUInt32 }

end Lean.Compiler.Bytecode.Lower
