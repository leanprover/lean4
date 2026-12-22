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

An instruction is a sequence of 32-bit words: `BytecodeLoop.opWords` words for the op, then one word
per operand, in the order in which `BytecodeLoop.step` reads them. The op words hold the constructor
index of the `Op`, except that the second word of the op `ext` holds the index of its `lean.h`
function. The variable `x_i` lives in the frame slot at byte offset `8 * (i - 1)`, temporaries
follow the variables, and the last `record` bytes of the frame hold the return record of a call. As
an example, `let x_3 : obj := proj[1] x_2; ret x_3` becomes

  load64 16 8 16; ret 16

because the field `1` of an object is at byte offset `8 + 8 * 1`.
-/

namespace Lean.IR.BytecodeLower

open BytecodeLoop (Op Prim opWords)

set_option autoImplicit false

/-- What the interpreter knows about a declaration. An address `0` stands for a missing function. -/
structure Symbol where
  decl : Decl
  /-- the native function that takes and returns boxed values -/
  boxedAddr : USize
  /-- the native function that takes and returns unboxed values -/
  addr : USize
  /-- the op of an `extern` function, see `extOp` -/
  ext : UInt32
  /-- whether the tree interpreter evaluates the function itself -/
  isPrim : Bool
  deriving Inhabited

@[export lean_bc_mk_symbol]
def mkSymbol (decl : Decl) (boxedAddr addr : USize) (ext : UInt32) (isPrim : Bool) : Option Symbol :=
  some { decl, boxedAddr, addr, ext, isPrim }

/-- the C name of the standard `extern` entry of `d` for the C backend -/
@[export lean_bc_extern_c_name]
def externCName? : Decl → Option String
  | .extern _ _ _ ext => match getExternEntryFor ext `c with
    | some (.standard _ fn) => some fn
    | _ => none
  | _ => none

/-- whether a closure of `d` can enter the bytecode of `d`, see `bc_cstub` -/
@[export lean_bc_closure_ok]
def closureOk (d : Decl) : Bool :=
  !d.isExtern && d.params.all fun p => !p.ty.isScalar && !(p.ty matches .struct .. | .union ..)

/-- the symbol `fn` of the module `mod`, if the current interpreter knows it -/
@[extern "lean_bc_symbol"] opaque getSymbol (fn mod : @& Name) : BaseIO (Option Symbol)
/-- the index of the bytecode function of `d`, or `noFn` if there are too many functions -/
@[extern "lean_bc_fn_index"] opaque getFnIndex (d : @& Decl) : BaseIO UInt32
/-- a call site of the helpers `.call` and `.pap`; `args` are slots or `erasedArg` -/
@[extern "lean_bc_site"] opaque newSite (fn mod : @& Name) (args : @& Array UInt32) : BaseIO UInt64
/-- a site of the helper `.load` for the constant `fn` of type `ty` -/
@[extern "lean_bc_const_site"]
opaque newConstSite (fn mod : @& Name) (ty : @& IRType) : BaseIO UInt64
/-- the index of a constant site in the constant tables -/
@[extern "lean_bc_const_index"] opaque constIndex (site : UInt64) : UInt32
/-- a site of the helper `.interp` for the bytecode function `f` -/
@[extern "lean_bc_interp_site"] opaque newInterpSite (f : UInt32) : BaseIO UInt64
/--
The op `ext` of the `lean.h` function `f`, or `0`: the index of `f` in the bits 0 to 21, the bit 29
set, and whether the op has the operand `E` and a result in the bits 30 and 31.
-/
@[extern "lean_bc_ext_op"] opaque extOp (f : @& String) : UInt32
/-- the C function of closures of bytecode functions with `arity` parameters -/
@[extern "lean_bc_cstub_addr"] opaque cstubAddr (arity : UInt32) : UInt64

/-- the functions of the op `helper`, see `bc_helpers` -/
inductive Helper where
  | call | load | pap | interp

@[extern "lean_bc_helper_addr"] opaque Helper.addr (h : Helper) : UInt64

@[extern c inline "(uint32_t)#1"] opaque opNum (op : Op) : UInt32
@[extern c inline "(uint64_t)#2"] opaque objAddr {α : Type} (a : @& α) : UInt64

def noFn : UInt32 := 0xffffffff
def erasedArg : UInt32 := 0xffffffff
def record : UInt32 := BytecodeLoop.record.toUInt32
def maxFrame : UInt32 := BytecodeLoop.maxFrame.toUInt32
/-- the first fixed arguments of a closure of a bytecode function: its index and its context -/
def closureFixed : UInt32 := 3

def boxUSizeOp : UInt32 := extOp "lean_box_usize"
def unboxUSizeOp : UInt32 := extOp "lean_unbox_usize"

/-- the `Prim` of the `lean.h` function `fn`, and its op -/
def prim? : String → Option (Prim × Op)
  | "lean_nat_add" => some (.natAdd, .ext_lean_nat_add)
  | "lean_nat_sub" => some (.natSub, .ext_lean_nat_sub)
  | "lean_nat_dec_eq" => some (.natDecEq, .ext_lean_nat_dec_eq)
  | "lean_nat_dec_lt" => some (.natDecLt, .ext_lean_nat_dec_lt)
  | "lean_nat_dec_le" => some (.natDecLe, .ext_lean_nat_dec_le)
  | "lean_uint32_add" => some (.uint32Add, .ext_lean_uint32_add)
  | "lean_uint32_sub" => some (.uint32Sub, .ext_lean_uint32_sub)
  | "lean_uint32_dec_eq" => some (.uint32DecEq, .ext_lean_uint32_dec_eq)
  | "lean_uint32_dec_lt" => some (.uint32DecLt, .ext_lean_uint32_dec_lt)
  | "lean_uint32_to_nat" => some (.uint32ToNat, .ext_lean_uint32_to_nat)
  | "lean_uint64_dec_eq" => some (.uint64DecEq, .ext_lean_uint64_dec_eq)
  | "lean_uint64_dec_lt" => some (.uint64DecLt, .ext_lean_uint64_dec_lt)
  | "lean_unbox_uint64" => some (.unboxUInt64, .ext_lean_unbox_uint64)
  | "lean_box_uint64" => some (.boxUInt64, .ext_lean_box_uint64)
  | "lean_array_get_size" => some (.arrayGetSize, .ext_lean_array_get_size)
  | "lean_array_get_borrowed" => some (.arrayGetBorrowed, .ext_lean_array_get_borrowed)
  | "lean_array_fget_borrowed" => some (.arrayFGetBorrowed, .ext_lean_array_fget_borrowed)
  | "lean_string_length" => some (.stringLength, .ext_lean_string_length)
  | "lean_nat_mul" => some (.natMul, .ext_lean_nat_mul)
  | "lean_nat_mod" => some (.natMod, .ext_lean_nat_mod)
  | "lean_int_dec_eq" => some (.intDecEq, .ext_lean_int_dec_eq)
  | "lean_uint32_mul" => some (.uint32Mul, .ext_lean_uint32_mul)
  | "lean_uint32_shift_right" => some (.uint32ShiftRight, .ext_lean_uint32_shift_right)
  | "lean_uint32_dec_le" => some (.uint32DecLe, .ext_lean_uint32_dec_le)
  | "lean_uint64_add" => some (.uint64Add, .ext_lean_uint64_add)
  | "lean_uint64_mul" => some (.uint64Mul, .ext_lean_uint64_mul)
  | "lean_uint64_xor" => some (.uint64Xor, .ext_lean_uint64_xor)
  | "lean_uint64_shift_right" => some (.uint64ShiftRight, .ext_lean_uint64_shift_right)
  | "lean_uint64_to_usize" => some (.uint64ToUSize, .ext_lean_uint64_to_usize)
  | "lean_usize_add" => some (.usizeAdd, .ext_lean_usize_add)
  | "lean_usize_sub" => some (.usizeSub, .ext_lean_usize_sub)
  | "lean_usize_land" => some (.usizeLAnd, .ext_lean_usize_land)
  | "lean_usize_dec_lt" => some (.usizeDecLt, .ext_lean_usize_dec_lt)
  | "lean_usize_of_nat" => some (.usizeOfNat, .ext_lean_usize_of_nat)
  | "lean_array_uget_borrowed" => some (.arrayUGetBorrowed, .ext_lean_array_uget_borrowed)
  | "lean_array_uset" => some (.arrayUSet, .ext_lean_array_uset)
  | "lean_array_set" => some (.arraySet, .ext_lean_array_set)
  | "lean_array_swap" => some (.arraySwap, .ext_lean_array_swap)
  | _ => none

/-- the op number of `link`, see `bc_rt` -/
@[export lean_bc_link_op] def linkOp (_ : Unit) : UInt32 := opNum .link

abbrev Label := Nat

/-- an instruction at word `instr` whose last operand is the word offset of `label` -/
structure Jump where
  instr : Nat
  last : Nat
  label : Label

structure State where
  words : Array UInt32 := .emptyWithCapacity 256
  consts : Array UInt64 := .emptyWithCapacity 32
  jumps : Array Jump := .emptyWithCapacity 16
  /-- the word at which each label is placed -/
  labels : Array Nat := .emptyWithCapacity 16
  /-- the placed labels, in the order of their words -/
  placed : Array Label := .emptyWithCapacity 16
  /-- the label and the parameters of each join point in scope -/
  jps : Array (Option (Label × Array Param))
  temps : UInt32 := 0
  maxTemps : UInt32 := 0
  /-- whether the declaration has no bytecode -/
  failed : Bool := false

structure Context where
  self : FunId
  numVars : UInt32

abbrev LowerM := ReaderT Context (StateRefT State BaseIO)

/-- marks the declaration as one without bytecode -/
def unsupported {α : Type} [Inhabited α] : LowerM α := do
  modify fun s => { s with failed := true }
  return default

/-! Emission of instructions -/

/-- the `opWords` words of the op `op` -/
@[inline] def pushOp (ws : Array UInt32) (op : UInt32) : Array UInt32 := (ws.push op).push op

@[inline] def modifyWords (f : Array UInt32 → Array UInt32) : LowerM Unit :=
  modify fun s => { s with words := f s.words }

def emit0 (op : Op) : LowerM Unit :=
  modifyWords fun ws => pushOp ws (opNum op)
def emit1 (op : Op) (a : UInt32) : LowerM Unit :=
  modifyWords fun ws => (pushOp ws (opNum op)).push a
def emit2 (op : Op) (a b : UInt32) : LowerM Unit :=
  modifyWords fun ws => ((pushOp ws (opNum op)).push a).push b
def emit3 (op : Op) (a b c : UInt32) : LowerM Unit :=
  modifyWords fun ws => (((pushOp ws (opNum op)).push a).push b).push c
def emit4 (op : Op) (a b c d : UInt32) : LowerM Unit :=
  modifyWords fun ws => ((((pushOp ws (opNum op)).push a).push b).push c).push d
/-- the op `opn` of the consecutive ops `op1`, `op2`, … -/
def emitN (op1 : Op) (n : Nat) : LowerM Unit :=
  modifyWords fun ws => pushOp ws (opNum op1 + n.toUInt32 - 1)
def emitExt (op : UInt32) : LowerM Unit :=
  modifyWords fun ws => (ws.push (opNum .ext)).push (op &&& 0x3fffff)

/-! Further operands of the last instruction -/

def word (v : UInt32) : LowerM Unit := modifyWords (·.push v)
def wordsOf (vs : Array UInt32) : LowerM Unit := modifyWords (· ++ vs)
/--
The byte offset `off` after the end of the frame of the current instruction, which holds the
variables, the temporaries in use and the return record.
-/
def frameEnd (off : UInt32 := 0) : LowerM Unit := do
  let n := (← read).numVars
  modify fun s => { s with words := s.words.push ((n + s.temps) * 8 + record + off) }
def const (v : UInt64) : LowerM Unit :=
  modify fun s =>
    { s with words := s.words.push s.consts.size.toUInt32, consts := s.consts.push v }
/-- the branch target `l` of the instruction with `n` operands before it -/
def target (n : Nat) (l : Label) : LowerM Unit :=
  modify fun s =>
    let last := s.words.size
    { s with jumps := s.jumps.push ⟨last - n - opWords.toNat, last, l⟩, words := s.words.push 0 }

/-! Labels -/

def newLabel : LowerM Label :=
  modifyGet fun s => (s.labels.size, { s with labels := s.labels.push 0xffffffff })

/-- moves the labels at the word `old` to the word `new` -/
partial def moveLabels (placed : Array Label) (labels : Array Nat) (i old new : Nat) : Array Nat :=
  if i == 0 then labels else
    let l := placed[i - 1]!
    if labels[l]! == old then moveLabels placed (labels.set! l new) (i - 1) old new else labels

/-- removes the `jmp`s to the next instruction at the end of the code -/
partial def dropJumps (s : State) : State :=
  match s.jumps.back? with
  | some j =>
    let size := s.words.size
    if j.instr + opWords.toNat + 1 == size && s.labels[j.label]! == size then
      dropJumps { s with
        words := s.words.shrink j.instr
        jumps := s.jumps.pop
        labels := moveLabels s.placed s.labels s.placed.size size j.instr }
    else s
  | none => s

def place (l : Label) : LowerM Unit :=
  modify fun s =>
    dropJumps { s with labels := s.labels.set! l s.words.size, placed := s.placed.push l }

def jmp (l : Label) : LowerM Unit := do emit0 .jmp; target 0 l

/-! Slots and moves -/

@[inline] def slot (x : VarId) : UInt32 := (x.idx.toUInt32 - 1) * 8

def temp : LowerM UInt32 := do
  let n := (← read).numVars
  modifyGet fun s =>
    let t := s.temps + 1
    ((n + s.temps) * 8, { s with temps := t, maxTemps := max s.maxTemps t })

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
  modifyWords fun ws => args.foldl (init := ws) fun
    | ws, .var x => ws.push (slot x)
    | ws, .erased => ws

/--
The parallel move `dsts[i] := args[i]`, then `finish`. Up to eight moves become one instruction, the
op `opMov1` for one move and the following ops for more; `finish n` emits its last operand after the
`n` operands before it. Without such an instruction, `opPlain` runs after the moves.
-/
@[inline] def moveThen (opMov1 opPlain : Op) (dsts : Array UInt32) (args : Array Arg)
    (finish : Nat → LowerM Unit) : LowerM Unit := do
  if args.size ≤ 8 then
    let mut to := #[]
    let mut src := #[]
    for h : i in *...args.size do
      let x ← argSlot args[i]
      let d := dsts[i]!
      if x != d then
        to := to.push d
        src := src.push x
    if to.isEmpty then emit0 opPlain; finish 0
    else emitN opMov1 to.size; wordsOf to; wordsOf src; finish (2 * to.size)
  else
    parallelMove
    emit0 opPlain; finish 0
where
  parallelMove : LowerM Unit := do
    let conflict ← args.size.anyM fun i h => do
      let .var x := args[i] | return false
      let x := slot x
      return x != dsts[i]! && dsts.contains x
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

/-! Expressions -/

def emitConst (dst : UInt32) (v : UInt64) : LowerM Unit :=
  if v ≤ 0x7fffffff then emit2 .movi dst v.toUInt32
  else do emit1 .movk dst; const v

/-- the object `a` of the declaration, which lives as long as its bytecode -/
def emitObj {α : Type} (dst : UInt32) (a : α) : LowerM Unit := do
  let v := objAddr a
  if v &&& 1 == 1 then emitConst dst v
  else emit1 .movk dst; const v; emit1 .inc_ref dst

/-- the byte offset of the field `i` of a constructor object -/
@[inline] def fieldOffset (i : Nat) : UInt32 := 8 + 8 * i.toUInt32
/-- the byte offset of the fixed argument `i` of a closure -/
@[inline] def closureOffset (i : UInt32) : UInt32 := 24 + 8 * i

def scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

/-- whether values of the type are passed in integer registers -/
def isIntClass : IRType → LowerM Bool
  | .float | .float32 => return false
  | .struct .. | .union .. => unsupported
  | _ => return true

def loadOp : IRType → LowerM Op
  | .float | .uint64 | .usize => return .load64
  | .float32 | .uint32 => return .load32
  | .uint16 => return .load16
  | .uint8 => return .load8
  | _ => unsupported

def storeOp : IRType → LowerM Op
  | .float | .uint64 | .usize => return .store64
  | .float32 | .uint32 => return .store32
  | .uint16 => return .store16
  | .uint8 => return .store8
  | _ => unsupported

def allocCtor (dst : UInt32) (c : @& CtorInfo) : LowerM Unit :=
  emit4 .alloc_ctor dst c.cidx.toUInt32 c.size.toUInt32 (scalarSize c)

def storeFields (dst : UInt32) (args : @& Array Arg) : LowerM Unit := do
  for h : i in *...args.size do emit3 .store64 dst (fieldOffset i) (← argSlot args[i])

/-- whether the op family `ctorn` or `reusen` covers `c` -/
def hasCtorOp (c : @& CtorInfo) (args : @& Array Arg) : Bool :=
  1 ≤ args.size && args.size ≤ 8 && args.size == c.size

def emitHelper (dst : UInt32) (h : Helper) (site : UInt64) : LowerM Unit := do
  emit1 .helper dst; frameEnd; const site; const h.addr

/-- `dst := h args`, evaluated by the tree interpreter -/
def emitSiteCall (dst : UInt32) (h : Helper) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) :
    LowerM Unit := do
  let args ← args.mapM fun
    | .var x => return slot x
    | .erased => return erasedArg
  emitHelper dst h (← newSite fn mod args)

/-- `dst := op args` for the op `ext` of a `lean.h` function -/
def emitExtCall (dst : UInt32) (op : UInt32) (args : @& Array Arg) : LowerM Unit := do
  emitExt op
  if op >>> 31 != 0 then word dst
  if (op >>> 30) &&& 1 != 0 then frameEnd
  slotsOf args

/-- `dst := p args` -/
def emitPrim (dst : UInt32) (p : @& Prim × Op) (args : @& Array Arg) : LowerM Unit := do
  emit1 p.2 dst; slotsOf args

/-- the `Prim` of an `extern` declaration whose `lean.h` function takes `n` arguments -/
def declPrim? (d : Decl) (n : Nat) : Option (Prim × Op) := do
  let p ← prim? (← externCName? d)
  if p.1.arity == n then some p else none

/-- `dst := addr args` for a native function of integer-class parameters -/
def emitNativeCall (dst : UInt32) (addr : USize) (ret : @& IRType) (args : @& Array Arg) :
    LowerM Unit := do
  let variant := match ret with
    | .uint32 => 1 | .uint16 => 2 | .uint8 => 3 | _ => 0
  emitN .ncall0_u64 (4 * args.size + variant + 1); word dst; frameEnd; slotsOf args
  const addr.toUInt64

def symbol (fn : @& FunId) (mod : @& Name) : LowerM Symbol := do
  let some sym ← getSymbol fn mod | unsupported
  return sym

def fnIndex (d : Decl) : LowerM UInt32 := do
  let i ← getFnIndex d
  if i == noFn then unsupported else return i

/-- the arguments of the parameters that native code takes -/
@[inline] def nativeArgs (ps : Array Param) (args : Array Arg) (skip : IRType → Bool) :
    Array Arg := Id.run do
  unless ps.any (skip ·.ty) do return args
  let mut xs := #[]
  for h : i in *...ps.size do
    unless skip ps[i].ty do xs := xs.push args[i]!
  return xs

def lowerCall (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) : LowerM Unit := do
  let sym ← symbol fn mod
  let d := sym.decl
  let ps := d.params
  unless ps.size == args.size do unsupported
  if d.isExtern || sym.boxedAddr != 0 then
    let xs := nativeArgs ps args fun ty => ty.isVoid || d.isExtern && ty.isErased
    if let some p := declPrim? d xs.size then
      return ← emitPrim dst p (← withTemps xs)
    if sym.ext != 0 then
      return ← emitExtCall dst sym.ext (← withTemps xs)
    if sym.addr != 0 && xs.size ≤ 12 then
      if (← isIntClass d.resultType) && (← ps.allM (isIntClass ·.ty)) then
        return ← emitNativeCall dst sym.addr d.resultType (← withTemps xs)
    if sym.isPrim then unsupported
    emitSiteCall dst .call fn mod args
  else
    let f ← fnIndex d
    if 1 ≤ args.size && args.size ≤ 8 then
      let xs ← withTemps args
      emitN .pcall1 args.size; word dst; frameEnd; slotsOf xs; word f
    else
      for h : i in *...args.size do
        match args[i] with
        | .var x => let x := slot x; emit0 .mov; frameEnd (8 * i.toUInt32); word x
        | .erased => emit0 .movi; frameEnd (8 * i.toUInt32); word 1
      emit1 .call dst; frameEnd; word f

def lowerPap (dst : UInt32) (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) : LowerM Unit := do
  let sym ← symbol fn mod
  let d := sym.decl
  let arity := d.params.size.toUInt32
  let n := args.size.toUInt32
  let storeArgs (fixed : UInt32) : LowerM Unit := do
    for h : i in *...args.size do
      emit3 .store64 dst (closureOffset (i.toUInt32 + fixed)) (← argSlot args[i])
  if sym.boxedAddr != 0 then
    emit3 .alloc_closure dst arity n; const sym.boxedAddr.toUInt64
    storeArgs 0
  else if !closureOk d then
    emitSiteCall dst .pap fn mod args
  else
    let f ← fnIndex d
    emit3 .alloc_closure dst (arity + closureFixed) (n + closureFixed)
    const (cstubAddr (arity + closureFixed))
    let t ← temp
    emit1 .movk t; const (f.toUInt64 * 2 + 1)
    emit3 .store64 dst (closureOffset 0) t
    emit1 .set_ctx dst
    storeArgs closureFixed

def lowerLit (dst : UInt32) (ty : IRType) : LitVal → LowerM Unit
  | .num n =>
    match ty with
    | .float => emitConst dst (Float.ofNat n).toBits
    | .float32 => emitConst dst (Float32.ofNat n).toBits.toUInt64
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => emitConst dst n.toUInt64
    | .object | .tagged | .tobject => emitObj dst n
    | _ => unsupported
  | .str s => emitObj dst s
  | .byteArray b => emitObj dst b

def lowerExpr (dst : UInt32) (ty : @& IRType) (e : @& Expr) : LowerM Unit := do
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
      let alloc ← newLabel
      let done ← newLabel
      emit1 .br_scalar x; target 1 alloc
      if update then emit2 .set_tag x c.cidx.toUInt32
      emit2 .mov dst x
      jmp done
      place alloc
      allocCtor dst c
      place done
      storeFields dst args
  | .proj i x | .uproj i x => emit3 .load64 dst (slot x) (fieldOffset i)
  | .sproj n off x => emit3 (← loadOp ty) dst (slot x) (fieldOffset n + off.toUInt32)
  | .fap fn args mod =>
    if args.isEmpty then
      let site ← newConstSite fn mod ty
      emit2 .ldconst dst (constIndex site); frameEnd; const site; const Helper.load.addr
    else lowerCall dst fn mod args
  | .pap fn args mod => lowerPap dst fn mod args
  | .ap f args =>
    let f := slot f
    if args.isEmpty then unsupported
    if args.size ≤ 4 then
      let xs ← withTemps args
      emitN .papply_1 args.size; word dst; word f; frameEnd; slotsOf xs
    else
      let ts ← args.mapM fun _ => temp
      for h : i in *...args.size do moveArg ts[i]! args[i]
      emit4 .apply_n dst f args.size.toUInt32 ts[0]!; frameEnd
  | .box ty x =>
    match ty with
    | .uint8 | .uint16 | .uint32 => emit2 .box dst (slot x)
    | .uint64 => emitPrim dst (.boxUInt64, .ext_lean_box_uint64) #[.var x]
    | .usize => emitExtCall dst boxUSizeOp #[.var x]
    | .float => emit2 .box_float dst (slot x)
    | .float32 => emit2 .box_float32 dst (slot x)
    | .struct .. | .union .. => unsupported
    | _ => if dst != slot x then emit2 .mov dst (slot x)
  | .unbox x =>
    match ty with
    | .uint8 | .uint16 | .uint32 => emit2 .unbox dst (slot x)
    | .uint64 => emitPrim dst (.unboxUInt64, .ext_lean_unbox_uint64) #[.var x]
    | .usize => emitExtCall dst unboxUSizeOp #[.var x]
    | .float => emit2 .unbox_float dst (slot x)
    | .float32 => emit2 .unbox_float32 dst (slot x)
    | _ => unsupported
  | .lit v => lowerLit dst ty v
  | .isShared x => emit2 .is_shared dst (slot x)

/-! Function bodies -/

/-- the index of the bytecode function that a tail call of `fn` with `n` arguments enters, if any -/
def tailCallee (fn : @& FunId) (mod : @& Name) (n : Nat) : LowerM (Option UInt32) := do
  let sym ← symbol fn mod
  if sym.decl.isExtern || sym.boxedAddr != 0 || sym.decl.params.size != n then return none
  return some (← fnIndex sym.decl)

/-- whether `b` returns `x` -/
def returns (b : @& FnBody) (x : VarId) : Bool :=
  match b with
  | .ret (.var y) => x == y
  | _ => false

/-- lowers `fn args` in tail position, if it is a call of bytecode -/
def lowerTailCall (fn : @& FunId) (mod : @& Name) (args : @& Array Arg) : LowerM Bool := do
  let params := (Array.range args.size).map (8 * ·.toUInt32)
  if fn == (← read).self then
    -- the label `0` is the entry of the function
    moveThen .jmp_mov1 .jmp params args (target · 0)
    return true
  let some f ← tailCallee fn mod args.size | return false
  moveThen .tailcall_mov1 .tailcall params args fun _ => word f
  return true

partial def lowerBody (b : @& FnBody) : LowerM Unit := do
  modify fun s => { s with temps := 0 }
  match b with
  | .vdecl x ty e b =>
    if let .fap fn args mod := e then
      if !args.isEmpty && returns b x then
        if ← lowerTailCall fn mod args then return
    if let .proj i y := e then
      if let .inc z 1 _ _ b := b then
        if z == x then
          emit3 .proj_inc (slot x) (slot y) (fieldOffset i)
          return ← lowerBody b
    if ty matches .struct .. | .union .. then unsupported
    lowerExpr (slot x) ty e
    lowerBody b
  | .jdecl j xs v b =>
    let l ← newLabel
    modify fun s => { s with jps := s.jps.set! j.idx (some (l, xs)) }
    lowerBody b
    place l
    lowerBody v
  | .set x i y b => emit3 .store64 (slot x) (fieldOffset i) (← argSlot y); lowerBody b
  | .setTag x cidx b => emit2 .set_tag (slot x) cidx.toUInt32; lowerBody b
  | .uset x i y b => emit3 .store64 (slot x) (fieldOffset i) (slot y); lowerBody b
  | .sset x i off y ty b =>
    emit3 (← storeOp ty) (slot x) (fieldOffset i + off.toUInt32) (slot y)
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
    let tested := alts.extract 0 last
    let labels ← tested.mapM fun alt => do
      let l ← newLabel
      if let .ctor c _ := alt then emit2 op x c.cidx.toUInt32; target 2 l
      return l
    lowerBody alts[last]!.body
    for h : i in *...tested.size do
      place labels[i]!
      lowerBody tested[i].body
  | .ret (.var x) => emit1 .ret (slot x)
  | .ret .erased => emit1 .reti 1
  | .jmp j args =>
    let some (some (l, ps)) := (← get).jps[j.idx]? | unsupported
    moveThen .jmp_mov1 .jmp (ps.map (slot ·.x)) args (target · l)
  | .unreachable => emit0 .unreachable

/-! Functions -/

/-- the bytecode of a function -/
structure Code where
  words : Array UInt32
  /-- the constant pool -/
  consts : Array UInt64
  /-- whether the words are the lowered body, or a call of the tree interpreter -/
  supported : Bool

/-- the code in `s` with the offsets of labels filled in -/
def State.finish (s : State) (supported : Bool) : Code := Id.run do
  let mut words := s.words
  for j in s.jumps do words := words.set! j.last (s.labels[j.label]!.toUInt32 - j.instr.toUInt32)
  return { words, consts := s.consts, supported }

def lowerDecl (d : @& Decl) : BaseIO (Option Code) := do
  let .fdecl f xs _ b info := d | return none
  let numVars := info.maxVar.toUInt32
  let lower : LowerM Unit := do
    for h : i in *...xs.size do
      unless xs[i].x.idx == i + 1 do unsupported
      discard <| isIntClass xs[i].ty
    place (← newLabel)
    lowerBody b
  let ((), s) ← (lower { self := f, numVars }).run { jps := Array.replicate (info.maxJp + 1) none }
  if s.failed || (numVars + s.maxTemps) * 8 + record > maxFrame then return none
  return some (s.finish true)

/-- a call of the bytecode function `f` with `n` parameters in the tree interpreter -/
def interpCode (f : UInt32) (n : Nat) : BaseIO Code := do
  let site ← newInterpSite f
  let lower : LowerM Unit := do emitHelper 0 .interp site; emit1 .ret 0
  let ((), s) ← (lower { self := .anonymous, numVars := (max n 1).toUInt32 }).run { jps := #[] }
  return s.finish false

/-- the code of the bytecode function `f` with the declaration `d` -/
@[export lean_bc_lower]
def lower (f : UInt32) (d : Decl) : BaseIO Code := do
  let some code ← lowerDecl d | interpCode f d.params.size
  return code

end Lean.IR.BytecodeLower
