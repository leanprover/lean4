/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.IR.Basic
public import Init.Data.Float
public import Init.System.IO

/-!
# Values in the λRC interpreter

The interpreter can evaluate a constant, a declaration without parameters, directly from its λRC
body or run a declaration as bytecode. Both evaluators assume a 64-bit machine. One word holds
either an unboxed scalar or the runtime representation of a Lean object.

λRC specifies when to acquire and release references. We represent objects by raw bits so that
Lean can compile the interpreter without inserting reference counting operations on the values of
the interpreted program.
-/

public section

namespace Lean.IR

set_option autoImplicit false

/--
Unboxed bits of a scalar. Narrow values occupy the low bits. Floating point values use their IEEE
bit patterns.
-/
structure Scalar where
  bits : UInt64
  deriving Inhabited

/--
the address of a heap object, which is even, or the tagged scalar `2 * v + 1`. A copy leaves the
reference counts unchanged.
-/
structure Obj where
  private mk ::
  private addr : USize
  deriving Inhabited

@[inline] def Obj.bits (o : Obj) : UInt64 := o.addr.toUInt64
@[inline] def Obj.ofBits (v : UInt64) : Obj := ⟨v.toUSize⟩
@[inline] protected def Obj.beq (a b : Obj) : Bool := a.addr == b.addr
/-- equality of the words, which is pointer equality for heap objects -/
instance : BEq Obj := ⟨Obj.beq⟩
@[inline] def Obj.isScalar (o : Obj) : Bool := o.bits &&& 1 == 1

/-- access width in bytes, in the order of the bytecode load and store instructions -/
inductive Width where
  | b8 | b4 | b2 | b1

/-- width of a scalar field in a constructor -/
def IRType.width (ty : IRType) : Width :=
  match ty with
  | .uint8 => .b1
  | .uint16 => .b2
  | .uint32 | .float32 => .b4
  | _ => .b8

/-!
## Memory access

The suffix of a load or store counts bits. A load extends with zeros. A store writes the low bits.
The caller must supply a valid byte address aligned for the access.

The value stack consists of `uint64_t` slots. The runtime declares the fields of an object as
`lean_object *`, and scalar data has other C types. The type `W_` can alias all of them.
-/

@[extern c inline "({ typedef uint64_t __attribute__((may_alias)) W_; *(W_ *)#1; })"]
private opaque ld64 (a : USize) : BaseIO UInt64
@[extern c inline "({ typedef uint32_t __attribute__((may_alias)) W_; (uint64_t)*(W_ *)#1; })"]
private opaque ld32 (a : USize) : BaseIO UInt64
@[extern c inline "({ typedef uint16_t __attribute__((may_alias)) W_; (uint64_t)*(W_ *)#1; })"]
private opaque ld16 (a : USize) : BaseIO UInt64
@[extern c inline "(uint64_t)*(uint8_t *)#1"] private opaque ld8 (a : USize) : BaseIO UInt64
@[extern c inline "({ typedef uint64_t __attribute__((may_alias)) W_; *(W_ *)#1 = #2; \
    lean_box(0); })"]
private opaque st64 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "({ typedef uint32_t __attribute__((may_alias)) W_; *(W_ *)#1 = (uint32_t)#2; \
    lean_box(0); })"]
private opaque st32 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "({ typedef uint16_t __attribute__((may_alias)) W_; *(W_ *)#1 = (uint16_t)#2; \
    lean_box(0); })"]
private opaque st16 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "(*(uint8_t *)#1 = (uint8_t)#2, lean_box(0))"]
private opaque st8 (a : USize) (v : UInt64) : BaseIO Unit

/-- `ld64` for a word that contains an address -/
@[inline] private def ldAddr (a : USize) : BaseIO USize := return (← ld64 a).toUSize
@[inline] private def stAddr (a v : USize) : BaseIO Unit := st64 a v.toUInt64

/-!
## Objects

The operations on objects include reference counting and access to the fields of constructor
objects. After an eight-byte header come the object fields, then the `USize` fields, then the
remaining scalar data. The IR numbers the object and `USize` fields together from zero. For the
remaining data the IR supplies a byte offset from the position of such a number.

Reading an object field borrows a reference. Writing one transfers a reference into the field. The
caller accounts for any reference previously in the field.
-/

namespace Obj

/-- byte offset of 8-byte field `i` (object or `USize`) from the start of a constructor object -/
@[inline] def fieldOffset (i : Nat) : USize := 8 + 8 * i.toUSize
/-- the value of width `w` at the byte offset `off` from the start of `o` -/
@[inline] def load (o : Obj) (w : Width) (off : USize) : BaseIO Scalar :=
  match w with
  | .b8 => return ⟨← ld64 (o.addr + off)⟩ | .b4 => return ⟨← ld32 (o.addr + off)⟩
  | .b2 => return ⟨← ld16 (o.addr + off)⟩ | .b1 => return ⟨← ld8 (o.addr + off)⟩
@[inline] def store (o : Obj) (w : Width) (off : USize) (v : Scalar) : BaseIO Unit :=
  match w with
  | .b8 => st64 (o.addr + off) v.bits | .b4 => st32 (o.addr + off) v.bits
  | .b2 => st16 (o.addr + off) v.bits | .b1 => st8 (o.addr + off) v.bits
@[inline] def setField (o : Obj) (i : Nat) (v : Obj) : BaseIO Unit :=
  st64 (o.addr + fieldOffset i) v.bits

@[extern c inline "(lean_inc_n((lean_object *)#1, #2), lean_box(0))"]
opaque inc (o : Obj) (n : UInt64) : BaseIO Unit
/-- `inc` for a value known to be a heap object -/
@[extern c inline "(lean_inc_ref_n((lean_object *)#1, #2), lean_box(0))"]
opaque incRef (o : Obj) (n : UInt64) : BaseIO Unit
@[extern c inline "(lean_del_object((lean_object *)#1), lean_box(0))"]
opaque del (o : Obj) : BaseIO Unit
@[extern c inline "lean_is_exclusive((lean_object *)#1)"]
opaque isExclusive (o : Obj) : BaseIO Bool
@[extern c inline "(uint64_t)lean_obj_tag((lean_object *)#1)"]
opaque tag (o : Obj) : BaseIO UInt64
@[extern c inline "(lean_ctor_set_tag((lean_object *)#1, (uint8_t)#2), lean_box(0))"]
opaque setTag (o : Obj) (t : UInt64) : BaseIO Unit
/--
Allocates a constructor with reference count 1, `m` uninitialized object fields and `sz` bytes of
scalar data, including the `USize` fields.
-/
@[extern c inline "(size_t)lean_alloc_ctor(#1, #2, #3)"]
opaque allocCtor (tag m sz : UInt64) : BaseIO Obj
/--
Allocates a closure of the C function `fn` with reference count 1, total arity `arity` and `n`
uninitialized fixed arguments, where `n < arity`.
-/
@[extern c inline "(size_t)lean_alloc_closure((void *)#1, #2, #3)"]
opaque allocClosure (fn arity n : UInt64) : BaseIO Obj

/-!
## Boxing

Boxing gives a scalar the representation of a Lean object. The runtime uses heap boxes for
`UInt64`, `USize`, `Float` and `Float32` and tagged values for smaller unsigned integers. The
caller owns a new heap box. Unboxing borrows the box.
-/

@[extern c inline "(size_t)lean_box_uint64(#1)"]
opaque boxUInt64 (v : Scalar) : BaseIO Obj
@[extern c inline "({ double d_; __builtin_memcpy(&d_, &#1, 8); (size_t)lean_box_float(d_); })"]
opaque boxFloat (v : Scalar) : BaseIO Obj
@[extern c inline "({ float f_; uint32_t u_ = (uint32_t)#1; __builtin_memcpy(&f_, &u_, 4); \
    (size_t)lean_box_float32(f_); })"]
opaque boxFloat32 (v : Scalar) : BaseIO Obj
@[extern c inline "({ double d_ = lean_unbox_float((lean_object *)#1); uint64_t v_; \
    __builtin_memcpy(&v_, &d_, 8); v_; })"]
opaque unboxFloat (o : Obj) : BaseIO Scalar
@[extern c inline "({ float f_ = lean_unbox_float32((lean_object *)#1); uint32_t u_; \
    __builtin_memcpy(&u_, &f_, 4); (uint64_t)u_; })"]
opaque unboxFloat32 (o : Obj) : BaseIO Scalar

end Obj

/-- the tagged value for `v`, which must fit in 63 bits -/
@[macro_inline, expose] def Scalar.box (v : Scalar) : Obj := .ofBits ((v.bits <<< 1) ||| 1)
/-- the tagged scalar for an erased value, `lean_box(0)` -/
@[inline] def Obj.erased : Obj := ⟨1⟩

/-!
## Frames on the value stack

Each thread has a value stack separate from the C stack. A frame is a contiguous range of
eight-byte slots for one activation. The first slots hold the arguments in order. Direct
evaluation locates variables by their IR indices. Lowering assigns slots to variables and records
byte offsets from the start of the frame in the bytecode.
-/

/-- a frame, represented by the address of its first slot -/
structure StackFrame where
  private mk ::
  private addr : USize

namespace StackFrame

@[inline] protected def beq (a b : StackFrame) : Bool := a.addr == b.addr
instance : BEq StackFrame := ⟨StackFrame.beq⟩

/-- byte offset for direct evaluation, where variable indices start at one -/
@[inline] def varOffset (x : VarId) : USize := (x.idx.toUSize - 1) * 8
/-- the content of the slot at the byte offset `off` -/
@[inline] def getSlot (f : StackFrame) (off : USize) : BaseIO UInt64 := ld64 (f.addr + off)
@[inline] def setSlot (f : StackFrame) (off : USize) (v : UInt64) : BaseIO Unit :=
  st64 (f.addr + off) v

end StackFrame

namespace Stack

/-!
## Space for calls

The value stack grows towards higher addresses and ends in an inaccessible guard. A caller can
write arguments just past its frame before the next stack check. We bound both the frame and the
argument vector by `maxFrame` bytes. The check of a new frame therefore leaves `headroom` bytes,
enough for twice `maxFrame` plus the guard.
-/

/-- threshold in bytes for the stack check, including the guard -/
abbrev headroom : UInt64 := 0x1000000
/-- maximum size in bytes of one frame and of the arguments of one call -/
abbrev maxFrame : UInt64 := 0x700000
abbrev maxVars : Nat := (maxFrame / 8).toNat

end Stack

/-- Computations that locate the variables of a frame with `StackFrame.varOffset`. -/
abbrev StackFrameM := ReaderT StackFrame BaseIO

@[inline] def getScalar (x : VarId) : StackFrameM Scalar :=
  return ⟨← (← read).getSlot (StackFrame.varOffset x)⟩
@[inline] def setScalar (x : VarId) (v : Scalar) : StackFrameM Unit := do
  (← read).setSlot (StackFrame.varOffset x) v.bits
@[inline] def getObj (x : VarId) : StackFrameM Obj :=
  return .ofBits (← (← read).getSlot (StackFrame.varOffset x))
@[inline] def setObj (x : VarId) (o : Obj) : StackFrameM Unit := do
  (← read).setSlot (StackFrame.varOffset x) o.bits

/-- bytes of scalar data for `Obj.allocCtor`, including the `USize` fields -/
def CtorInfo.scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

@[extern c inline "(size_t)#2"] opaque Obj.ofBorrowed {α : Type} (a : @& α) : Obj

/--
The word for the literal `v : ty`. The flag is true exactly when the word is a heap pointer
borrowed from `v`. Acquire a reference before using such a word as an owned object.
-/
@[inline] def LitVal.bits (ty : @& IRType) (v : @& LitVal) : UInt64 × Bool :=
  match v with
  | .num n =>
    match ty with
    | .float => ((Float.ofNat n).toBits, false)
    | .float32 => ((Float32.ofNat n).toBits.toUInt64, false)
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => (n.toUInt64, false)
    | _ => let o := Obj.ofBorrowed n; (o.bits, o.bits &&& 1 == 0)
  | .str s => ((Obj.ofBorrowed s).bits, true)
  | .byteArray b => ((Obj.ofBorrowed b).bits, true)
  | .float bits => (bits, false)
  | .float32 bits => (bits.toUInt64, false)

end Lean.IR
