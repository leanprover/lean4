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
# Values and stack frames of the interpreter

The interpreter executes λRC code. This module defines how it represents the values of the executed
code, and the stack frames that contain the variables. Bytecode uses these definitions
(`Lean.Compiler.Bytecode`), and so does the evaluation of constants without bytecode
(`Lean.Compiler.IR.EvalConst`).

A variable of the executed code contains either a scalar, such as a `UInt8`, or an object. Both fit
in 64 bits, because the interpreter runs only on 64-bit machines. `Scalar` and `Obj` are Lean
structures with these bits as their only field. In particular, an `Obj` is a number for the compiler
of the interpreter. The compiler therefore inserts no reference counting for it. The interpreter
itself changes the reference counts, as the executed λRC code requires.
-/

public section

namespace Lean.IR

set_option autoImplicit false

/--
The bits of a scalar. A scalar with fewer than 64 bits is in the low bits, and all other bits are 0.
Boxing and comparisons rely on these zeros. A floating point number has its IEEE representation.
-/
structure Scalar where
  bits : UInt64
  deriving Inhabited

/--
An object of the executed code. This is either the address of a heap object or a *tagged scalar*,
the number `2 * v + 1` for a scalar `v`. An address is always even.
-/
structure Obj where
  private mk ::
  private addr : USize
  deriving Inhabited

@[inline] def Obj.bits (o : Obj) : UInt64 := o.addr.toUInt64
@[inline] def Obj.ofBits (v : UInt64) : Obj := ⟨v.toUSize⟩
@[inline] protected def Obj.beq (a b : Obj) : Bool := a.addr == b.addr
/-- Two heap objects are equal if they have the same address. -/
instance : BEq Obj := ⟨Obj.beq⟩
@[inline] def Obj.isScalar (o : Obj) : Bool := o.bits &&& 1 == 1

/-- The size of a value in memory. -/
inductive Width where
  | bits64 | bits32 | bits16 | bits8

/-- The size of a field with a scalar type in a constructor object. -/
def IRType.width (ty : IRType) : Width :=
  match ty with
  | .uint8 => .bits8
  | .uint16 => .bits16
  | .uint32 | .float32 => .bits32
  | _ => .bits64

/-!
## Memory access

`ld16 a` reads 16 bits at the address `a` and fills the other bits of the result with zeros. `st16 a
v` writes the low 16 bits of `v`. The other functions do the same for other sizes.

C++ declares stack slots as `uint64_t`, and `lean.h` declares fields of objects as `lean_object *`.
In C, a pointer to a character type, such as `uint8_t *`, can access both. A pointer to a larger
type can do so only if the type has the attribute `may_alias`.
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

@[inline] private def ldAddr (a : USize) : BaseIO USize := return (← ld64 a).toUSize
@[inline] private def stAddr (a v : USize) : BaseIO Unit := st64 a v.toUInt64

/-!
## Objects

The operations on objects have the same meaning as the λRC instructions that they implement. To
access a field, we need to know the layout of a constructor object. For example, this is an object
with two object fields, one `USize` field and one `UInt8` field:
```
byte     0        8        16       24       32
content  header   field 0  field 1  field 2  UInt8
```
The λRC instruction `proj` refers to an object field by its number. `uproj` does the same for a
`USize` field, and the numbers continue after the object fields. `sproj` refers to other data by a
byte offset from the end of the numbered fields, here from byte 32.

A load does not acquire a reference to the object that it reads from the field. A store consumes a
reference to the object that it writes, and it does not release the old content of the field.
-/

namespace Obj

/--
The number of bytes from the start of a constructor object to the object field or `USize` field with
the number `i`.
-/
@[inline] def fieldOffset (i : USize) : USize := 8 + 8 * i
/-- Reads a value of width `w` that begins `off` bytes after the start of the object `o`. -/
@[inline] def load (o : Obj) (w : Width) (off : USize) : BaseIO Scalar :=
  match w with
  | .bits64 => return ⟨← ld64 (o.addr + off)⟩ | .bits32 => return ⟨← ld32 (o.addr + off)⟩
  | .bits16 => return ⟨← ld16 (o.addr + off)⟩ | .bits8 => return ⟨← ld8 (o.addr + off)⟩
/--
Writes a value of width `w` to the place that begins `off` bytes after the start of the object `o`.
-/
@[inline] def store (o : Obj) (w : Width) (off : USize) (v : Scalar) : BaseIO Unit :=
  match w with
  | .bits64 => st64 (o.addr + off) v.bits | .bits32 => st32 (o.addr + off) v.bits
  | .bits16 => st16 (o.addr + off) v.bits | .bits8 => st8 (o.addr + off) v.bits
@[inline] def setField (o : Obj) (i : USize) (v : Obj) : BaseIO Unit :=
  st64 (o.addr + fieldOffset i) v.bits

@[extern c inline "(lean_inc_n((lean_object *)#1, #2), lean_box(0))"]
opaque inc (o : Obj) (n : UInt64) : BaseIO Unit
/-- The same as `inc` for an object that is known to be a heap object. -/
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
Allocates a constructor object with `m` object fields and `sz` bytes of other data. The fields have
no values yet.
-/
@[extern c inline "(size_t)lean_alloc_ctor(#1, #2, #3)"]
opaque allocCtor (tag m sz : UInt64) : BaseIO Obj
/--
Allocates a closure of the C function at address `fn` with `n` captured arguments. The captured
arguments have no values yet.
-/
@[extern c inline "(size_t)lean_alloc_closure((void *)#1, #2, #3)"]
opaque allocClosure (fn arity n : UInt64) : BaseIO Obj

/-!
## Boxing

*Boxing* converts a scalar to an object. The object is a tagged scalar if the type of the scalar has
at most 32 bits and is not `Float32`. Otherwise it is a new heap object. *Unboxing* is the inverse,
and it borrows the object.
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

/-- The tagged scalar for `v`. -/
@[macro_inline, expose] def Scalar.box (v : Scalar) : Obj := .ofBits ((v.bits <<< 1) ||| 1)
/-- The tagged scalar 0, which represents every erased value. -/
@[inline] def Obj.erased : Obj := ⟨1⟩

/-!
## Stack frames

A *stack frame* contains the variables of one call. It is an array of 64-bit words, the *stack
slots*. The first stack slots contain the arguments of the call. The stack frames of a thread are in
one block of memory, the *value stack*, which is separate from the C stack.
-/

/-- A stack frame, given by the address of its first stack slot. -/
structure StackFrame where
  private mk ::
  private addr : USize

namespace StackFrame

@[inline] protected def beq (a b : StackFrame) : Bool := a.addr == b.addr
instance : BEq StackFrame := ⟨StackFrame.beq⟩

/--
The index of the stack slot for the variable `x` during the evaluation without bytecode. Variables
are numbered from 1, and stack slots from 0. Bytecode does not use this function, because lowering
chooses the stack slots.
-/
@[inline] def varSlot (x : VarId) : USize := x.idx.toUSize - 1
/-- The content of the stack slot with the index `i`. -/
@[inline] def getSlot (f : StackFrame) (i : USize) : BaseIO UInt64 := ld64 (f.addr + 8 * i)
@[inline] def setSlot (f : StackFrame) (i : USize) (v : UInt64) : BaseIO Unit :=
  st64 (f.addr + 8 * i) v

end StackFrame

namespace Stack

/-!
## Stack overflow

The value stack grows towards higher addresses. Its last part is inaccessible and is called the
*guard*. At the start of a call, the interpreter checks that more than `headroom` bytes follow the
start of the new stack frame. The check covers everything that the function writes before the next
check:
* its own stack frame, which has at most `maxFrame` bytes,
* the arguments of its next call, which it writes directly after its stack frame. They also have at
  most `maxFrame` bytes.

`headroom` is therefore more than `2 * maxFrame` plus the size of the guard.

A tail call needs no check. The stack frame of the new function starts at the same address as the
one of the old function, and it also has at most `maxFrame` bytes.
-/

/--
More than this number of bytes, including the guard, must follow the start of a new stack frame.
-/
abbrev headroom : UInt64 := 0x1000000
/-- The maximum size of a stack frame in bytes. -/
abbrev maxFrame : UInt64 := 0x700000
abbrev maxVars : Nat := (maxFrame / 8).toNat

end Stack

/--
Computations that access the variables of a stack frame. The variable `x` is in the stack slot
`StackFrame.varSlot x`.
-/
abbrev StackFrameM := ReaderT StackFrame BaseIO

@[inline] def getScalar (x : VarId) : StackFrameM Scalar :=
  return ⟨← (← read).getSlot (StackFrame.varSlot x)⟩
@[inline] def setScalar (x : VarId) (v : Scalar) : StackFrameM Unit := do
  (← read).setSlot (StackFrame.varSlot x) v.bits
@[inline] def getObj (x : VarId) : StackFrameM Obj :=
  return .ofBits (← (← read).getSlot (StackFrame.varSlot x))
@[inline] def setObj (x : VarId) (o : Obj) : StackFrameM Unit := do
  (← read).setSlot (StackFrame.varSlot x) o.bits

/-- The number of bytes after the object fields of a constructor object. -/
def CtorInfo.scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

/-- The object `a` of the interpreter itself as an object of the executed code. -/
@[extern c inline "(size_t)#2"] opaque Obj.ofBorrowed {α : Type} (a : @& α) : Obj

/--
The bits of the literal `v` of type `ty`, and whether they are the address of a heap object. The
literal `v` owns this heap object, so the caller must acquire a reference to it.
-/
@[inline] def LitVal.bits (ty : @& IRType) (v : @& LitVal) : UInt64 × Bool :=
  match v with
  | .num n =>
    match ty with
    | .float => ((Float.ofNat n).toBits, false)
    | .float32 => ((Float32.ofNat n).toBits.toUInt64, false)
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => (n.toUInt64, false)
    | _ => let o := Obj.ofBorrowed n; (o.bits, !o.isScalar)
  | .str s => ((Obj.ofBorrowed s).bits, true)
  | .byteArray b => ((Obj.ofBorrowed b).bits, true)
  | .float bits => (bits, false)
  | .float32 bits => (bits.toUInt64, false)

end Lean.IR
