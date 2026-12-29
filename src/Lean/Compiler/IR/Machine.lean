/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import Init.Data.Float
public import Init.System.IO

/-!
The machine that runs λRC IR: a stack with the variables of the current function, and a heap of Lean
objects. The interpreters of IR and of bytecode run on this machine. Each of them adds its own
control.

As an example, `let x_3 : obj := proj[1] x_2; inc x_3` is

  setObj x_3 (.ofBits (← (← getObj x_2).load .b8 16).bits)
  (← getObj x_3).inc 1
-/

namespace Lean.IR

set_option autoImplicit false

/-- an unboxed value, zero-extended to 64 bits -/
structure Scalar where
  bits : UInt64
  deriving Inhabited

/-- a reference to an object, or a boxed scalar -/
structure Obj where
  addr : USize
  deriving Inhabited

/-- the content of a slot or a field that holds `o` -/
@[inline] def Obj.bits (o : Obj) : UInt64 := o.addr.toUInt64
@[inline] def Obj.ofBits (v : UInt64) : Obj := ⟨v.toUSize⟩

/-- the width of a scalar in bytes -/
inductive Width where
  | b8 | b4 | b2 | b1

/-- the width of a field of type `ty` -/
def IRType.width (ty : IRType) : Width :=
  match ty with
  | .uint8 => .b1
  | .uint16 => .b2
  | .uint32 | .float32 => .b4
  | _ => .b8

/-! The memory in C. An address is a `USize`, and the content is a `UInt64`. -/

@[extern c inline "*(uint64_t *)(#1)"] opaque ld64 (a : USize) : BaseIO UInt64
@[extern c inline "(uint64_t)*(uint32_t *)(#1)"] opaque ld32 (a : USize) : BaseIO UInt64
@[extern c inline "(uint64_t)*(uint16_t *)(#1)"] opaque ld16 (a : USize) : BaseIO UInt64
@[extern c inline "(uint64_t)*(uint8_t *)(#1)"] opaque ld8 (a : USize) : BaseIO UInt64
@[extern c inline "(*(uint64_t *)(#1) = #2, lean_box(0))"]
opaque st64 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "(*(uint32_t *)(#1) = (uint32_t)#2, lean_box(0))"]
opaque st32 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "(*(uint16_t *)(#1) = (uint16_t)#2, lean_box(0))"]
opaque st16 (a : USize) (v : UInt64) : BaseIO Unit
@[extern c inline "(*(uint8_t *)(#1) = (uint8_t)#2, lean_box(0))"]
opaque st8 (a : USize) (v : UInt64) : BaseIO Unit

/-! The heap -/

namespace Obj

/-- the byte offset of the field `i` of a constructor object -/
@[inline] def fieldOffset (i : Nat) : UInt32 := 8 + 8 * i.toUInt32
/-- the scalar of width `w` at the byte offset `off` of `o` -/
@[inline] def load (o : Obj) (w : Width) (off : USize) : BaseIO Scalar :=
  match w with
  | .b8 => return ⟨← ld64 (o.addr + off)⟩ | .b4 => return ⟨← ld32 (o.addr + off)⟩
  | .b2 => return ⟨← ld16 (o.addr + off)⟩ | .b1 => return ⟨← ld8 (o.addr + off)⟩
@[inline] def store (o : Obj) (w : Width) (off : USize) (v : Scalar) : BaseIO Unit :=
  match w with
  | .b8 => st64 (o.addr + off) v.bits | .b4 => st32 (o.addr + off) v.bits
  | .b2 => st16 (o.addr + off) v.bits | .b1 => st8 (o.addr + off) v.bits
@[inline] def setField (o : Obj) (i : Nat) (v : Obj) : BaseIO Unit :=
  st64 (o.addr + (fieldOffset i).toUSize) v.bits

@[extern c inline "(lean_inc_n((lean_object *)#1, #2), lean_box(0))"]
opaque inc (o : Obj) (n : UInt64) : BaseIO Unit
/-- `inc` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_inc_ref_n((lean_object *)#1, #2), lean_box(0))"]
opaque incRef (o : Obj) (n : UInt64) : BaseIO Unit
@[extern c inline "(lean_dec((lean_object *)#1), lean_box(0))"] opaque dec (o : Obj) : BaseIO Unit
/-- `dec` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_dec_ref((lean_object *)#1), lean_box(0))"]
opaque decRef (o : Obj) : BaseIO Unit
@[extern c inline "(lean_del_object((lean_object *)#1), lean_box(0))"]
opaque del (o : Obj) : BaseIO Unit
@[extern c inline "lean_is_exclusive((lean_object *)#1)"]
opaque isExclusive (o : Obj) : BaseIO Bool
@[extern c inline "(uint64_t)lean_obj_tag((lean_object *)#1)"]
opaque tag (o : Obj) : BaseIO UInt64
@[extern c inline "(lean_ctor_set_tag((lean_object *)#1, (uint8_t)#2), lean_box(0))"]
opaque setTag (o : Obj) (t : UInt64) : BaseIO Unit
/-- releases the first `m` fields of the exclusive object `o` -/
@[extern c inline "({ for (unsigned i_ = 0; i_ < #2; i_++) \
    lean_ctor_release((lean_object *)#1, i_); lean_box(0); })"]
opaque releaseFields (o : Obj) (m : UInt64) : BaseIO Unit
/-- a constructor object with `m` fields, which are not initialized, and `sz` bytes of scalars -/
@[extern c inline "(size_t)lean_alloc_ctor(#1, #2, #3)"]
opaque allocCtor (tag m sz : UInt64) : BaseIO Obj
/-- a closure of `fn` with `n` fixed arguments, which are not initialized -/
@[extern c inline "(size_t)lean_alloc_closure((void *)#1, #2, #3)"]
opaque allocClosure (fn arity n : UInt64) : BaseIO Obj

/-! Boxed values -/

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

/-- the boxed scalar of an integer of at most 32 bits -/
@[macro_inline] def Scalar.box (v : Scalar) : Obj := .ofBits ((v.bits <<< 1) ||| 1)
/-- the object of an erased value -/
@[macro_inline] def Obj.erased : Obj := ⟨1⟩

/-! The stack -/

/--
The address of a frame. A frame has the variables `x_1`, `x_2`, … of a function and then temporaries,
in slots of 8 bytes.
-/
structure FramePtr where
  addr : USize
  deriving BEq

namespace FramePtr

/-- the byte offset of the slot of `x` -/
@[inline] def varOffset (x : VarId) : UInt32 := (x.idx.toUInt32 - 1) * 8
/-- the content of the slot at the byte offset `off` -/
@[inline] def getSlot (fp : FramePtr) (off : USize) : BaseIO UInt64 := ld64 (fp.addr + off)
@[inline] def setSlot (fp : FramePtr) (off : USize) (v : UInt64) : BaseIO Unit :=
  st64 (fp.addr + off) v

end FramePtr

namespace Stack

/-! The limits of a stack, see `src/library/ir_bytecode.h` -/

/-- a frame that starts in the last `headroom` bytes of its stack overflows the stack -/
abbrev headroom : UInt64 := 0x1000000
/-- the largest size of a frame in bytes -/
abbrev maxFrame : UInt64 := 0x700000
/-- the number of slots in a frame of the largest size -/
abbrev maxVars : Nat := (maxFrame / 8).toNat

end Stack

/-- `BaseIO` with access to the stack frame of the current function, which holds its variables -/
abbrev StackFrameM := ReaderT FramePtr BaseIO

@[inline] def getScalar (x : VarId) : StackFrameM Scalar :=
  return ⟨← (← read).getSlot (FramePtr.varOffset x).toUSize⟩
@[inline] def setScalar (x : VarId) (v : Scalar) : StackFrameM Unit := do
  (← read).setSlot (FramePtr.varOffset x).toUSize v.bits
@[inline] def getObj (x : VarId) : StackFrameM Obj :=
  return .ofBits (← (← read).getSlot (FramePtr.varOffset x).toUSize)
@[inline] def setObj (x : VarId) (o : Obj) : StackFrameM Unit := do
  (← read).setSlot (FramePtr.varOffset x).toUSize o.bits

/-- the number of bytes after the object fields of a constructor object -/
def CtorInfo.scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

@[extern c inline "(size_t)#2"] opaque Obj.ofBorrowed {α : Type} (a : @& α) : Obj

/--
The content of a slot that holds the literal `v : ty`, and whether it refers to an object. The object
lives as long as the declaration that contains `v`.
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
