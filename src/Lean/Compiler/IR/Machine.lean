/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import Init.Data.Float
public import Init.System.ST

/-!
The machine that runs λRC IR: the variables of the current function on a `Stack`, and a `Heap` of Lean
objects. The interpreters of IR and of bytecode run on this machine. Each of them adds its own
control.

As an example, `let x_3 : obj := proj[1] x_2; inc x_3` is

  let s := s.setObj x_3 (h.field (s.getObj x_2) 1)
  let h := h.inc (s.getObj x_3) 1

The memory is implicit: a transition returns the next stack or heap, and a stack or a heap is valid
until its first transition.
-/

namespace Lean.IR

set_option autoImplicit false

/-- an unboxed value, zero-extended to 64 bits -/
structure Scalar where
  bits : UInt64
  deriving Inhabited

/-- a reference to an object, or a boxed scalar -/
structure Obj where
  bits : UInt64
  deriving Inhabited

/-- the width of a scalar in bytes -/
inductive Width where
  | b1 | b2 | b4 | b8

/-! The heap -/

/-- the heap of Lean objects; it has no representation at run time -/
def Heap := ST.Internal.Void Unit

instance : Inhabited Heap := ⟨ST.Internal.Void.mk ()⟩

/-- the result of an operation, and the heap after it -/
structure Res (α : Type) where
  val : α
  heap : Heap
  deriving Inhabited

namespace Heap

@[extern c inline "*(uint64_t *)(#2)"] opaque ld64 (h : Heap) (a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint32_t *)(#2)"] opaque ld32 (h : Heap) (a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint16_t *)(#2)"] opaque ld16 (h : Heap) (a : UInt64) : UInt64
@[extern c inline "(uint64_t)*(uint8_t *)(#2)"] opaque ld8 (h : Heap) (a : UInt64) : UInt64
@[extern c inline "(*(uint64_t *)(#2) = #3, lean_box(0))"] opaque st64 (h : Heap) (a v : UInt64) : Heap
@[extern c inline "(*(uint32_t *)(#2) = (uint32_t)#3, lean_box(0))"]
opaque st32 (h : Heap) (a v : UInt64) : Heap
@[extern c inline "(*(uint16_t *)(#2) = (uint16_t)#3, lean_box(0))"]
opaque st16 (h : Heap) (a v : UInt64) : Heap
@[extern c inline "(*(uint8_t *)(#2) = (uint8_t)#3, lean_box(0))"]
opaque st8 (h : Heap) (a v : UInt64) : Heap

/-- the byte offset of the field `i` of a constructor object -/
@[inline] def fieldOffset (i : Nat) : UInt32 := 8 + 8 * i.toUInt32
/-- the scalar of width `w` at the byte offset `off` of `o` -/
@[inline] def load (h : Heap) (w : Width) (o : Obj) (off : UInt64) : Scalar :=
  match w with
  | .b8 => ⟨h.ld64 (o.bits + off)⟩ | .b4 => ⟨h.ld32 (o.bits + off)⟩
  | .b2 => ⟨h.ld16 (o.bits + off)⟩ | .b1 => ⟨h.ld8 (o.bits + off)⟩
@[inline] def store (h : Heap) (w : Width) (o : Obj) (off : UInt64) (v : Scalar) : Heap :=
  match w with
  | .b8 => h.st64 (o.bits + off) v.bits | .b4 => h.st32 (o.bits + off) v.bits
  | .b2 => h.st16 (o.bits + off) v.bits | .b1 => h.st8 (o.bits + off) v.bits
@[inline] def field (h : Heap) (o : Obj) (i : Nat) : Obj :=
  ⟨h.ld64 (o.bits + (fieldOffset i).toUInt64)⟩
@[inline] def setField (h : Heap) (o : Obj) (i : Nat) (v : Obj) : Heap :=
  h.st64 (o.bits + (fieldOffset i).toUInt64) v.bits

@[extern c inline "(lean_inc_n((lean_object *)#2, #3), lean_box(0))"]
opaque inc (h : Heap) (o : Obj) (n : UInt64) : Heap
/-- `inc` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_inc_ref_n((lean_object *)#2, #3), lean_box(0))"]
opaque incRef (h : Heap) (o : Obj) (n : UInt64) : Heap
@[extern c inline "(lean_dec((lean_object *)#2), lean_box(0))"] opaque dec (h : Heap) (o : Obj) : Heap
/-- `dec` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_dec_ref((lean_object *)#2), lean_box(0))"]
opaque decRef (h : Heap) (o : Obj) : Heap
@[extern c inline "(lean_del_object((lean_object *)#2), lean_box(0))"]
opaque del (h : Heap) (o : Obj) : Heap
@[extern c inline "lean_is_exclusive((lean_object *)#2)"]
opaque isExclusive (h : Heap) (o : Obj) : Bool
@[extern c inline "(uint64_t)lean_obj_tag((lean_object *)#2)"]
opaque tag (h : Heap) (o : Obj) : UInt64
@[extern c inline "(lean_ctor_set_tag((lean_object *)#2, (uint8_t)#3), lean_box(0))"]
opaque setTag (h : Heap) (o : Obj) (t : UInt64) : Heap
/-- releases the first `m` fields of the exclusive object `o` -/
@[extern c inline "({ for (unsigned i_ = 0; i_ < #3; i_++) \
    lean_ctor_release((lean_object *)#2, i_); lean_box(0); })"]
opaque releaseFields (h : Heap) (o : Obj) (m : UInt64) : Heap
/-- a constructor object with `m` fields, which are not initialized, and `sz` bytes of scalars -/
@[extern c inline "(uint64_t)lean_alloc_ctor(#2, #3, #4)"]
opaque allocCtor (h : Heap) (tag m sz : UInt64) : Res Obj
/-- a closure of `fn` with `n` fixed arguments, which are not initialized -/
@[extern c inline "(uint64_t)lean_alloc_closure((void *)#2, #3, #4)"]
opaque allocClosure (h : Heap) (fn arity n : UInt64) : Res Obj

/-! Boxed values -/

@[extern c inline "(uint64_t)lean_box_uint64(#2)"]
opaque boxUInt64 (h : Heap) (v : Scalar) : Res Obj
@[extern c inline "({ double d_; __builtin_memcpy(&d_, &#2, 8); (uint64_t)lean_box_float(d_); })"]
opaque boxFloat (h : Heap) (v : Scalar) : Res Obj
@[extern c inline "({ float f_; uint32_t u_ = (uint32_t)#2; __builtin_memcpy(&f_, &u_, 4); \
    (uint64_t)lean_box_float32(f_); })"]
opaque boxFloat32 (h : Heap) (v : Scalar) : Res Obj
@[extern c inline "({ double d_ = lean_unbox_float((lean_object *)#2); uint64_t v_; \
    __builtin_memcpy(&v_, &d_, 8); v_; })"]
opaque unboxFloat (h : Heap) (o : Obj) : Scalar
@[extern c inline "({ float f_ = lean_unbox_float32((lean_object *)#2); uint32_t u_; \
    __builtin_memcpy(&u_, &f_, 4); (uint64_t)u_; })"]
opaque unboxFloat32 (h : Heap) (o : Obj) : Scalar

end Heap

/-- the boxed scalar of an integer of at most 32 bits -/
@[macro_inline] def Scalar.box (v : Scalar) : Obj := ⟨(v.bits <<< 1) ||| 1⟩
/-- the object of an erased value -/
@[macro_inline] def Obj.erased : Obj := ⟨1⟩

/-! The stack -/

/--
The frame of the current function: the variables `x_1`, `x_2`, … and then temporaries, in slots of
8 bytes. `fp` is the address of `x_1`.
-/
structure Stack where
  fp : UInt64
  deriving Inhabited

namespace Stack

/-! The limits of a stack, see `src/library/ir_bytecode.h` -/

/-- a frame that starts in the last `headroom` bytes of its stack overflows the stack -/
abbrev headroom : UInt64 := 0x1000000
/-- the largest size of a frame in bytes -/
abbrev maxFrame : UInt64 := 0x700000
/-- the largest number of variables of a function -/
abbrev maxVars : Nat := (maxFrame / 8).toNat

@[extern c inline "*(uint64_t *)(#2)"] opaque ld64 (s : Stack) (a : UInt64) : UInt64
@[extern c inline "(*(uint64_t *)(#2) = #3, #1)"] opaque st64 (s : Stack) (a v : UInt64) : Stack

/-- the byte offset of the slot of `x` -/
@[inline] def varOffset (x : VarId) : UInt32 := (x.idx.toUInt32 - 1) * 8
/-- the content of the slot at the byte offset `off` -/
@[inline] def slot (s : Stack) (off : UInt64) : UInt64 := s.ld64 (s.fp + off)
@[inline] def setSlot (s : Stack) (off v : UInt64) : Stack := s.st64 (s.fp + off) v

@[inline] def get (s : Stack) (x : VarId) : Scalar := ⟨s.slot (varOffset x).toUInt64⟩
@[inline] def set (s : Stack) (x : VarId) (v : Scalar) : Stack :=
  s.setSlot (varOffset x).toUInt64 v.bits
@[inline] def getObj (s : Stack) (x : VarId) : Obj := ⟨s.slot (varOffset x).toUInt64⟩
@[inline] def setObj (s : Stack) (x : VarId) (o : Obj) : Stack :=
  s.setSlot (varOffset x).toUInt64 o.bits

end Stack

/-- the number of bytes after the object fields of a constructor object -/
def CtorInfo.scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

@[extern c inline "(uint64_t)#2"] opaque Obj.ofBorrowed {α : Type} (a : @& α) : Obj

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
