/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
import Lean.Compiler.IR.Basic
import Init.Data.Float

/-!
The machine that runs λRC IR: the variables of the current function and the heap of Lean objects. The
interpreters of IR and of bytecode run on this machine. Each of them adds its own control.

As an example, `let x_3 : obj := proj[1] x_2; inc x_3` is

  let f := f.set x_3 (f.field (f.get x_2) 1)
  f.inc (f.get x_3) 1
-/

namespace Lean.IR

set_option autoImplicit false

/-- the content of a variable or a field: an object, or a scalar that is zero-extended to 64 bits -/
structure Word where
  bits : UInt64
  deriving Inhabited

/-- the width of a scalar in bytes -/
inductive Width where
  | b1 | b2 | b4 | b8

/--
The frame of the current function on the value stack, and the heap. The words of a frame are the
variables `x_1`, `x_2`, … and then temporaries. `fp` is the address of the frame, and the memory is
implicit: a transition returns the next state, and a state is valid until its first transition.
-/
structure Frame where
  fp : UInt64
  deriving Inhabited

namespace Frame

/-! The limits of the value stack, see `src/library/ir_bytecode.h` -/

/-- a frame that starts in the last `stackHeadroom` bytes of its value stack overflows the stack -/
abbrev stackHeadroom : UInt64 := 0x1000000
/-- the largest size of a frame in bytes -/
abbrev maxSize : UInt64 := 0x700000
/-- the largest number of variables of a function -/
abbrev maxVars : Nat := (maxSize / 8).toNat

/-! The memory in C -/

@[extern c inline "*(uint64_t *)(#2)"] opaque ld64 (f : Frame) (a : UInt64) : Word
@[extern c inline "(uint64_t)*(uint32_t *)(#2)"] opaque ld32 (f : Frame) (a : UInt64) : Word
@[extern c inline "(uint64_t)*(uint16_t *)(#2)"] opaque ld16 (f : Frame) (a : UInt64) : Word
@[extern c inline "(uint64_t)*(uint8_t *)(#2)"] opaque ld8 (f : Frame) (a : UInt64) : Word
@[extern c inline "(*(uint64_t *)(#2) = #3, #1)"]
opaque st64 (f : Frame) (a : UInt64) (v : Word) : Frame
@[extern c inline "(*(uint32_t *)(#2) = (uint32_t)#3, #1)"]
opaque st32 (f : Frame) (a : UInt64) (v : Word) : Frame
@[extern c inline "(*(uint16_t *)(#2) = (uint16_t)#3, #1)"]
opaque st16 (f : Frame) (a : UInt64) (v : Word) : Frame
@[extern c inline "(*(uint8_t *)(#2) = (uint8_t)#3, #1)"]
opaque st8 (f : Frame) (a : UInt64) (v : Word) : Frame
/-- `f`, after the operation that returned `r` -/
@[extern c inline "((void)#2, #1)"] opaque after (f : Frame) (r : Word) : Frame
@[extern c inline "(uint64_t)lean_alloc_ctor(#2, #3, #4)"]
opaque newCtor (f : Frame) (tag m sz : UInt64) : Word
@[extern c inline "(uint64_t)lean_alloc_closure((void *)#2, #3, #4)"]
opaque newClosure (f : Frame) (fn arity n : UInt64) : Word
@[extern c inline "(uint64_t)lean_box_uint64(#2)"] opaque newUInt64 (f : Frame) (v : Word) : Word
@[extern c inline "({ double d_; __builtin_memcpy(&d_, &#2, 8); (uint64_t)lean_box_float(d_); })"]
opaque newFloat (f : Frame) (v : Word) : Word
@[extern c inline "({ float f_; uint32_t u_ = (uint32_t)#2; __builtin_memcpy(&f_, &u_, 4); \
    (uint64_t)lean_box_float32(f_); })"]
opaque newFloat32 (f : Frame) (v : Word) : Word

/-- `r` and the state after the operation that returned it -/
@[inline] def result (f : Frame) (r : Word) : Frame × Word := (f.after r, r)

/-! Variables -/

/-- the byte offset of `x` in its frame -/
@[inline] def varOffset (x : VarId) : UInt32 := (x.idx.toUInt32 - 1) * 8
/-- the word at the byte offset `off` of the frame -/
@[inline] def slot (f : Frame) (off : UInt64) : Word := f.ld64 (f.fp + off)
@[inline] def setSlot (f : Frame) (off : UInt64) (v : Word) : Frame := f.st64 (f.fp + off) v
@[inline] def get (f : Frame) (x : VarId) : Word := f.slot (varOffset x).toUInt64
@[inline] def set (f : Frame) (x : VarId) (v : Word) : Frame := f.setSlot (varOffset x).toUInt64 v

/-! Objects. The operations take the word `o` of an object. -/

/-- the byte offset of the field `i` of a constructor object -/
@[inline] def fieldOffset (i : Nat) : UInt32 := 8 + 8 * i.toUInt32
/-- the scalar of width `w` at the byte offset `off` of `o` -/
@[inline] def load (f : Frame) (w : Width) (o : Word) (off : UInt64) : Word :=
  match w with
  | .b8 => f.ld64 (o.bits + off) | .b4 => f.ld32 (o.bits + off)
  | .b2 => f.ld16 (o.bits + off) | .b1 => f.ld8 (o.bits + off)
@[inline] def store (f : Frame) (w : Width) (o : Word) (off : UInt64) (v : Word) : Frame :=
  match w with
  | .b8 => f.st64 (o.bits + off) v | .b4 => f.st32 (o.bits + off) v
  | .b2 => f.st16 (o.bits + off) v | .b1 => f.st8 (o.bits + off) v
@[inline] def field (f : Frame) (o : Word) (i : Nat) : Word :=
  f.load .b8 o (fieldOffset i).toUInt64
@[inline] def setField (f : Frame) (o : Word) (i : Nat) (v : Word) : Frame :=
  f.store .b8 o (fieldOffset i).toUInt64 v

@[extern c inline "(lean_inc_n((lean_object *)#2, #3), #1)"]
opaque inc (f : Frame) (o : Word) (n : UInt64) : Frame
/-- `inc` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_inc_ref_n((lean_object *)#2, #3), #1)"]
opaque incRef (f : Frame) (o : Word) (n : UInt64) : Frame
@[extern c inline "(lean_dec((lean_object *)#2), #1)"] opaque dec (f : Frame) (o : Word) : Frame
/-- `dec` for an `o` that is not a boxed scalar -/
@[extern c inline "(lean_dec_ref((lean_object *)#2), #1)"]
opaque decRef (f : Frame) (o : Word) : Frame
@[extern c inline "(lean_del_object((lean_object *)#2), #1)"]
opaque del (f : Frame) (o : Word) : Frame
@[extern c inline "lean_is_exclusive((lean_object *)#2)"]
opaque isExclusive (f : Frame) (o : Word) : Bool
@[extern c inline "(uint64_t)lean_obj_tag((lean_object *)#2)"]
opaque tag (f : Frame) (o : Word) : Word
@[extern c inline "(lean_ctor_set_tag((lean_object *)#2, (uint8_t)#3), #1)"]
opaque setTag (f : Frame) (o : Word) (t : UInt64) : Frame
/-- releases the first `m` fields of the exclusive object `o` -/
@[extern c inline "({ for (unsigned i_ = 0; i_ < #3; i_++) \
    lean_ctor_release((lean_object *)#2, i_); #1; })"]
opaque releaseFields (f : Frame) (o : Word) (m : UInt64) : Frame
/-- a constructor object with `m` fields, which are not initialized, and `sz` bytes of scalars -/
@[inline] def allocCtor (f : Frame) (tag m sz : UInt64) : Frame × Word := f.result (f.newCtor tag m sz)
/-- a closure of `fn` with `n` fixed arguments, which are not initialized -/
@[inline] def allocClosure (f : Frame) (fn arity n : UInt64) : Frame × Word :=
  f.result (f.newClosure fn arity n)

/-! Boxed values -/

/-- the word of a boxed scalar of at most 32 bits -/
@[macro_inline] def boxScalar (v : UInt64) : Word := ⟨(v <<< 1) ||| 1⟩
@[inline] def boxUInt64 (f : Frame) (v : Word) : Frame × Word := f.result (f.newUInt64 v)
@[inline] def boxFloat (f : Frame) (v : Word) : Frame × Word := f.result (f.newFloat v)
@[inline] def boxFloat32 (f : Frame) (v : Word) : Frame × Word := f.result (f.newFloat32 v)
@[extern c inline "({ double d_ = lean_unbox_float((lean_object *)#2); uint64_t v_; \
    __builtin_memcpy(&v_, &d_, 8); v_; })"]
opaque unboxFloat (f : Frame) (o : Word) : Word
@[extern c inline "({ float f_ = lean_unbox_float32((lean_object *)#2); uint32_t u_; \
    __builtin_memcpy(&u_, &f_, 4); (uint64_t)u_; })"]
opaque unboxFloat32 (f : Frame) (o : Word) : Word

end Frame

/-- the number of bytes after the object fields of a constructor object -/
def CtorInfo.scalarSize (c : CtorInfo) : UInt32 := c.usize.toUInt32 * 8 + c.ssize.toUInt32

@[extern c inline "(uint64_t)#2"] opaque objWord {α : Type} (a : @& α) : Word

/--
The word of the literal `v : ty`, and whether it is an object. The object lives as long as the
declaration that contains `v`.
-/
@[inline] def LitVal.word (ty : @& IRType) (v : @& LitVal) : Word × Bool :=
  match v with
  | .num n =>
    match ty with
    | .float => (⟨(Float.ofNat n).toBits⟩, false)
    | .float32 => (⟨(Float32.ofNat n).toBits.toUInt64⟩, false)
    | .uint8 | .uint16 | .uint32 | .uint64 | .usize => (⟨n.toUInt64⟩, false)
    | _ => let a := objWord n; (a, a.bits &&& 1 == 0)
  | .str s => (objWord s, true)
  | .byteArray b => (objWord b, true)
  | .float bits => (⟨bits⟩, false)
  | .float32 bits => (⟨bits.toUInt64⟩, false)

end Lean.IR
