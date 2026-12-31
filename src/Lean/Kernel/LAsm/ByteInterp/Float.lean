/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Types

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

inductive FCmpOp
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | uno
  deriving DecidableEq, Repr, Inhabited

@[inline] def u64OfF32 (x : Float32) : UInt64 :=
  (if x == x then x.toBits else 0x7fc00000).toUInt64

@[inline] def u64OfF64 (x : Float) : UInt64 :=
  if x == x then x.toBits else 0x7ff8000000000000

@[inline] def floatNeg (f : FloatFmt) (a : UInt64) : UInt64 :=
  match f with
  | .Fp32 => (a &&& 0xffffffff) ^^^ 0x80000000
  | .Fp64 => a ^^^ 0x8000000000000000

@[inline] def floatAbs (f : FloatFmt) (a : UInt64) : UInt64 :=
  match f with
  | .Fp32 => a &&& 0x7fffffff
  | .Fp64 => a &&& 0x7fffffffffffffff

@[inline] def floatAdd (f : FloatFmt) (a b : UInt64) : UInt64 :=
  match f with
  | .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32 + Float32.ofBits b.toUInt32)
  | .Fp64 => u64OfF64 (Float.ofBits a + Float.ofBits b)

@[inline] def floatSub (f : FloatFmt) (a b : UInt64) : UInt64 :=
  match f with
  | .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32 - Float32.ofBits b.toUInt32)
  | .Fp64 => u64OfF64 (Float.ofBits a - Float.ofBits b)

@[inline] def floatMul (f : FloatFmt) (a b : UInt64) : UInt64 :=
  match f with
  | .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32 * Float32.ofBits b.toUInt32)
  | .Fp64 => u64OfF64 (Float.ofBits a * Float.ofBits b)

@[inline] def floatDiv (f : FloatFmt) (a b : UInt64) : UInt64 :=
  match f with
  | .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32 / Float32.ofBits b.toUInt32)
  | .Fp64 => u64OfF64 (Float.ofBits a / Float.ofBits b)

@[inline] def floatFma (f : FloatFmt) (a b c : UInt64) : UInt64 :=
  match f with
  | .Fp32 =>
    u64OfF32 (Float32.fma (Float32.ofBits a.toUInt32)
      (Float32.ofBits b.toUInt32) (Float32.ofBits c.toUInt32))
  | .Fp64 => u64OfF64 (Float.fma (Float.ofBits a) (Float.ofBits b) (Float.ofBits c))

@[inline] def floatSqrt (f : FloatFmt) (a : UInt64) : UInt64 :=
  match f with
  | .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32).sqrt
  | .Fp64 => u64OfF64 (Float.ofBits a).sqrt

@[always_inline] def cmpOrd {α : Type} [BEq α] [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (c : FCmpOp) (a b : α) : Bool :=
  match c with
  | .eq => a == b | .ne => a != b
  | .lt => decide (a < b) | .le => decide (a ≤ b)
  | .gt => decide (b < a) | .ge => decide (b ≤ a)
  | .uno => !(a == a) || !(b == b)

-- `.ne` is unordered-not-equal (`true` on NaN).
@[inline] def floatCmp (c : FCmpOp) (f : FloatFmt) (a b : UInt64) : Bool :=
  match f with
  | .Fp32 => cmpOrd c (Float32.ofBits a.toUInt32) (Float32.ofBits b.toUInt32)
  | .Fp64 => cmpOrd c (Float.ofBits a) (Float.ofBits b)

-- Canonicalizes NaNs, including when `src = dst`.
@[inline] def floatCvt (src dst : FloatFmt) (a : UInt64) : UInt64 :=
  match src, dst with
  | .Fp32, .Fp32 => u64OfF32 (Float32.ofBits a.toUInt32)
  | .Fp32, .Fp64 => u64OfF64 (Float32.ofBits a.toUInt32).toFloat
  | .Fp64, .Fp32 => u64OfF32 (Float.ofBits a).toFloat32
  | .Fp64, .Fp64 => u64OfF64 (Float.ofBits a)

@[inline] def fpToSi (f : FloatFmt) (w : AluWidth) (a : UInt64) : UInt64 :=
  match f, w with
  | .Fp32, .W32 => (Float32.ofBits a.toUInt32).toInt32.toUInt32.toUInt64
  | .Fp32, .W64 => (Float32.ofBits a.toUInt32).toInt64.toUInt64
  | .Fp64, .W32 => (Float.ofBits a).toInt32.toUInt32.toUInt64
  | .Fp64, .W64 => (Float.ofBits a).toInt64.toUInt64

@[inline] def fpToUi (f : FloatFmt) (w : AluWidth) (a : UInt64) : UInt64 :=
  match f, w with
  | .Fp32, .W32 => (Float32.ofBits a.toUInt32).toUInt32.toUInt64
  | .Fp32, .W64 => (Float32.ofBits a.toUInt32).toUInt64
  | .Fp64, .W32 => (Float.ofBits a).toUInt32.toUInt64
  | .Fp64, .W64 => (Float.ofBits a).toUInt64

@[inline] def uiToFp (w : AluWidth) (f : FloatFmt) (a : UInt64) : UInt64 :=
  match w, f with
  | .W32, .Fp32 => u64OfF32 a.toUInt32.toFloat32
  | .W64, .Fp32 => u64OfF32 a.toFloat32
  | .W32, .Fp64 => u64OfF64 a.toUInt32.toFloat
  | .W64, .Fp64 => u64OfF64 a.toFloat

@[inline] def siToFp (w : AluWidth) (f : FloatFmt) (a : UInt64) : UInt64 :=
  match w, f with
  | .W32, .Fp32 => u64OfF32 a.toUInt32.toInt32.toFloat32
  | .W64, .Fp32 => u64OfF32 a.toInt64.toFloat32
  | .W32, .Fp64 => u64OfF64 a.toUInt32.toInt32.toFloat
  | .W64, .Fp64 => u64OfF64 a.toInt64.toFloat

@[inline] def interpFpBin (tag : UInt8) (f : FloatFmt) (a b : UInt64) : UInt64 :=
  match tag with
  | 0 => floatAdd f a b
  | 1 => floatSub f a b
  | 2 => floatMul f a b
  | 3 => floatDiv f a b
  | _ => 0

@[inline] def interpFpUn (tag : UInt8) (f : FloatFmt) (a : UInt64) : UInt64 :=
  match tag with
  | 0 => floatSqrt f a
  | 1 => floatNeg f a
  | 2 => floatAbs f a
  | _ => 0

end Lean.Kernel.LAsm.ByteInterp
