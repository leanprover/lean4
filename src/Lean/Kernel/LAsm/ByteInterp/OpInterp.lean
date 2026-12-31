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

inductive LaneWidth
  | W8
  | W16
  | W32
  | W64
  deriving DecidableEq, Repr, Inhabited

abbrev LaneWidth.bits : LaneWidth → Nat
  | .W8 => 8
  | .W16 => 16
  | .W32 => 32
  | .W64 => 64

abbrev CmpCode := UInt8 -- 0 = eq .. 9 = sge

inductive CmpOp
  | eq
  | ne
  | ult
  | ule
  | ugt
  | uge
  | slt
  | sle
  | sgt
  | sge
  deriving DecidableEq, Repr, Inhabited

@[inline] def aluMask : AluWidth → UInt64
  | .W32 => 0xffffffff
  | .W64 => 0xffffffffffffffff

@[inline] def aluShift : AluWidth → UInt8
  | .W32 => 32
  | .W64 => 0

@[inline] def laneMask : LaneWidth → UInt64
  | .W8 => 0xff
  | .W16 => 0xffff
  | .W32 => 0xffffffff
  | .W64 => 0xffffffffffffffff

@[inline] def laneShift : LaneWidth → UInt8
  | .W8 => 56
  | .W16 => 48
  | .W32 => 32
  | .W64 => 0

@[inline] def encInt : (w : AluWidth) → BitVec w.bits → UInt64
  | .W32, x => ⟨x.zeroExtend 64⟩
  | .W64, x => ⟨x⟩

@[inline] def decInt : (w : AluWidth) → UInt64 → BitVec w.bits
  | .W32, v => v.toBitVec.truncate 32
  | .W64, v => v.toBitVec

@[inline] def encBool : Bool → UInt64 :=
  Bool.toUInt64

@[inline] def CmpOp.toCode : CmpOp → CmpCode
  | .eq => 0
  | .ne => 1
  | .ult => 2
  | .ule => 3
  | .ugt => 4
  | .uge => 5
  | .slt => 6
  | .sle => 7
  | .sgt => 8
  | .sge => 9

-- Clears low `alignLog2` bits (requires `alignLog2 < 64`).
@[always_inline] def alignMask (alignLog2 : UInt8) : UInt64 :=
  ~~~(((1 : UInt64) <<< alignLog2.toUInt64) - 1)

@[inline] def sext32i (imm : Int32) : UInt64 :=
  imm.toInt64.toUInt64

@[always_inline] def interpCmpiImm (is64 : Bool) (c : CmpCode) (imm : UInt32) : UInt64 :=
  if is64 && c ≥ 6 then sext32i imm.toInt32 else imm.toUInt64

@[inline] def cmpiImm (code : CmpCode) (w : AluWidth) (imm : UInt32) : UInt64 :=
  interpCmpiImm (w == .W64) code imm

-- Sign-extends low `(64 - sh)` bits (requires `sh < 64`).
@[always_inline] def sext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  (x <<< s).toInt64 >>> s.toInt64

@[always_inline] def interpCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) : Bool :=
  if o == 0 then a == b
  else if o == 1 then a != b
  else if o == 2 then decide (a < b)
  else if o == 3 then decide (a ≤ b)
  else if o == 4 then decide (b < a)
  else if o == 5 then decide (b ≤ a)
  else if o == 6 then decide (sext64 sh a < sext64 sh b)
  else if o == 7 then decide (sext64 sh a ≤ sext64 sh b)
  else if o == 8 then decide (sext64 sh b < sext64 sh a)
  else if o == 9 then decide (sext64 sh b ≤ sext64 sh a)
  else false

@[always_inline] def interpCmpU64 (o : CmpCode) (sh : UInt8) (a b : UInt64) : UInt64 :=
  (interpCmpBool o sh a b).toUInt64

@[always_inline] def interpExtNarrowRaw (is64 : Bool) (laneTag : UInt8) (signed : Bool)
    (x : UInt64) : UInt64 :=
  let sh : UInt8 := 64 - ((8 : UInt8) <<< (laneTag &&& 3))
  let wmask : UInt64 := if is64 then 0xffffffffffffffff else 0xffffffff
  if signed then
    (sext64 sh x).toUInt64 &&& wmask
  else
    x &&& ((0xffffffffffffffff >>> sh.toUInt64) &&& wmask)

@[always_inline] def interpAddcLo (is64 : Bool) (a b c : UInt64) : UInt64 :=
  let cin : UInt64 := (c != 0).toUInt64
  if is64 then a + b + cin else (a + b + cin) &&& 0xffffffff

@[always_inline] def interpAddcHi (is64 : Bool) (a b c : UInt64) : UInt64 :=
  let cin : UInt64 := (c != 0).toUInt64
  if is64 then
    let s1 := a + b
    let s2 := s1 + cin
    (decide (s1 < a) || decide (s2 < s1)).toUInt64
  else
    (decide (a + b + cin > 0xffffffff)).toUInt64

@[always_inline] def interpSubbLo (is64 : Bool) (a b c : UInt64) : UInt64 :=
  let cin : UInt64 := (c != 0).toUInt64
  if is64 then a - b - cin else (a - b - cin) &&& 0xffffffff

@[always_inline] def interpSubbHi (a b c : UInt64) : UInt64 :=
  (decide (a < b) || (a == b && c != 0)).toUInt64

-- High 64 bits of unsigned 64×64 product; Clang folds into widening `mul`.
@[always_inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff) + (p10 &&& 0xffffffff)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

@[always_inline] def interpMulwLo (is64 : Bool) (a b : UInt64) : UInt64 :=
  if is64 then a * b else (a * b) &&& 0xffffffff

@[always_inline] def interpUmulwHi (is64 : Bool) (a b : UInt64) : UInt64 :=
  if is64 then mulHi64 a b else (a * b) >>> 32

@[always_inline] def interpAshr64 (a b : UInt64) : UInt64 :=
  (a.toInt64 >>> (b &&& 63).toInt64).toUInt64

@[always_inline] def interpAshr32 (a b : UInt64) : UInt64 :=
  ((a <<< 32).toInt64 >>> (32 + (b &&& 31)).toInt64).toUInt64 &&& 0xffffffff

@[always_inline] def interpSlli (is64 : Bool) (va : UInt64) (amt : UInt8) : UInt64 :=
  if is64 then va <<< (amt.toUInt64 &&& 63) else (va <<< (amt.toUInt64 &&& 31)) &&& 0xffffffff

@[always_inline] def interpSrli (is64 : Bool) (va : UInt64) (amt : UInt8) : UInt64 :=
  if is64 then va >>> (amt.toUInt64 &&& 63) else va >>> (amt.toUInt64 &&& 31)

@[always_inline] def interpSrai (is64 : Bool) (va : UInt64) (amt : UInt8) : UInt64 :=
  if is64 then interpAshr64 va amt.toUInt64 else interpAshr32 va amt.toUInt64

@[inline] def interpCmpW (o : CmpCode) (w : AluWidth) (a b : UInt64) : UInt64 :=
  interpCmpU64 o (aluShift w) a b

@[inline] def interpExtNarrow (w : AluWidth) (b : LaneWidth) (signed : Bool) (x : UInt64) :
    UInt64 :=
  if signed then (sext64 (laneShift b) x).toUInt64 &&& aluMask w
  else x &&& (laneMask b &&& aluMask w)

@[inline] def interpAddc (w : AluWidth) (a b c : UInt64) : UInt64 × UInt64 :=
  (interpAddcLo (w == .W64) a b c, interpAddcHi (w == .W64) a b c)

@[inline] def interpSubb (w : AluWidth) (a b c : UInt64) : UInt64 × UInt64 :=
  (interpSubbLo (w == .W64) a b c, interpSubbHi a b c)

@[inline] def interpUmulw (w : AluWidth) (a b : UInt64) : UInt64 × UInt64 :=
  (interpMulwLo (w == .W64) a b, interpUmulwHi (w == .W64) a b)

@[inline] def interpSdiv (w : AluWidth) (a b : UInt64) : UInt64 :=
  match w with
  | .W32 => (a.toUInt32.toInt32 / b.toUInt32.toInt32).toUInt32.toUInt64
  | .W64 => (a.toInt64 / b.toInt64).toUInt64

@[inline] def interpSrem (w : AluWidth) (a b : UInt64) : UInt64 :=
  match w with
  | .W32 => (a.toUInt32.toInt32 % b.toUInt32.toInt32).toUInt32.toUInt64
  | .W64 => (a.toInt64 % b.toInt64).toUInt64

@[inline] def interpClz (w : AluWidth) (x : UInt64) : UInt64 :=
  encInt w (decInt w x).clz

@[inline] def interpCtz (w : AluWidth) (x : UInt64) : UInt64 :=
  encInt w (decInt w x).ctz

@[inline] def interpPopcnt (w : AluWidth) (x : UInt64) : UInt64 :=
  encInt w (decInt w x).cpop

@[inline] def interpRotl (w : AluWidth) (a amt : UInt64) : UInt64 :=
  match w with
  | .W32 =>
    let a := a &&& 0xffffffff
    let k := amt &&& 31
    ((a <<< k) ||| (a >>> (32 - k))) &&& 0xffffffff
  | .W64 =>
    let k := amt &&& 63
    (a <<< k) ||| (a >>> (64 - k))

@[inline] def interpRotr (w : AluWidth) (a amt : UInt64) : UInt64 :=
  match w with
  | .W32 =>
    let a := a &&& 0xffffffff
    let k := amt &&& 31
    ((a <<< (32 - k)) ||| (a >>> k)) &&& 0xffffffff
  | .W64 =>
    let k := amt &&& 63
    (a <<< (64 - k)) ||| (a >>> k)

@[always_inline] def interpSmulwHi (is64 : Bool) (a b : UInt64) : UInt64 :=
  if is64 then
    let p := mulHi64 a b
    let p := if 0x8000000000000000 ≤ a then p - b else p
    if 0x8000000000000000 ≤ b then p - a else p
  else
    (a.toUInt32.toInt32.toInt64 * b.toUInt32.toInt32.toInt64).toUInt64 >>> 32

@[inline] def interpSmulw (w : AluWidth) (a b : UInt64) : UInt64 × UInt64 :=
  (interpMulwLo (w == .W64) a b, interpSmulwHi (w == .W64) a b)

end Lean.Kernel.LAsm.ByteInterp
