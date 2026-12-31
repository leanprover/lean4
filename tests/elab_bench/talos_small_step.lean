/-
Extracted from cajal-technologies/talos at 33d92eb2ce0c90786dfc58ee9e590e3c74079024.
Adapted on 2026-12-27 for standalone Lean benchmarks.
SPDX-License-Identifier: AGPL-3.0-only
-/
module

/-! Talos small-step execution of WebAssembly programs. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Wasm.IEEE754

structure Format where
  fractionBits : Nat
  exponentBits : Nat
  bias : Int
  deriving Repr

def binary32 : Format := ⟨23, 8, 127⟩
def binary64 : Format := ⟨52, 11, 1023⟩

def Format.signBit (f : Format) : Nat := 2 ^ (f.fractionBits + f.exponentBits)
def Format.hiddenBit (f : Format) : Nat := 2 ^ f.fractionBits
def Format.maxExponentField (f : Format) : Nat := 2 ^ f.exponentBits - 1
def Format.minExponent (f : Format) : Int := 1 - f.bias
def Format.maxExponent (f : Format) : Int := (f.maxExponentField - 1 : Nat) - f.bias

def pack (f : Format) (negative : Bool) (exponent fraction : Nat) : Nat :=
  (if negative then f.signBit else 0) + exponent * f.hiddenBit + fraction

def zero (f : Format) (negative : Bool) : Nat := pack f negative 0 0
def infinity (f : Format) (negative : Bool) : Nat := pack f negative f.maxExponentField 0
def canonicalNaN (f : Format) : Nat := pack f false f.maxExponentField (2 ^ (f.fractionBits - 1))

inductive Number where
  | nan
  | infinity (negative : Bool)
  | finite (negative : Bool) (significand : Nat) (exponent : Int)
  deriving Repr

def decode (f : Format) (bits : Nat) : Number :=
  let negative := bits / f.signBit % 2 == 1
  let exponent := bits / f.hiddenBit % (2 ^ f.exponentBits)
  let fraction := bits % f.hiddenBit
  if exponent == f.maxExponentField then
    if fraction == 0 then .infinity negative else .nan
  else if exponent == 0 then
    .finite negative fraction (f.minExponent - f.fractionBits)
  else .finite negative (f.hiddenBit + fraction) ((exponent : Int) - f.bias - f.fractionBits)

def scaleRatio (numerator denominator : Nat) (exponent : Int) : Nat × Nat :=
  if exponent ≥ 0 then (numerator * 2 ^ exponent.toNat, denominator)
  else (numerator, denominator * 2 ^ (-exponent).toNat)

def roundRatio (numerator denominator : Nat) : Nat :=
  let whole := numerator / denominator
  let remainder := numerator % denominator
  if 2 * remainder > denominator ||
      (2 * remainder == denominator && whole % 2 == 1) then whole + 1 else whole

def packRounded (f : Format) (negative : Bool) (significand : Nat) (exponent : Int) : Nat :=
  if significand < f.hiddenBit then pack f negative 0 significand
  else
    let carry := significand ≥ 2 * f.hiddenBit
    let significand := if carry then significand / 2 else significand
    let leadingExponent := exponent + f.fractionBits + (if carry then 1 else 0)
    if leadingExponent > f.maxExponent then infinity f negative
    else pack f negative (leadingExponent + f.bias).toNat (significand - f.hiddenBit)

def encodeRatio (f : Format) (negative : Bool)
    (numerator denominator : Nat) (exponent : Int) : Nat :=
  if numerator == 0 then zero f negative
  else
    let estimate := (numerator.log2 : Int) - denominator.log2 + exponent
    let (n, d) := scaleRatio numerator denominator (exponent - estimate)
    let leadingExponent := if n < d then estimate - 1 else estimate
    if leadingExponent > f.maxExponent then infinity f negative
    else if leadingExponent < f.minExponent - f.fractionBits - 1 then zero f negative
    else
      let quantum := max (leadingExponent - f.fractionBits) (f.minExponent - f.fractionBits)
      let (n, d) := scaleRatio numerator denominator (exponent - quantum)
      packRounded f negative (roundRatio n d) quantum

def signed (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

def ofInt (f : Format) (value : Int) : Nat :=
  encodeRatio f (value < 0) value.natAbs 1 0

def add (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => canonicalNaN f
  | .infinity sa, .infinity sb => if sa == sb then infinity f sa else canonicalNaN f
  | .infinity s, _ | _, .infinity s => infinity f s
  | .finite sa ma ea, .finite sb mb eb =>
    let e := min ea eb
    let value := signed sa (ma * 2 ^ (ea - e).toNat) + signed sb (mb * 2 ^ (eb - e).toNat)
    encodeRatio f (if value == 0 then sa && sb else value < 0) value.natAbs 1 e

def negate (f : Format) (a : Nat) : Nat := a ^^^ f.signBit
def sub (f : Format) (a b : Nat) : Nat := add f a (negate f b)

def mul (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => canonicalNaN f
  | .infinity sa, .infinity sb => infinity f (sa != sb)
  | .infinity sa, .finite sb m _ | .finite sa m _, .infinity sb =>
    if m == 0 then canonicalNaN f else infinity f (sa != sb)
  | .finite sa ma ea, .finite sb mb eb =>
    encodeRatio f (sa != sb) (ma * mb) 1 (ea + eb)

def div (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan | .infinity _, .infinity _ => canonicalNaN f
  | .infinity sa, .finite sb _ _ => infinity f (sa != sb)
  | .finite sa _ _, .infinity sb => zero f (sa != sb)
  | .finite sa ma ea, .finite sb mb eb =>
    if mb == 0 then
      if ma == 0 then canonicalNaN f else infinity f (sa != sb)
    else encodeRatio f (sa != sb) ma mb (ea - eb)

def sqrt (f : Format) (a : Nat) : Nat :=
  match decode f a with
  | .nan | .infinity true => canonicalNaN f
  | .infinity false => infinity f false
  | .finite s m e =>
    if m == 0 then zero f s
    else if s then canonicalNaN f
    else
      let leadingExponent := ((m.log2 : Int) + e) / 2
      let quantum := max (leadingExponent - f.fractionBits) (f.minExponent - f.fractionBits)
      let (n, d) := scaleRatio m 1 (e - 2 * quantum)
      let lower := (n / d).sqrt
      let midpointSquare := d * (2 * lower + 1) ^ 2
      let rounded := if 4 * n > midpointSquare ||
          (4 * n == midpointSquare && lower % 2 == 1) then lower + 1 else lower
      packRounded f false rounded quantum

inductive IntegralRounding where
  | towardZero | towardPositive | towardNegative | nearestEven
  deriving Repr

def roundIntegral (f : Format) (mode : IntegralRounding) (a : Nat) : Nat :=
  match decode f a with
  | .nan => canonicalNaN f
  | .infinity s => infinity f s
  | .finite s m e =>
    if e ≥ 0 then a
    else
      let denominator := 2 ^ (-e).toNat
      let magnitude := match mode with
        | .towardZero => m / denominator
        | .towardPositive => if s then m / denominator else (m + denominator - 1) / denominator
        | .towardNegative => if s then (m + denominator - 1) / denominator else m / denominator
        | .nearestEven => roundRatio m denominator
      encodeRatio f s magnitude 1 0

def isNaN (f : Format) (a : Nat) : Bool :=
  match decode f a with | .nan => true | _ => false

def isZero (f : Format) (a : Nat) : Bool := a % f.signBit == 0

def eq (f : Format) (a b : Nat) : Bool :=
  !isNaN f a && !isNaN f b && (a == b || (isZero f a && isZero f b))

def lt (f : Format) (a b : Nat) : Bool :=
  if isNaN f a || isNaN f b || (isZero f a && isZero f b) then false
  else
    let sa := a ≥ f.signBit
    let sb := b ≥ f.signBit
    if sa != sb then sa else if sa then a > b else a < b

def le (f : Format) (a b : Nat) : Bool := lt f a b || eq f a b

def minimum (f : Format) (a b : Nat) : Nat :=
  if isNaN f a || isNaN f b then canonicalNaN f
  else if isZero f a && isZero f b then a ||| b
  else if lt f a b then a else b

def maximum (f : Format) (a b : Nat) : Nat :=
  if isNaN f a || isNaN f b then canonicalNaN f
  else if isZero f a && isZero f b then a &&& b
  else if lt f a b then b else a

def convert (source target : Format) (a : Nat) : Nat :=
  match decode source a with
  | .nan => canonicalNaN target
  | .infinity s => infinity target s
  | .finite s m e => encodeRatio target s m 1 e

def truncInt (f : Format) (a : Nat) : Option Int :=
  match decode f a with
  | .nan | .infinity _ => none
  | .finite s m e =>
    let magnitude := if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
    some (signed s magnitude)

def truncBounded (f : Format) (a : Nat) (lower upper : Int) : Option Int := do
  let value ← truncInt f a
  if lower ≤ value && value ≤ upper then some value else none

def saturate (f : Format) (a : Nat) (lower upper : Int) : Int :=
  match decode f a with
  | .nan => 0
  | .infinity s => if s then lower else upper
  | .finite _ _ _ => max lower (min upper ((truncInt f a).getD 0))

end Wasm.IEEE754

namespace Wasm

def f32IsNaN (a : UInt32) : Bool := IEEE754.isNaN IEEE754.binary32 a.toNat
def f32Abs (a : UInt32) : UInt32 := a &&& 0x7fffffff
def f32Neg (a : UInt32) : UInt32 := a ^^^ 0x80000000
def f32Copysign (a b : UInt32) : UInt32 := (a &&& 0x7fffffff) ||| (b &&& 0x80000000)
def f32Add (a b : UInt32) : UInt32 := (IEEE754.add IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Sub (a b : UInt32) : UInt32 := (IEEE754.sub IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Mul (a b : UInt32) : UInt32 := (IEEE754.mul IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Div (a b : UInt32) : UInt32 := (IEEE754.div IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Min (a b : UInt32) : UInt32 := (IEEE754.minimum IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Max (a b : UInt32) : UInt32 := (IEEE754.maximum IEEE754.binary32 a.toNat b.toNat).toUInt32
def f32Sqrt (a : UInt32) : UInt32 := (IEEE754.sqrt IEEE754.binary32 a.toNat).toUInt32
def f32Ceil (a : UInt32) : UInt32 :=
  (IEEE754.roundIntegral IEEE754.binary32 .towardPositive a.toNat).toUInt32
def f32Floor (a : UInt32) : UInt32 :=
  (IEEE754.roundIntegral IEEE754.binary32 .towardNegative a.toNat).toUInt32
def f32Trunc (a : UInt32) : UInt32 :=
  (IEEE754.roundIntegral IEEE754.binary32 .towardZero a.toNat).toUInt32
def f32Nearest (a : UInt32) : UInt32 :=
  (IEEE754.roundIntegral IEEE754.binary32 .nearestEven a.toNat).toUInt32
def f32Eq (a b : UInt32) : Bool := IEEE754.eq IEEE754.binary32 a.toNat b.toNat
def f32Lt (a b : UInt32) : Bool := IEEE754.lt IEEE754.binary32 a.toNat b.toNat
def f32Gt (a b : UInt32) : Bool := IEEE754.lt IEEE754.binary32 b.toNat a.toNat
def f32Le (a b : UInt32) : Bool := IEEE754.le IEEE754.binary32 a.toNat b.toNat
def f32Ge (a b : UInt32) : Bool := IEEE754.le IEEE754.binary32 b.toNat a.toNat
def f32Ne (a b : UInt32) : Bool := !(f32Eq a b)

def f32ConvertI32S (a : UInt32) : UInt32 :=
  (IEEE754.ofInt IEEE754.binary32 a.toInt32.toInt).toUInt32
def f32ConvertI32U (a : UInt32) : UInt32 :=
  (IEEE754.ofInt IEEE754.binary32 (a.toNat : Int)).toUInt32
def f32ConvertI64S (a : UInt64) : UInt32 :=
  (IEEE754.ofInt IEEE754.binary32 a.toInt64.toInt).toUInt32
def f32ConvertI64U (a : UInt64) : UInt32 :=
  (IEEE754.ofInt IEEE754.binary32 (a.toNat : Int)).toUInt32

def i32TruncF32S (a : UInt32) : Option UInt32 :=
  (IEEE754.truncBounded IEEE754.binary32 a.toNat (-2147483648) 2147483647).map
    (fun x => x.toInt32.toUInt32)
def i32TruncSatF32S (a : UInt32) : UInt32 :=
  let x := IEEE754.saturate IEEE754.binary32 a.toNat (-2147483648) 2147483647
  x.toInt32.toUInt32
def i32TruncF32U (a : UInt32) : Option UInt32 :=
  (IEEE754.truncBounded IEEE754.binary32 a.toNat (0) 4294967295).map
    (fun x => x.toNat.toUInt32)
def i32TruncSatF32U (a : UInt32) : UInt32 :=
  let x := IEEE754.saturate IEEE754.binary32 a.toNat (0) 4294967295
  x.toNat.toUInt32
def i64TruncF32S (a : UInt32) : Option UInt64 :=
  (IEEE754.truncBounded IEEE754.binary32 a.toNat (-9223372036854775808) 9223372036854775807).map
    (fun x => x.toInt64.toUInt64)
def i64TruncSatF32S (a : UInt32) : UInt64 :=
  let x := IEEE754.saturate IEEE754.binary32 a.toNat (-9223372036854775808) 9223372036854775807
  x.toInt64.toUInt64
def i64TruncF32U (a : UInt32) : Option UInt64 :=
  (IEEE754.truncBounded IEEE754.binary32 a.toNat (0) 18446744073709551615).map
    (fun x => x.toNat.toUInt64)
def i64TruncSatF32U (a : UInt32) : UInt64 :=
  let x := IEEE754.saturate IEEE754.binary32 a.toNat (0) 18446744073709551615
  x.toNat.toUInt64

def f64IsNaN (a : UInt64) : Bool := IEEE754.isNaN IEEE754.binary64 a.toNat
def f64Abs (a : UInt64) : UInt64 := a &&& 0x7fffffffffffffff
def f64Neg (a : UInt64) : UInt64 := a ^^^ 0x8000000000000000
def f64Copysign (a b : UInt64) : UInt64 := (a &&& 0x7fffffffffffffff) ||| (b &&& 0x8000000000000000)
def f64Add (a b : UInt64) : UInt64 := (IEEE754.add IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Sub (a b : UInt64) : UInt64 := (IEEE754.sub IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Mul (a b : UInt64) : UInt64 := (IEEE754.mul IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Div (a b : UInt64) : UInt64 := (IEEE754.div IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Min (a b : UInt64) : UInt64 := (IEEE754.minimum IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Max (a b : UInt64) : UInt64 := (IEEE754.maximum IEEE754.binary64 a.toNat b.toNat).toUInt64
def f64Sqrt (a : UInt64) : UInt64 := (IEEE754.sqrt IEEE754.binary64 a.toNat).toUInt64
def f64Ceil (a : UInt64) : UInt64 :=
  (IEEE754.roundIntegral IEEE754.binary64 .towardPositive a.toNat).toUInt64
def f64Floor (a : UInt64) : UInt64 :=
  (IEEE754.roundIntegral IEEE754.binary64 .towardNegative a.toNat).toUInt64
def f64Trunc (a : UInt64) : UInt64 :=
  (IEEE754.roundIntegral IEEE754.binary64 .towardZero a.toNat).toUInt64
def f64Nearest (a : UInt64) : UInt64 :=
  (IEEE754.roundIntegral IEEE754.binary64 .nearestEven a.toNat).toUInt64
def f64Eq (a b : UInt64) : Bool := IEEE754.eq IEEE754.binary64 a.toNat b.toNat
def f64Lt (a b : UInt64) : Bool := IEEE754.lt IEEE754.binary64 a.toNat b.toNat
def f64Gt (a b : UInt64) : Bool := IEEE754.lt IEEE754.binary64 b.toNat a.toNat
def f64Le (a b : UInt64) : Bool := IEEE754.le IEEE754.binary64 a.toNat b.toNat
def f64Ge (a b : UInt64) : Bool := IEEE754.le IEEE754.binary64 b.toNat a.toNat
def f64Ne (a b : UInt64) : Bool := !(f64Eq a b)

def f64ConvertI32S (a : UInt32) : UInt64 :=
  (IEEE754.ofInt IEEE754.binary64 a.toInt32.toInt).toUInt64
def f64ConvertI32U (a : UInt32) : UInt64 :=
  (IEEE754.ofInt IEEE754.binary64 (a.toNat : Int)).toUInt64
def f64ConvertI64S (a : UInt64) : UInt64 :=
  (IEEE754.ofInt IEEE754.binary64 a.toInt64.toInt).toUInt64
def f64ConvertI64U (a : UInt64) : UInt64 :=
  (IEEE754.ofInt IEEE754.binary64 (a.toNat : Int)).toUInt64

def i32TruncF64S (a : UInt64) : Option UInt32 :=
  (IEEE754.truncBounded IEEE754.binary64 a.toNat (-2147483648) 2147483647).map
    (fun x => x.toInt32.toUInt32)
def i32TruncSatF64S (a : UInt64) : UInt32 :=
  let x := IEEE754.saturate IEEE754.binary64 a.toNat (-2147483648) 2147483647
  x.toInt32.toUInt32
def i32TruncF64U (a : UInt64) : Option UInt32 :=
  (IEEE754.truncBounded IEEE754.binary64 a.toNat (0) 4294967295).map
    (fun x => x.toNat.toUInt32)
def i32TruncSatF64U (a : UInt64) : UInt32 :=
  let x := IEEE754.saturate IEEE754.binary64 a.toNat (0) 4294967295
  x.toNat.toUInt32
def i64TruncF64S (a : UInt64) : Option UInt64 :=
  (IEEE754.truncBounded IEEE754.binary64 a.toNat (-9223372036854775808) 9223372036854775807).map
    (fun x => x.toInt64.toUInt64)
def i64TruncSatF64S (a : UInt64) : UInt64 :=
  let x := IEEE754.saturate IEEE754.binary64 a.toNat (-9223372036854775808) 9223372036854775807
  x.toInt64.toUInt64
def i64TruncF64U (a : UInt64) : Option UInt64 :=
  (IEEE754.truncBounded IEEE754.binary64 a.toNat (0) 18446744073709551615).map
    (fun x => x.toNat.toUInt64)
def i64TruncSatF64U (a : UInt64) : UInt64 :=
  let x := IEEE754.saturate IEEE754.binary64 a.toNat (0) 18446744073709551615
  x.toNat.toUInt64

def f64PromoteF32 (a : UInt32) : UInt64 :=
  (IEEE754.convert IEEE754.binary32 IEEE754.binary64 a.toNat).toUInt64
def f32DemoteF64 (a : UInt64) : UInt32 :=
  (IEEE754.convert IEEE754.binary64 IEEE754.binary32 a.toNat).toUInt32

end Wasm

namespace Wasm.Simd

abbrev V128 := BitVec 128

inductive Shape where
  | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
deriving Repr, DecidableEq, Inhabited

def Shape.laneBits : Shape → Nat
  | .i8x16 => 8
  | .i16x8 => 16
  | .i32x4 => 32
  | .i64x2 => 64
  | .f32x4 => 32
  | .f64x2 => 64

def Shape.laneCount : Shape → Nat
  | .i8x16 => 16
  | .i16x8 => 8
  | .i32x4 => 4
  | .i64x2 => 2
  | .f32x4 => 4
  | .f64x2 => 2

def getLane (bits idx : Nat) (v : V128) : Nat :=
  (v.toNat >>> (idx * bits)) % 2 ^ bits

def toLanes (bits : Nat) (v : V128) : List Nat :=
  (List.range (128 / bits)).map fun i => getLane bits i v

def ofLanes (bits : Nat) (lanes : List Nat) : V128 :=
  BitVec.ofNat 128 <|
    (lanes.zipIdx.map fun (x, i) => (x % 2 ^ bits) <<< (i * bits)).foldl (· ||| ·) 0

def setLane (bits idx : Nat) (v : V128) (x : Nat) : V128 :=
  ofLanes bits ((toLanes bits v).set idx x)

def mapLanes (bits : Nat) (f : Nat → Nat) (v : V128) : V128 :=
  ofLanes bits ((toLanes bits v).map f)

def zipLanes (bits : Nat) (f : Nat → Nat → Nat) (a b : V128) : V128 :=
  ofLanes bits (List.zipWith f (toLanes bits a) (toLanes bits b))

def sx (bits n : Nat) : Int :=
  if n ≥ 2 ^ (bits - 1) then (n : Int) - (2 ^ bits : Nat) else (n : Int)

def toU (bits : Nat) (i : Int) : Nat :=
  (i % (2 ^ bits : Nat)).toNat

def satS (bits : Nat) (i : Int) : Nat :=
  let lo : Int := -(2 ^ (bits - 1) : Nat)
  let hi : Int := (2 ^ (bits - 1) : Nat) - 1
  toU bits (max lo (min hi i))

def satU (bits : Nat) (i : Int) : Nat :=
  let hi : Int := (2 ^ bits : Nat) - 1
  (max 0 (min hi i)).toNat

def boolLane (bits : Nat) (b : Bool) : Nat :=
  if b then 2 ^ bits - 1 else 0

inductive ICmp where
  | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
deriving Repr, DecidableEq, Inhabited

def ICmp.eval (bits : Nat) (op : ICmp) (a b : Nat) : Bool :=
  match op with
  | .eq  => a = b
  | .ne  => a ≠ b
  | .ltS => sx bits a < sx bits b
  | .ltU => a < b
  | .gtS => sx bits a > sx bits b
  | .gtU => a > b
  | .leS => sx bits a ≤ sx bits b
  | .leU => a ≤ b
  | .geS => sx bits a ≥ sx bits b
  | .geU => a ≥ b

inductive FCmp where
  | eq | ne | lt | gt | le | ge
deriving Repr, DecidableEq, Inhabited

def FCmp.eval32 (op : FCmp) (a b : UInt32) : Bool :=
  match op with
  | .eq => f32Eq a b | .ne => f32Ne a b
  | .lt => f32Lt a b | .gt => f32Gt a b
  | .le => f32Le a b | .ge => f32Ge a b

def FCmp.eval64 (op : FCmp) (a b : UInt64) : Bool :=
  match op with
  | .eq => f64Eq a b | .ne => f64Ne a b
  | .lt => f64Lt a b | .gt => f64Gt a b
  | .le => f64Le a b | .ge => f64Ge a b

private def f32LaneUn (f : UInt32 → UInt32) (n : Nat) : Nat :=
  (f (UInt32.ofNat n)).toNat
private def f64LaneUn (f : UInt64 → UInt64) (n : Nat) : Nat :=
  (f (UInt64.ofNat n)).toNat
private def f32LaneBin (f : UInt32 → UInt32 → UInt32) (a b : Nat) : Nat :=
  (f (UInt32.ofNat a) (UInt32.ofNat b)).toNat
private def f64LaneBin (f : UInt64 → UInt64 → UInt64) (a b : Nat) : Nat :=
  (f (UInt64.ofNat a) (UInt64.ofNat b)).toNat

def f32Pmin (a b : UInt32) : UInt32 := if f32Lt b a then b else a
def f32Pmax (a b : UInt32) : UInt32 := if f32Lt a b then b else a
def f64Pmin (a b : UInt64) : UInt64 := if f64Lt b a then b else a
def f64Pmax (a b : UInt64) : UInt64 := if f64Lt a b then b else a

inductive UnOp where
  | not
  | intAbs (sh : Shape) | intNeg (sh : Shape)
  | popcnt                                   -- i8x16 only
  | fAbs (sh : Shape) | fNeg (sh : Shape) | fSqrt (sh : Shape)
  | fCeil (sh : Shape) | fFloor (sh : Shape) | fTrunc (sh : Shape)
  | fNearest (sh : Shape)

  | extend (dst : Shape) (high : Bool) (signed : Bool)

  | extaddPairwise (dst : Shape) (signed : Bool)
  | i32x4TruncSatF32x4 (signed : Bool)
  | i32x4TruncSatF64x2Zero (signed : Bool)
  | f32x4ConvertI32x4 (signed : Bool)
  | f64x2ConvertLowI32x4 (signed : Bool)
  | f32x4DemoteF64x2Zero
  | f64x2PromoteLowF32x4
deriving Repr, DecidableEq, Inhabited

private def popcntNat : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcntNat ((n + 1) / 2)

def UnOp.eval (op : UnOp) (v : V128) : V128 :=
  match op with
  | .not => ~~~v
  | .intAbs sh =>
    let b := sh.laneBits
    mapLanes b (fun n => toU b (sx b n).natAbs) v
  | .intNeg sh =>
    let b := sh.laneBits
    mapLanes b (fun n => toU b (-(sx b n))) v
  | .popcnt => mapLanes 8 popcntNat v
  | .fAbs sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Abs) v
    | _      => mapLanes 32 (f32LaneUn f32Abs) v
  | .fNeg sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Neg) v
    | _      => mapLanes 32 (f32LaneUn f32Neg) v
  | .fSqrt sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Sqrt) v
    | _      => mapLanes 32 (f32LaneUn f32Sqrt) v
  | .fCeil sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Ceil) v
    | _      => mapLanes 32 (f32LaneUn f32Ceil) v
  | .fFloor sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Floor) v
    | _      => mapLanes 32 (f32LaneUn f32Floor) v
  | .fTrunc sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Trunc) v
    | _      => mapLanes 32 (f32LaneUn f32Trunc) v
  | .fNearest sh => match sh with
    | .f64x2 => mapLanes 64 (f64LaneUn f64Nearest) v
    | _      => mapLanes 32 (f32LaneUn f32Nearest) v
  | .extend dst high signed =>
    let db := dst.laneBits
    let sb := db / 2
    let cnt := 128 / db
    let src := toLanes sb v
    let lanes := (List.range cnt).map fun i =>
      let n := src.getD (i + if high then cnt else 0) 0
      if signed then toU db (sx sb n) else n
    ofLanes db lanes
  | .extaddPairwise dst signed =>
    let db := dst.laneBits
    let sb := db / 2
    let rd : Nat → Int := fun n => if signed then sx sb n else (n : Int)
    let src := toLanes sb v
    let lanes := (List.range (128 / db)).map fun i =>
      toU db (rd (src.getD (2 * i) 0) + rd (src.getD (2 * i + 1) 0))
    ofLanes db lanes
  | .i32x4TruncSatF32x4 signed =>
    mapLanes 32 (fun n =>
      let b := UInt32.ofNat n
      (if signed then i32TruncSatF32S b else i32TruncSatF32U b).toNat) v
  | .i32x4TruncSatF64x2Zero signed =>
    let src := toLanes 64 v
    let conv : Nat → Nat := fun n =>
      let b := UInt64.ofNat n
      (if signed then i32TruncSatF64S b else i32TruncSatF64U b).toNat
    ofLanes 32 [conv (src.getD 0 0), conv (src.getD 1 0), 0, 0]
  | .f32x4ConvertI32x4 signed =>
    mapLanes 32 (fun n =>
      let b := UInt32.ofNat n
      (if signed then f32ConvertI32S b else f32ConvertI32U b).toNat) v
  | .f64x2ConvertLowI32x4 signed =>
    let src := toLanes 32 v
    let conv : Nat → Nat := fun n =>
      let b := UInt32.ofNat n
      (if signed then f64ConvertI32S b else f64ConvertI32U b).toNat
    ofLanes 64 [conv (src.getD 0 0), conv (src.getD 1 0)]
  | .f32x4DemoteF64x2Zero =>
    let src := toLanes 64 v
    let conv : Nat → Nat := fun n => (f32DemoteF64 (UInt64.ofNat n)).toNat
    ofLanes 32 [conv (src.getD 0 0), conv (src.getD 1 0), 0, 0]
  | .f64x2PromoteLowF32x4 =>
    let src := toLanes 32 v
    let conv : Nat → Nat := fun n => (f64PromoteF32 (UInt32.ofNat n)).toNat
    ofLanes 64 [conv (src.getD 0 0), conv (src.getD 1 0)]

inductive BinOp where
  | and | andnot | or | xor
  | swizzle                                  -- i8x16
  | add (sh : Shape) | sub (sh : Shape) | mul (sh : Shape)
  | addSat (sh : Shape) (signed : Bool) | subSat (sh : Shape) (signed : Bool)
  | minI (sh : Shape) (signed : Bool) | maxI (sh : Shape) (signed : Bool)
  | avgrU (sh : Shape)
  | q15mulrSatS                              -- i16x8

  | extmul (dst : Shape) (high : Bool) (signed : Bool)
  | dot                                      -- i32x4.dot_i16x8_s
  | dotI8                                    -- i16x8.relaxed_dot_i8x16_i7x16_s

  | narrow (dst : Shape) (signed : Bool)
  | cmp (sh : Shape) (op : ICmp)
  | fcmp (sh : Shape) (op : FCmp)
  | fAdd (sh : Shape) | fSub (sh : Shape) | fMul (sh : Shape) | fDiv (sh : Shape)
  | fMin (sh : Shape) | fMax (sh : Shape) | fPmin (sh : Shape) | fPmax (sh : Shape)
deriving Repr, DecidableEq, Inhabited

def BinOp.eval (op : BinOp) (a b : V128) : V128 :=
  match op with
  | .and    => a &&& b
  | .andnot => a &&& ~~~b
  | .or     => a ||| b
  | .xor    => a ^^^ b
  | .swizzle =>
    let src := toLanes 8 a
    let idx := toLanes 8 b
    ofLanes 8 (idx.map fun i => if i < 16 then src.getD i 0 else 0)
  | .add sh => let n := sh.laneBits; zipLanes n (fun x y => (x + y) % 2 ^ n) a b
  | .sub sh => let n := sh.laneBits; zipLanes n (fun x y => (2 ^ n + x - y) % 2 ^ n) a b
  | .mul sh => let n := sh.laneBits; zipLanes n (fun x y => (x * y) % 2 ^ n) a b
  | .addSat sh signed =>
    let n := sh.laneBits
    if signed then zipLanes n (fun x y => satS n (sx n x + sx n y)) a b
    else zipLanes n (fun x y => satU n ((x : Int) + (y : Int))) a b
  | .subSat sh signed =>
    let n := sh.laneBits
    if signed then zipLanes n (fun x y => satS n (sx n x - sx n y)) a b
    else zipLanes n (fun x y => satU n ((x : Int) - (y : Int))) a b
  | .minI sh signed =>
    let n := sh.laneBits
    if signed then zipLanes n (fun x y => if sx n x ≤ sx n y then x else y) a b
    else zipLanes n (fun x y => min x y) a b
  | .maxI sh signed =>
    let n := sh.laneBits
    if signed then zipLanes n (fun x y => if sx n x ≥ sx n y then x else y) a b
    else zipLanes n (fun x y => max x y) a b
  | .avgrU sh =>
    let n := sh.laneBits
    zipLanes n (fun x y => (x + y + 1) / 2) a b
  | .q15mulrSatS =>
    zipLanes 16 (fun x y => satS 16 ((sx 16 x * sx 16 y + 2 ^ 14) >>> 15)) a b
  | .extmul dst high signed =>
    let db := dst.laneBits
    let sb := db / 2
    let cnt := 128 / db
    let off := if high then cnt else 0
    let rd : Nat → Int := fun n => if signed then sx sb n else (n : Int)
    let la := toLanes sb a
    let lb := toLanes sb b
    ofLanes db <| (List.range cnt).map fun i =>
      toU db (rd (la.getD (i + off) 0) * rd (lb.getD (i + off) 0))
  | .dot =>
    let la := toLanes 16 a
    let lb := toLanes 16 b
    ofLanes 32 <| (List.range 4).map fun i =>
      toU 32 (sx 16 (la.getD (2 * i) 0) * sx 16 (lb.getD (2 * i) 0)
            + sx 16 (la.getD (2 * i + 1) 0) * sx 16 (lb.getD (2 * i + 1) 0))
  | .dotI8 =>
    let la := toLanes 8 a
    let lb := toLanes 8 b
    ofLanes 16 <| (List.range 8).map fun i =>
      toU 16 (sx 8 (la.getD (2 * i) 0) * sx 8 (lb.getD (2 * i) 0)
            + sx 8 (la.getD (2 * i + 1) 0) * sx 8 (lb.getD (2 * i + 1) 0))
  | .narrow dst signed =>
    let db := dst.laneBits
    let sb := db * 2
    let conv : Nat → Nat := fun n =>
      if signed then satS db (sx sb n) else satU db (sx sb n)
    ofLanes db ((toLanes sb a).map conv ++ (toLanes sb b).map conv)
  | .cmp sh op =>
    let n := sh.laneBits
    zipLanes n (fun x y => boolLane n (op.eval n x y)) a b
  | .fcmp sh op => match sh with
    | .f64x2 => zipLanes 64 (fun x y =>
        boolLane 64 (op.eval64 (UInt64.ofNat x) (UInt64.ofNat y))) a b
    | _ => zipLanes 32 (fun x y =>
        boolLane 32 (op.eval32 (UInt32.ofNat x) (UInt32.ofNat y))) a b
  | .fAdd sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Add) a b
    | _      => zipLanes 32 (f32LaneBin f32Add) a b
  | .fSub sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Sub) a b
    | _      => zipLanes 32 (f32LaneBin f32Sub) a b
  | .fMul sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Mul) a b
    | _      => zipLanes 32 (f32LaneBin f32Mul) a b
  | .fDiv sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Div) a b
    | _      => zipLanes 32 (f32LaneBin f32Div) a b
  | .fMin sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Min) a b
    | _      => zipLanes 32 (f32LaneBin f32Min) a b
  | .fMax sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Max) a b
    | _      => zipLanes 32 (f32LaneBin f32Max) a b
  | .fPmin sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Pmin) a b
    | _      => zipLanes 32 (f32LaneBin f32Pmin) a b
  | .fPmax sh => match sh with
    | .f64x2 => zipLanes 64 (f64LaneBin f64Pmax) a b
    | _      => zipLanes 32 (f32LaneBin f32Pmax) a b

inductive TestOp where
  | anyTrue
  | allTrue (sh : Shape)
  | bitmask (sh : Shape)
deriving Repr, DecidableEq, Inhabited

def TestOp.eval (op : TestOp) (v : V128) : UInt32 :=
  match op with
  | .anyTrue => if v.toNat ≠ 0 then 1 else 0
  | .allTrue sh =>
    if (toLanes sh.laneBits v).all (· ≠ 0) then 1 else 0
  | .bitmask sh =>
    let n := sh.laneBits
    UInt32.ofNat <|
      ((toLanes n v).zipIdx.map fun (x, i) =>
        (if x ≥ 2 ^ (n - 1) then 1 else 0) <<< i).foldl (· ||| ·) 0

inductive ShiftOp where
  | shl (sh : Shape)
  | shrS (sh : Shape)
  | shrU (sh : Shape)
deriving Repr, DecidableEq, Inhabited

def ShiftOp.eval (op : ShiftOp) (v : V128) (count : UInt32) : V128 :=
  match op with
  | .shl sh =>
    let n := sh.laneBits
    let k := count.toNat % n
    mapLanes n (fun x => (x <<< k) % 2 ^ n) v
  | .shrU sh =>
    let n := sh.laneBits
    let k := count.toNat % n
    mapLanes n (fun x => x >>> k) v
  | .shrS sh =>
    let n := sh.laneBits
    let k := count.toNat % n
    mapLanes n (fun x => toU n (Int.shiftRight (sx n x) k)) v

def fma (sh : Shape) (neg : Bool) (a b c : V128) : V128 :=
  match sh with
  | .f64x2 =>
    ofLanes 64 <| List.zipWith (fun ab cc =>
        f64LaneBin f64Add (if neg then f64LaneUn f64Neg ab else ab) cc)
      (List.zipWith (f64LaneBin f64Mul) (toLanes 64 a) (toLanes 64 b))
      (toLanes 64 c)
  | _ =>
    ofLanes 32 <| List.zipWith (fun ab cc =>
        f32LaneBin f32Add (if neg then f32LaneUn f32Neg ab else ab) cc)
      (List.zipWith (f32LaneBin f32Mul) (toLanes 32 a) (toLanes 32 b))
      (toLanes 32 c)

def dot8 (a b : V128) : V128 :=
  let la := toLanes 8 a
  let lb := toLanes 8 b
  ofLanes 16 <| (List.range 8).map fun i =>
    toU 16 (sx 8 (la.getD (2 * i) 0) * sx 8 (lb.getD (2 * i) 0)
          + sx 8 (la.getD (2 * i + 1) 0) * sx 8 (lb.getD (2 * i + 1) 0))

def dotAdd (a b c : V128) : V128 :=
  let d := toLanes 16 (dot8 a b)
  let lc := toLanes 32 c
  ofLanes 32 <| (List.range 4).map fun i =>
    toU 32 (sx 16 (d.getD (2 * i) 0) + sx 16 (d.getD (2 * i + 1) 0)
          + sx 32 (lc.getD i 0))

def splat (sh : Shape) (x : Nat) : V128 :=
  ofLanes sh.laneBits (List.replicate sh.laneCount x)

def shuffle (idx : List Nat) (a b : V128) : V128 :=
  let lanes := toLanes 8 a ++ toLanes 8 b
  ofLanes 8 (idx.map fun i => lanes.getD i 0)

end Wasm.Simd

namespace Wasm

structure Mem where
  pages : Nat
  bytes : Nat → UInt8
deriving Inhabited

instance : Repr Mem where
  reprPrec m _ := s!"Mem(pages={m.pages})"

def Mem.empty (pages : Nat) : Mem :=
  { pages, bytes := fun _ => 0 }

def Mem.read8 (m : Mem) (a : UInt32) : UInt8 :=
  m.bytes a.toNat

def Mem.read32 (m : Mem) (a : UInt32) : UInt32 :=
  let b0 : UInt32 := (m.bytes a.toNat).toUInt32
  let b1 : UInt32 := (m.bytes (a.toNat + 1)).toUInt32
  let b2 : UInt32 := (m.bytes (a.toNat + 2)).toUInt32
  let b3 : UInt32 := (m.bytes (a.toNat + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def Mem.write8 (m : Mem) (a : UInt32) (v : UInt8) : Mem :=
  { m with bytes := fun i => if i = a.toNat then v else m.bytes i }

def Mem.write32 (m : Mem) (a : UInt32) (v : UInt32) : Mem :=
  let n := a.toNat
  let b0 : UInt8 := (v &&& 0xFF).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& 0xFF).toUInt8
  { m with bytes := fun i =>
      if i = n then b0
      else if i = n + 1 then b1
      else if i = n + 2 then b2
      else if i = n + 3 then b3
      else m.bytes i }

def Mem.read16 (m : Mem) (a : UInt32) : UInt32 :=
  let b0 : UInt32 := (m.bytes a.toNat).toUInt32
  let b1 : UInt32 := (m.bytes (a.toNat + 1)).toUInt32
  b0 ||| (b1 <<< 8)

def Mem.read64 (m : Mem) (a : UInt32) : UInt64 :=
  let b0 : UInt64 := (m.bytes a.toNat).toUInt64
  let b1 : UInt64 := (m.bytes (a.toNat + 1)).toUInt64
  let b2 : UInt64 := (m.bytes (a.toNat + 2)).toUInt64
  let b3 : UInt64 := (m.bytes (a.toNat + 3)).toUInt64
  let b4 : UInt64 := (m.bytes (a.toNat + 4)).toUInt64
  let b5 : UInt64 := (m.bytes (a.toNat + 5)).toUInt64
  let b6 : UInt64 := (m.bytes (a.toNat + 6)).toUInt64
  let b7 : UInt64 := (m.bytes (a.toNat + 7)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

def Mem.write16 (m : Mem) (a : UInt32) (v : UInt32) : Mem :=
  let n := a.toNat
  let b0 : UInt8 := (v &&& 0xFF).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  { m with bytes := fun i =>
      if i = n then b0
      else if i = n + 1 then b1
      else m.bytes i }

def Mem.write64 (m : Mem) (a : UInt32) (v : UInt64) : Mem :=
  let n := a.toNat
  let b0 : UInt8 := (v &&& 0xFF).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& 0xFF).toUInt8
  let b4 : UInt8 := ((v >>> 32) &&& 0xFF).toUInt8
  let b5 : UInt8 := ((v >>> 40) &&& 0xFF).toUInt8
  let b6 : UInt8 := ((v >>> 48) &&& 0xFF).toUInt8
  let b7 : UInt8 := ((v >>> 56) &&& 0xFF).toUInt8
  { m with bytes := fun i =>
      if i = n then b0
      else if i = n + 1 then b1
      else if i = n + 2 then b2
      else if i = n + 3 then b3
      else if i = n + 4 then b4
      else if i = n + 5 then b5
      else if i = n + 6 then b6
      else if i = n + 7 then b7
      else m.bytes i }

def Mem.fill (m : Mem) (offset len : Nat) (val : UInt8) : Mem :=
  { m with bytes := fun i =>
      if offset ≤ i ∧ i < offset + len then val
      else m.bytes i }

def Mem.copy (m : Mem) (dst src len : Nat) : Mem :=
  { m with bytes := fun i =>
      if dst ≤ i ∧ i < dst + len then m.bytes (src + (i - dst))
      else m.bytes i }

def Mem.grow (m : Mem) (delta : UInt32) (cap : Nat) : Option (Mem × Nat) :=
  let cur := m.pages
  let newPages := cur + delta.toNat
  if newPages ≤ cap then some ({ m with pages := newPages }, cur)
  else none

def Mem.writeBytes (m : Mem) (offset : Nat) (data : List UInt8) : Mem :=
  let len := data.length
  { m with bytes := fun i =>
      if h : offset ≤ i ∧ i < offset + len then
        data[i - offset]'(by
          have : i - offset < len := by
            have := h.2; omega
          exact this)
      else m.bytes i }

def Mem.readBytes (m : Mem) (offset len : Nat) : List UInt8 :=
  (List.range len).map fun i => m.bytes (offset + i)

def Mem.writeBytesFrom (m : Mem) (dst : Nat) (src : List UInt8)
    (srcOff len : Nat) : Mem :=
  { m with bytes := fun i =>
      if dst ≤ i ∧ i < dst + len then
        (src[srcOff + (i - dst)]?).getD (m.bytes i)
      else m.bytes i }

inductive GcHeapType where
  | any | eq | i31 | structT | arrayT | noneT
  | func | noFunc | «extern» | noExtern
  | exn | noExn
  | concrete (typeIdx : Nat)
  | named (typeName : String)
deriving Repr, Inhabited, DecidableEq, BEq

inductive ValueType where
  | i32
  | i64
  | f32
  | f64
  | funcref
  | externref
  | v128
  | exnref

  | anyref

  | ref (nullable : Bool) (heap : GcHeapType)
deriving Repr, Inhabited, DecidableEq, BEq

inductive AnyRef where
  | i31    (n : UInt32)
  | struct (addr : Nat)
  | array  (addr : Nat)

  | host   (id : Nat)
deriving Repr, Inhabited, DecidableEq, BEq

inductive StorageType where
  | val    (vt : ValueType)
  | packed (bits : Nat)          -- 8 or 16
deriving Repr, Inhabited, DecidableEq, BEq

structure FieldType where
  storage : StorageType
  isMut   : Bool := false
deriving Repr, Inhabited, DecidableEq, BEq

inductive Value where
  | i32     (n : UInt32)
  | i64     (n : UInt64)

  | f32     (bits : UInt32)

  | f64     (bits : UInt64)

  | funcref (idx : Option Nat)

  | externref (idx : Option Nat)

  | v128 (bits : BitVec 128)

  | exnref (idx : Option Nat)

  | anyref (r : Option AnyRef)
deriving Repr, Inhabited, DecidableEq, BEq

def ValueType.zero : ValueType → Value
  | .i32       => .i32 0
  | .i64       => .i64 0
  | .f32       => .f32 0
  | .f64       => .f64 0
  | .funcref   => .funcref none
  | .externref => .externref none
  | .v128      => .v128 0
  | .exnref    => .exnref none
  | .anyref    => .anyref none
  | .ref _ heap =>
      match heap with
      | .func | .noFunc => .funcref none
      | .extern | .noExtern => .externref none
      | .exn | .noExn => .exnref none
      | _ => .anyref none

def StorageType.zero : StorageType → Value
  | .val vt    => vt.zero
  | .packed _  => .i32 0

def StorageType.byteSize : StorageType → Nat
  | .packed 8  => 1
  | .packed 16 => 2
  | .packed _  => 1
  | .val .i32  => 4
  | .val .i64  => 8
  | .val .f32  => 4
  | .val .f64  => 8
  | .val _     => 0

inductive GcObject where
  | struct (typeIdx : Nat) (fields : List Value)
  | array  (typeIdx : Nat) (elems : List Value)
deriving Repr, Inhabited

def GcObject.typeIdx : GcObject → Nat
  | .struct t _ => t
  | .array  t _ => t

def Value.scalarBitsFor? : Simd.Shape → Value → Option Nat
  | .i8x16, .i32 x => some x.toNat
  | .i16x8, .i32 x => some x.toNat
  | .i32x4, .i32 x => some x.toNat
  | .i64x2, .i64 x => some x.toNat
  | .f32x4, .f32 x => some x.toNat
  | .f64x2, .f64 x => some x.toNat
  | _,      _      => none

def Value.addrNat? : Value → Option Nat
  | .i32 a => some a.toNat
  | .i64 a => some a.toNat
  | _      => none

def Value.isNullRef? : Value → Option Bool
  | .funcref r   => some r.isNone
  | .externref r => some r.isNone
  | .exnref r    => some r.isNone
  | .anyref r    => some r.isNone
  | _            => none

def sizeValue (is64 : Bool) (n : Nat) : Value :=
  if is64 then .i64 (UInt64.ofNat n) else .i32 (UInt32.ofNat n)

structure Globals where
  globals : List Value := []
deriving Repr, Inhabited

inductive CatchClause where
  | catch (tag label : Nat)
  | catchRef (tag label : Nat)
  | catchAll (label : Nat)
  | catchAllRef (label : Nat)
deriving Repr, Inhabited, DecidableEq

inductive GcOp where
  | refNullAny (staticType : ValueType := .anyref)
  | refI31                                       -- ref.i31
  | i31GetS                                      -- i31.get_s
  | i31GetU                                      -- i31.get_u
  | refEq                                        -- ref.eq
  | anyConvertExtern                             -- any.convert_extern
  | externConvertAny                             -- extern.convert_any
  | refTest (nullable : Bool) (ht : GcHeapType)  -- ref.test (ref null? ht)
  | refCast (nullable : Bool) (ht : GcHeapType)  -- ref.cast (ref null? ht)
  | brOnCast     (label : Nat) (nullable : Bool) (ht : GcHeapType)
  | brOnCastFail (label : Nat) (nullable : Bool) (ht : GcHeapType)
  | structNew        (typeIdx : Nat)
  | structNewDefault (typeIdx : Nat)
  | structGet        (typeIdx fieldIdx : Nat)
  | structGetS       (typeIdx fieldIdx : Nat)
  | structGetU       (typeIdx fieldIdx : Nat)
  | structSet        (typeIdx fieldIdx : Nat)
  | arrayNew         (typeIdx : Nat)
  | arrayNewDefault  (typeIdx : Nat)
  | arrayNewFixed    (typeIdx n : Nat)
  | arrayGet         (typeIdx : Nat)
  | arrayGetS        (typeIdx : Nat)
  | arrayGetU        (typeIdx : Nat)
  | arraySet         (typeIdx : Nat)
  | arrayLen
  | arrayFill        (typeIdx : Nat)
  | arrayCopy        (dstType srcType : Nat)
  | arrayNewData     (typeIdx dataIdx : Nat)
  | arrayNewElem     (typeIdx elemIdx : Nat)
  | arrayInitData    (typeIdx dataIdx : Nat)
  | arrayInitElem    (typeIdx elemIdx : Nat)
deriving Repr, Inhabited, DecidableEq

inductive Instruction where
  | localGet : Nat → Instruction
  | localSet : Nat → Instruction

  | localTee : Nat → Instruction
  | const    : UInt32 → Instruction
  | constI64 : UInt64 → Instruction

  | globalGet : Nat → Instruction  -- global.get i: push globals[i]
  | globalSet : Nat → Instruction  -- global.set i: pop and write to globals[i]

  | add | sub | mul
  | divU | divS | remU | remS

  | eqz | eq | ne
  | ltU | ltS | gtU | gtS | leU | leS | geU | geS

  | and | or | xor
  | shl | shrU | shrS | rotl | rotr
  | clz | ctz | popcnt

  | addI64 | subI64 | mulI64
  | divUI64 | divSI64 | remUI64 | remSI64

  | eqzI64 | eqI64 | neI64
  | ltUI64 | ltSI64 | gtUI64 | gtSI64 | leUI64 | leSI64 | geUI64 | geSI64

  | andI64 | orI64 | xorI64
  | shlI64 | shrUI64 | shrSI64 | rotlI64 | rotrI64
  | clzI64 | ctzI64 | popcntI64

  | wrapI64
  | extendSI32 | extendUI32
  | extend8S   | extend16S
  | extend8SI64 | extend16SI64 | extend32SI64

  | f32Const : UInt32 → Instruction
  | f64Const : UInt64 → Instruction

  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
  | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign

  | f32Abs | f32Neg | f32Sqrt | f32Ceil | f32Floor | f32Trunc | f32Nearest
  | f64Abs | f64Neg | f64Sqrt | f64Ceil | f64Floor | f64Trunc | f64Nearest

  | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
  | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge

  | f32Load  : UInt32 → Instruction  -- f32.load:  4-byte load  → f32
  | f64Load  : UInt32 → Instruction  -- f64.load:  8-byte load  → f64
  | f32Store : UInt32 → Instruction  -- f32.store: 4-byte store
  | f64Store : UInt32 → Instruction  -- f64.store: 8-byte store

  | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
  | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U

  | i32TruncF32S | i32TruncF32U | i32TruncF64S | i32TruncF64U
  | i64TruncF32S | i64TruncF32U | i64TruncF64S | i64TruncF64U

  | i32TruncSatF32S | i32TruncSatF32U | i32TruncSatF64S | i32TruncSatF64U
  | i64TruncSatF32S | i64TruncSatF32U | i64TruncSatF64S | i64TruncSatF64U

  | f32DemoteF64 | f64PromoteF32
  | i32ReinterpretF32 | i64ReinterpretF64 | f32ReinterpretI32 | f64ReinterpretI64

  | block : (paramArity resultArity : Nat) → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | loop  : (paramArity resultArity : Nat) → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | iff   : (paramArity resultArity : Nat) → List Instruction → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | br      : Nat → Instruction
  | br_if   : Nat → Instruction
  | brTable : List Nat → Nat → Instruction
  | ret     : Instruction
  | call    : Nat → Instruction

  | returnCall : Nat → Instruction
  | returnCallIndirect : (typeIdx tableIdx : Nat) → Instruction

  | throwI : (tagIdx : Nat) → Instruction
  | throwRef : Instruction
  | tryTable : (paramArity resultArity : Nat) → List CatchClause →
               List Instruction →
               (paramTypes resultTypes : List ValueType := []) → Instruction

  | callRef : (typeIdx : Nat) → Instruction
  | returnCallRef : (typeIdx : Nat) → Instruction
  | refAsNonNull : Instruction
  | brOnNull : Nat → Instruction
  | brOnNonNull : Nat → Instruction

  | callIndirect : (typeIdx tableIdx : Nat) → Instruction

  | refNull   : (staticType : ValueType := .funcref) → Instruction
  | refNullExtern : (staticType : ValueType := .externref) → Instruction
  | refNullExn : (staticType : ValueType := .exnref) → Instruction
  | refFunc   : Nat → Instruction  -- ref.func i:    push a reference to function `i`
  | refIsNull : Instruction        -- ref.is_null:   pop a ref, push i32 1 if null else 0

  | gc : GcOp → Instruction

  | tableGet  : Nat → Instruction  -- table.get t
  | tableSize : Nat → Instruction  -- table.size t

  | tableSet  : Nat → Instruction

  | tableGrow : Nat → Instruction

  | tableFill : Nat → Instruction

  | tableCopy : (dstIdx srcIdx : Nat) → Instruction

  | tableInit : (tableIdx elemIdx : Nat) → Instruction

  | elemDrop : Nat → Instruction

  | load8U  : UInt32 → Instruction  -- i32.load8_u:  zero-extend 1 byte  → i32
  | load8S  : UInt32 → Instruction  -- i32.load8_s:  sign-extend 1 byte  → i32
  | load16U : UInt32 → Instruction  -- i32.load16_u: zero-extend 2 bytes → i32
  | load16S : UInt32 → Instruction  -- i32.load16_s: sign-extend 2 bytes → i32
  | load32  : UInt32 → Instruction  -- i32.load:     full 32-bit load     → i32

  | store8  : UInt32 → Instruction  -- i32.store8:  write low 1 byte
  | store16 : UInt32 → Instruction  -- i32.store16: write low 2 bytes
  | store32 : UInt32 → Instruction  -- i32.store:   write 4 bytes

  | load64  : UInt32 → Instruction  -- i64.load:  8-byte load  → i64
  | store64 : UInt32 → Instruction  -- i64.store: 8-byte store

  | load8UI64  : UInt32 → Instruction  -- i64.load8_u:  zero-extend 1 byte → i64
  | load8SI64  : UInt32 → Instruction  -- i64.load8_s:  sign-extend 1 byte → i64
  | load16UI64 : UInt32 → Instruction  -- i64.load16_u: zero-extend 2 bytes → i64
  | load16SI64 : UInt32 → Instruction  -- i64.load16_s: sign-extend 2 bytes → i64
  | load32UI64 : UInt32 → Instruction  -- i64.load32_u: zero-extend 4 bytes → i64
  | load32SI64 : UInt32 → Instruction  -- i64.load32_s: sign-extend 4 bytes → i64

  | store8I64  : UInt32 → Instruction  -- i64.store8:  write low 1 byte
  | store16I64 : UInt32 → Instruction  -- i64.store16: write low 2 bytes
  | store32I64 : UInt32 → Instruction  -- i64.store32: write low 4 bytes

  | memorySize : Instruction              -- memory.size: push current pages as i32
  | memoryGrow : Instruction              -- memory.grow: pop delta i32; on success

  | memoryFill : Instruction

  | memoryCopy : Instruction

  | memoryInit : Nat → Instruction

  | dataDrop : Nat → Instruction

  | memOp : (memIdx : Nat) → Instruction → Instruction

  | memoryCopyBetween : (dstMem srcMem : Nat) → Instruction

  | vConst   : BitVec 128 → Instruction       -- v128.const
  | vUnOp    : Simd.UnOp → Instruction        -- v128 → v128
  | vBinOp   : Simd.BinOp → Instruction       -- v128 v128 → v128
  | vBitselect : Instruction                  -- v128 v128 v128 → v128
  | vTestOp  : Simd.TestOp → Instruction      -- v128 → i32
  | vShiftOp : Simd.ShiftOp → Instruction     -- v128 i32 → v128
  | vSplat   : Simd.Shape → Instruction       -- scalar → v128
  | vExtractLane : Simd.Shape → (signed : Bool) → (lane : Nat) → Instruction
  | vReplaceLane : Simd.Shape → (lane : Nat) → Instruction
  | vShuffle : List Nat → Instruction         -- i8x16.shuffle (16 lane indices)
  | vFma : Simd.Shape → (neg : Bool) → Instruction  -- v128³ → v128
  | vDotAdd : Instruction                           -- v128³ → v128
  | v128Load  : UInt32 → Instruction          -- v128.load: 16-byte load
  | v128Store : UInt32 → Instruction          -- v128.store: 16-byte store
  | v128LoadExt : (srcBits : Nat) → (signed : Bool) → UInt32 → Instruction
  | v128LoadSplat : (bits : Nat) → UInt32 → Instruction
  | v128LoadZero : (bits : Nat) → UInt32 → Instruction
  | v128LoadLane  : (bits lane : Nat) → UInt32 → Instruction
  | v128StoreLane : (bits lane : Nat) → UInt32 → Instruction

  | drop

  | select (resultTypes : Option (List ValueType) := none)
  | nop
  | unreachable
deriving Repr

abbrev Program := List Instruction

structure Function where
  params  : List ValueType := []
  locals  : List ValueType := []
  body    : Program

  results : List ValueType := []

  typeIdx : Option Nat := none
deriving Repr, Inhabited

@[inline] def Function.numParams (f : Function) : Nat := f.params.length
structure Export where
  name    : String
  funcIdx : Nat
deriving Repr, Inhabited, DecidableEq

structure DataSegment where
  offset : Option UInt32
  bytes  : List UInt8

  memIdx : Nat := 0

  offsetType : Option ValueType := none

  offsetExprPresent : Bool := false

  offsetExpr : Program := []
deriving Repr, Inhabited

structure MemDecl where
  pagesMin : UInt32
  pagesMax : Option UInt32 := none
  data     : List DataSegment := []

  is64     : Bool := false
deriving Repr, Inhabited

structure GlobalDecl where
  init : Value

  declaredType : Option ValueType := none

  isMut : Bool := true

  sourceInit : Option Program := none

  initExpr : Program := []
deriving Repr, Inhabited

structure FuncType where
  params  : List ValueType := []
  results : List ValueType := []
deriving Repr, Inhabited, DecidableEq, BEq

inductive CompositeType where
  | func   (sig : FuncType)
  | struct (fields : List FieldType)
  | array  (elem : FieldType)
deriving Repr, Inhabited, DecidableEq, BEq

structure GcTypeDef where
  comp  : CompositeType

  sourceName : Option String := none
  super : Option Nat := none

  «final» : Bool := true

  recGroup : Option Nat := none
deriving Repr, Inhabited

structure TableDecl where
  min      : Nat
  max      : Option Nat := none
  elemType : ValueType  := .funcref

  is64     : Bool := false
deriving Repr, Inhabited

structure ImportDecl where
  «module» : String
  name     : String
  params   : List ValueType := []
  results  : List ValueType := []
deriving Repr, Inhabited, DecidableEq

structure ElementSegment where
  tableIdx : Option Nat := none
  offset   : Option Nat := none

  offsetType : Option ValueType := none
  offsetExprPresent : Bool := false

  elemType : Option ValueType := none

  declarative : Bool := false
  funcs    : List (Option Nat) := []

  exprs    : List Program := []

  offsetExpr : Program := []
deriving Repr, Inhabited

def ElementSegment.plainValues (segment : ElementSegment) : List Value :=
  if segment.elemType == some .externref then
    segment.funcs.map Value.externref
  else
    segment.funcs.map Value.funcref

structure Module where
  funcs    : List Function
  exports  : List Export := []
  memory   : Option MemDecl := none

  extraMemories : List MemDecl := []

  dataWithoutMemory : Bool := false
  globals  : List GlobalDecl := []

  imports  : List ImportDecl := []

  startFunc : Option Nat := none

  types    : List FuncType := []

  gcTypes  : List GcTypeDef := []

  tables   : List TableDecl := []
  elements : List ElementSegment := []

  importedGlobals  : List (String × String) := []
  importedTables   : List (String × String) := []
  importedMemories : List (String × String) := []
  importedTags     : List (String × String) := []

  globalExports : List (String × Nat) := []
  tableExports  : List (String × Nat) := []
  memoryExports : List (String × Nat) := []
  tagExports    : List (String × Nat) := []

  tags : List FuncType := []
deriving Repr, Inhabited

abbrev TableInst : Type := List Value

structure Store (α : Type) where
  globals         : Globals

  globalIds       : List Nat := []

  functionIds     : List Nat := []
  mem             : Mem

  extraMems       : List Mem := []

  memoryCaps      : List Nat := []

  memoryIds       : List Nat := []
  dataSegments    : List (Option (List UInt8)) := []

  tables          : List TableInst := []

  tableIds        : List Nat := []

  elementSegments : List (Option (List (Option Nat))) := []

  elementValues   : List (Option (List Value)) := []

  tagIds          : List Nat := []

  exns            : List (Nat × List Value) := []

  gcHeap          : List GcObject := []
  host            : α
deriving Repr

def listSetAt (l : List α) (i : Nat) (v : α) : List α :=
  match l, i with
  | [],     _     => []
  | _::xs, 0      => v :: xs
  | x::xs, i + 1  => x :: listSetAt xs i v

def listWriteAt (l : List α) (off : Nat) (vs : List α) : List α :=
  match vs, off with
  | [], _ => l
  | v :: vs', 0     => match l with
    | []      => []
    | _ :: xs => v :: listWriteAt xs 0 vs'
  | _,        i + 1 => match l with
    | []      => []
    | x :: xs => x :: listWriteAt xs i vs

def Module.memoryHardCap : Nat := 65536

def Module.memoriesWithinLimit (m : Module) : Bool :=
  (m.memory.toList ++ m.extraMemories).all fun decl =>
    decl.pagesMin.toNat ≤ Module.memoryHardCap

def Module.tableHardCap : Nat := 1_000_000

def Module.initialStore [Inhabited α] (m : Module) : Store α :=
  let globals : Globals := { globals := m.globals.map (·.init) }
  let applySegs (segs : List DataSegment) (idx : Nat) (m0 : Mem) : Mem :=
    segs.foldl
      (fun acc seg => match seg.offset with
        | some off =>
          if seg.memIdx = idx && seg.offsetExpr.isEmpty then
            if off.toNat + seg.bytes.length ≤ acc.pages * 65536 then
              acc.writeBytes off.toNat seg.bytes
            else acc
          else acc
        | none     => acc)
      m0
  let allSegs : List DataSegment := match m.memory with
    | some decl => decl.data
    | none      => []
  let (mem, dataSegments) : Mem × List (Option (List UInt8)) :=
    match m.memory with
    | none      => (Mem.empty 0, [])
    | some decl =>
      let mem : Mem := applySegs decl.data 0 (Mem.empty decl.pagesMin.toNat)
      let dataSegments : List (Option (List UInt8)) :=
        decl.data.map fun seg => match seg.offset with
          | some _ => none           -- active: auto-dropped after init
          | none   => some seg.bytes -- passive: available to memory.init
      (mem, dataSegments)
  let extraMems : List Mem := m.extraMemories.zipIdx.map fun (decl, i) =>
    applySegs allSegs (i + 1) (Mem.empty decl.pagesMin.toNat)
  let baseTables : List TableInst :=
    m.tables.map fun td => (List.replicate td.min td.elemType.zero : TableInst)
  let tables : List TableInst := m.elements.foldl
    (fun acc seg =>
      match seg.tableIdx, seg.offset with
      | some t, some off =>
        if seg.offsetExpr.isEmpty then
          match acc[t]? with
          | some tbl =>
            if off + seg.plainValues.length ≤ tbl.length then
              listSetAt acc t (listWriteAt tbl off seg.plainValues)
            else acc
          | none     => acc
        else acc
      | _, _ => acc)
    baseTables
  let elementSegments : List (Option (List (Option Nat))) :=
    m.elements.map fun seg =>
      if seg.declarative then none
      else match seg.offset with
        | some _ => none         -- active: auto-dropped
        | none   => some seg.funcs
  let elementValues : List (Option (List Value)) :=
    m.elements.map fun seg =>
      if seg.declarative then none
      else match seg.offset with
        | some _ => none
        | none =>
          if seg.exprs.isEmpty then
            some seg.plainValues
          else some []
  let memoryCaps : List Nat :=
    (m.memory.toList ++ m.extraMemories).map fun decl =>
      match decl.pagesMax with
      | some n => Nat.min n.toNat Module.memoryHardCap
      | none => Module.memoryHardCap
  let memoryIds := List.range memoryCaps.length
  let tableIds := List.range tables.length
  let tagIds := List.range m.tags.length
  let globalIds := List.range globals.globals.length
  let functionIds := List.range (m.imports.length + m.funcs.length)
  { globals, globalIds, functionIds, mem, extraMems, memoryCaps, memoryIds, dataSegments, tables,
    tableIds, elementSegments, elementValues, tagIds, host := default }

def Module.memoryCap (m : Module) : Nat :=
  match m.memory with
  | some d =>
    match d.pagesMax with
    | some n => Nat.min n.toNat Module.memoryHardCap
    | none   => Module.memoryHardCap
  | none => Module.memoryHardCap

def Module.memIs64 (m : Module) : Bool :=
  match m.memory with
  | some d => d.is64
  | none   => false

def Module.tableIs64 (m : Module) (t : Nat) : Bool :=
  match m.tables[t]? with
  | some td => td.is64
  | none    => false

def Module.funcSig? (m : Module) (i : Nat) : Option FuncType :=
  match m.imports[i]? with
  | some imp => some { params := imp.params, results := imp.results }
  | none     =>
    match m.funcs[i - m.imports.length]? with
    | some f => some { params := f.params, results := f.results }
    | none   => none

def Module.funcTypeIdx? (m : Module) (i : Nat) : Option Nat :=
  match m.imports[i]? with
  | some _ => none
  | none   => (m.funcs[i - m.imports.length]?).bind (·.typeIdx)

def Module.gcRecGroup (m : Module) (x : Nat) : List Nat :=
  match m.gcTypes[x]? with
  | some { recGroup := some g, .. } =>
    (List.range m.gcTypes.length).filter fun i =>
      match m.gcTypes[i]? with
      | some d => d.recGroup == some g
      | none   => false
  | _ => [x]

private def gcHeapTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : GcHeapType → GcHeapType → Bool
  | .concrete a, .concrete b => typeEquiv a b
  | a, b => a == b

private def gcValueTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : ValueType → ValueType → Bool
  | .ref nullableA heapA, .ref nullableB heapB =>
      nullableA == nullableB && gcHeapTypeEquivWith typeEquiv heapA heapB
  | a, b => a == b

private def gcStorageTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : StorageType → StorageType → Bool
  | .val a, .val b => gcValueTypeEquivWith typeEquiv a b
  | .packed a, .packed b => a == b
  | _, _ => false

private def gcFieldTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) (a b : FieldType) : Bool :=
  a.isMut == b.isMut &&
  gcStorageTypeEquivWith typeEquiv a.storage b.storage

private def gcCompositeEquivWith
    (typeEquiv : Nat → Nat → Bool) : CompositeType → CompositeType → Bool
  | .func a, .func b =>
      a.params.length == b.params.length &&
      (a.params.zip b.params).all fun (x, y) =>
        gcValueTypeEquivWith typeEquiv x y
      &&
      a.results.length == b.results.length &&
      (a.results.zip b.results).all fun (x, y) =>
        gcValueTypeEquivWith typeEquiv x y
  | .struct a, .struct b =>
      a.length == b.length &&
      (a.zip b).all fun (x, y) => gcFieldTypeEquivWith typeEquiv x y
  | .array a, .array b => gcFieldTypeEquivWith typeEquiv a b
  | _, _ => false

def Module.gcTypeEquiv (m : Module) (a b : Nat) : Bool :=
  let rec go (fuel : Nat) (a b : Nat) : Bool :=
    a == b ||
    (let ga := m.gcRecGroup a
     let gb := m.gcRecGroup b
     ga.length == gb.length &&
     ga.idxOf a == gb.idxOf b &&
     (ga.zip gb).all fun (x, y) =>
       match m.gcTypes[x]?, m.gcTypes[y]? with
       | some dx, some dy =>
         dx.final == dy.final &&
         gcCompositeEquivWith
           (fun px py =>
             match ga.idxOf? px, gb.idxOf? py with
             | some i, some j => i == j
             | none, none =>
                 match fuel with
                 | 0 => false
                 | f + 1 => go f px py
             | _, _ => false)
           dx.comp dy.comp &&
         (match dx.super, dy.super with
          | none, none => true
          | some px, some py =>
            (match ga.idxOf? px, gb.idxOf? py with
             | some i, some j => i == j
             | none, none =>
               (match fuel with
                | 0     => false
                | f + 1 => go f px py)
             | _, _ => false)
          | _, _ => false)
       | _, _ => false)
  go m.gcTypes.length a b

def Module.gcTypeSubtype (m : Module) (a b : Nat) : Bool :=
  let rec go (fuel x : Nat) : Bool :=
    if m.gcTypeEquiv x b then true
    else match fuel with
      | 0      => false
      | f + 1  => match m.gcTypes[x]? with
        | some d => match d.super with
          | some p => go f p
          | none   => false
        | none   => false
  go m.gcTypes.length a

def Module.indirectCallTypeOk (m : Module) (fid typeIdx : Nat)
    (fn ty : FuncType) : Bool :=
  match m.funcTypeIdx? fid with
  | some src => m.gcTypeSubtype src typeIdx
  | none => fn.params == ty.params && fn.results == ty.results

def Module.gcComposite? (m : Module) (i : Nat) : Option CompositeType :=
  (m.gcTypes[i]?).map (·.comp)

def Module.structFields? (m : Module) (i : Nat) : Option (List FieldType) :=
  match m.gcComposite? i with
  | some (.struct fs) => some fs
  | _                 => none

def Module.structField? (m : Module) (i f : Nat) : Option FieldType :=
  (m.structFields? i).bind (·[f]?)

def Module.arrayElem? (m : Module) (i : Nat) : Option FieldType :=
  match m.gcComposite? i with
  | some (.array ft) => some ft
  | _                => none

def Module.tableCap (m : Module) (t : Nat) : Nat :=
  match m.tables[t]? with
  | some td =>
    match td.max with
    | some n => Nat.min n Module.tableHardCap
    | none   => Module.tableHardCap
  | none => Module.tableHardCap

def Store.memoryCap (store : Store α) (m : Module) (index : Nat) : Nat :=
  (store.memoryCaps[index]?).getD <|
    if index = 0 then m.memoryCap
    else
      match m.extraMemories[index - 1]? with
      | some decl =>
        match decl.pagesMax with
        | some n => Nat.min n.toNat Module.memoryHardCap
        | none => Module.memoryHardCap
      | none => Module.memoryHardCap

structure Locals where
  params : List Value := []
  locals : List Value := []
  values : List Value := []
deriving Repr, Inhabited

def Function.toLocals (f : Function) (args : List Value) : Locals :=
  { params := args
    locals := f.locals.map ValueType.zero
    values := [] }

@[simp] def Locals.get (s : Locals) (i : Nat) : Option Value :=
  if i < s.params.length then s.params[i]?
  else if i < s.params.length + s.locals.length then s.locals[i - s.params.length]?
  else none

@[simp] def Locals.set? (s : Locals) (i : Nat) (v : Value) : Option Locals :=
  if i < s.params.length then some { s with params := s.params.set i v }
  else if i < s.params.length + s.locals.length then some { s with locals := s.locals.set (i - s.params.length) v }
  else none

inductive Continuation (α : Type) where
| Fallthrough : Store α → Locals → Continuation α
| Break       : Nat → Store α → Locals → Continuation α
| Return      : Store α → List Value → Continuation α

| Trap        : Store α → String → Continuation α
| Invalid     : String → Continuation α
| OutOfFuel   : Continuation α

| ReturnCall  : Nat → Store α → List Value → Continuation α

| Throwing    : Nat → List Value → Store α → Locals → Continuation α
deriving Repr

inductive Result (α : Type) where
  | Success   : List Value → Store α → Result α

  | Trap      : Store α → String → Result α
  | Invalid   : String → Result α
  | OutOfFuel : Result α

  | Thrown    : Nat → List Value → Store α → Result α
deriving Repr

inductive HostResult (α : Type) where

  | Return : List Value → Store α → HostResult α

  | Trap   : Store α → String → HostResult α

  | Throw  : Store α → Nat → List Value → HostResult α

structure HostFn (α : Type) where
  params  : List ValueType := []
  results : List ValueType := []
  invoke  : Store α → List Value → HostResult α

structure HostEnv (α : Type) where
  funcs : List (HostFn α) := []

  foreignFuncs : List (HostFn α) := []

instance : Inhabited (HostEnv α) := ⟨{}⟩

abbrev HostContract (α : Type) := Store α → List Value → HostResult α → Prop

structure HostSpec (α : Type) where
  contracts : List (HostContract α) := []

def clz32 : Nat → UInt32 → Nat
  | 0, _ => 32
  | k + 1, a => if a &&& 0x80000000 ≠ 0 then 32 - (k + 1) else clz32 k (a <<< 1)

def ctz32 : Nat → UInt32 → Nat
  | 0, _ => 32
  | k + 1, a => if a &&& 1 ≠ 0 then 32 - (k + 1) else ctz32 k (a >>> 1)

def popcnt32 : Nat → UInt32 → Nat → Nat
  | 0, _, acc => acc
  | k + 1, a, acc => popcnt32 k (a >>> 1) (acc + (a &&& 1).toNat)

def clz64 : Nat → UInt64 → Nat
  | 0, _ => 64
  | k + 1, a => if a &&& 0x8000000000000000 ≠ 0 then 64 - (k + 1) else clz64 k (a <<< 1)

def ctz64 : Nat → UInt64 → Nat
  | 0, _ => 64
  | k + 1, a => if a &&& 1 ≠ 0 then 64 - (k + 1) else ctz64 k (a >>> 1)

def popcnt64 : Nat → UInt64 → Nat → Nat
  | 0, _, acc => acc
  | k + 1, a, acc => popcnt64 k (a >>> 1) (acc + (a &&& 1).toNat)

def signExtend (n : Nat) (bits : Nat) : Int :=
  let half := 2 ^ (bits - 1)
  let bound := 2 ^ bits
  if n ≥ half then (n : Int) - (bound : Int) else (n : Int)

def GcHeapType.inAnyHierarchy : GcHeapType → Bool
  | .any | .eq | .i31 | .structT | .arrayT | .noneT | .concrete _ => true
  | _ => false

def AnyRef.matchesHeap (m : Module) (st : Store α) (ht : GcHeapType) : AnyRef → Bool
  | .host _ => ht == .any
  | .i31 _ => match ht with
    | .any | .eq | .i31 => true
    | _ => false
  | .struct addr => match ht with
    | .any | .eq | .structT => true
    | .concrete t => match st.gcHeap[addr]? with
      | some obj => m.gcTypeSubtype obj.typeIdx t
      | none     => false
    | _ => false
  | .array addr => match ht with
    | .any | .eq | .arrayT => true
    | .concrete t => match st.gcHeap[addr]? with
      | some obj => m.gcTypeSubtype obj.typeIdx t
      | none     => false
    | _ => false

def gcRefMatches (m : Module) (st : Store α) (nullable : Bool)
    (ht : GcHeapType) : Value → Bool
  | .anyref none      => nullable && ht.inAnyHierarchy
  | .anyref (some r)  => r.matchesHeap m st ht
  | .funcref none     =>
    nullable &&
    (ht == .func || ht == .noFunc ||
     (match ht with
      | .concrete t => match m.gcComposite? t with
        | some (.func _) => true
        | _ => false
      | _ => false))
  | .funcref (some f) => match ht with
    | .func       => true
    | .concrete t =>
      (match m.funcTypeIdx? f with
       | some src => m.gcTypeSubtype src t
       | none     => match m.funcSig? f, m.gcComposite? t with
         | some fn, some (.func ty) => fn == ty
         | _, _ => false)
    | _ => false
  | .externref none   => nullable && (ht == .extern || ht == .noExtern)
  | .externref (some _) => ht == .extern
  | _                 => false

def FieldType.pack (ft : FieldType) (v : Value) : Value :=
  match ft.storage, v with
  | .packed 8,  .i32 x => .i32 (x &&& 0xff)
  | .packed 16, .i32 x => .i32 (x &&& 0xffff)
  | _,          _      => v

def FieldType.readS (ft : FieldType) (v : Value) : Value :=
  match ft.storage, v with
  | .packed 8,  .i32 x => .i32 (if x &&& 0x80 ≠ 0 then x ||| 0xffffff00 else x)
  | .packed 16, .i32 x => .i32 (if x &&& 0x8000 ≠ 0 then x ||| 0xffff0000 else x)
  | _,          _      => v

def readBytesLE (bytes : List UInt8) (off n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + (bytes[off + i]?.getD 0).toNat * 2 ^ (8 * i)) 0

def readStorageLE (storage : StorageType) (bytes : List UInt8) (off : Nat) : Value :=
  let n := readBytesLE bytes off storage.byteSize
  match storage with
  | .packed _ => .i32 (UInt32.ofNat n)
  | .val .i32 => .i32 (UInt32.ofNat n)
  | .val .i64 => .i64 (UInt64.ofNat n)
  | .val .f32 => .f32 (UInt32.ofNat n)
  | .val .f64 => .f64 (UInt64.ofNat n)
  | .val _    => .i32 0

def evalConstRef : Program → Option Value
  | [.refFunc f]                 => some (.funcref (some f))
  | [.refNull _]                 => some (.funcref none)
  | [.refNullExtern _]           => some (.externref none)
  | [.refNullExn _]              => some (.exnref none)
  | [.gc (.refNullAny _)]        => some (.anyref none)
  | [.const n]                   => some (.i32 n)
  | [.constI64 n]                => some (.i64 n)
  | [.const n, .gc .refI31]      => some (.anyref (some (.i31 (n &&& 0x7fffffff))))
  | _                            => none

def ElementSegment.values (seg : ElementSegment) : List Value :=
  if seg.exprs.isEmpty then seg.plainValues
  else seg.exprs.map (fun e => (evalConstRef e).getD (.anyref none))

def externInternalBase : Nat := 2 ^ 64

def AnyRef.toExternId : AnyRef → Nat
  | .host id => id
  | .i31 value => externInternalBase + 3 * value.toNat
  | .struct address => externInternalBase + 3 * address + 1
  | .array address => externInternalBase + 3 * address + 2

def anyRefOfExternId (id : Nat) : AnyRef :=
  if id < externInternalBase then .host id
  else
    let encoded := id - externInternalBase
    match encoded % 3 with
    | 0 => .i31 ((encoded / 3).toUInt32 &&& 0x7fffffff)
    | 1 => .struct (encoded / 3)
    | _ => .array (encoded / 3)

def execGcOp (m : Module) (st : Store α) (s : Locals) : GcOp → Continuation α
  | .refNullAny _ =>
      .Fallthrough st { s with values := .anyref none :: s.values }
  | .refI31 => match s.values with
    | .i32 x :: vs =>
      .Fallthrough st { s with values := .anyref (some (.i31 (x &&& 0x7fffffff))) :: vs }
    | _ => .Invalid "refI31: ill-shaped operand stack"
  | .i31GetU => match s.values with
    | .anyref (some (.i31 n)) :: vs =>
      .Fallthrough st { s with values := .i32 n :: vs }
    | .anyref none :: _ => .Trap st "null i31 reference"
    | _ => .Invalid "i31GetU: ill-shaped operand stack"
  | .i31GetS => match s.values with
    | .anyref (some (.i31 n)) :: vs =>
      let signed := if n &&& 0x40000000 ≠ 0 then n ||| 0x80000000 else n
      .Fallthrough st { s with values := .i32 signed :: vs }
    | .anyref none :: _ => .Trap st "null i31 reference"
    | _ => .Invalid "i31GetS: ill-shaped operand stack"
  | .refEq => match s.values with
    | .anyref a :: .anyref b :: vs =>
      .Fallthrough st { s with values := .i32 (if a == b then 1 else 0) :: vs }
    | _ => .Invalid "refEq: ill-shaped operand stack"
  | .anyConvertExtern => match s.values with
    | .externref none :: vs =>
      .Fallthrough st { s with values := .anyref none :: vs }
    | .externref (some id) :: vs =>
      .Fallthrough st
        { s with values := .anyref (some (anyRefOfExternId id)) :: vs }
    | _ => .Invalid "any.convert_extern: expected externref"
  | .externConvertAny => match s.values with
    | .anyref none :: vs =>
      .Fallthrough st { s with values := .externref none :: vs }
    | .anyref (some ref) :: vs =>
      .Fallthrough st
        { s with values := .externref (some ref.toExternId) :: vs }
    | _ => .Invalid "extern.convert_any: expected anyref"
  | .refTest nullable ht => match s.values with
    | v :: vs => match v with
      | .anyref _ | .funcref _ | .externref _ | .exnref _ =>
        .Fallthrough st
          { s with values := .i32 (if gcRefMatches m st nullable ht v then 1 else 0) :: vs }
      | _ => .Invalid "refTest: non-reference operand"
    | _ => .Invalid "refTest: ill-shaped operand stack"
  | .refCast nullable ht => match s.values with
    | v :: vs => match v with
      | .anyref _ | .funcref _ | .externref _ | .exnref _ =>
        if gcRefMatches m st nullable ht v then
          .Fallthrough st { s with values := v :: vs }
        else .Trap st "cast failure"
      | _ => .Invalid "refCast: non-reference operand"
    | _ => .Invalid "refCast: ill-shaped operand stack"
  | .brOnCast label nullable ht => match s.values with
    | v :: _ =>
      if gcRefMatches m st nullable ht v then .Break label st s else .Fallthrough st s
    | _ => .Invalid "brOnCast: ill-shaped operand stack"
  | .brOnCastFail label nullable ht => match s.values with
    | v :: _ =>
      if gcRefMatches m st nullable ht v then .Fallthrough st s else .Break label st s
    | _ => .Invalid "brOnCastFail: ill-shaped operand stack"
  | .structNew t => match m.structFields? t with
    | some fields =>
      let n := fields.length
      if s.values.length < n then .Invalid "structNew: operand stack underflow"
      else
        let args := (s.values.take n).reverse
        let packed := (fields.zip args).map (fun (ft, v) => ft.pack v)
        .Fallthrough { st with gcHeap := st.gcHeap ++ [.struct t packed] }
          { s with values := .anyref (some (.struct st.gcHeap.length)) :: s.values.drop n }
    | none => .Invalid "structNew: not a struct type"
  | .structNewDefault t => match m.structFields? t with
    | some fields =>
      .Fallthrough
        { st with gcHeap := st.gcHeap ++ [.struct t (fields.map (·.storage.zero))] }
        { s with values := .anyref (some (.struct st.gcHeap.length)) :: s.values }
    | none => .Invalid "structNewDefault: not a struct type"
  | .structGet _ f => match s.values with
    | .anyref (some (.struct addr)) :: vs => match st.gcHeap[addr]? with
      | some (.struct _ fields) => match fields[f]? with
        | some v => .Fallthrough st { s with values := v :: vs }
        | none   => .Invalid "structGet: field index out of range"
      | _ => .Invalid "structGet: not a struct"
    | .anyref none :: _ => .Trap st "null structure reference"
    | _ => .Invalid "structGet: ill-shaped operand stack"
  | .structGetU _ f => match s.values with
    | .anyref (some (.struct addr)) :: vs => match st.gcHeap[addr]? with
      | some (.struct _ fields) => match fields[f]? with
        | some v => .Fallthrough st { s with values := v :: vs }
        | none   => .Invalid "structGetU: field index out of range"
      | _ => .Invalid "structGetU: not a struct"
    | .anyref none :: _ => .Trap st "null structure reference"
    | _ => .Invalid "structGetU: ill-shaped operand stack"
  | .structGetS t f => match s.values with
    | .anyref (some (.struct addr)) :: vs => match st.gcHeap[addr]? with
      | some (.struct _ fields) => match fields[f]?, m.structField? t f with
        | some v, some ft => .Fallthrough st { s with values := ft.readS v :: vs }
        | _, _ => .Invalid "structGetS: field index out of range"
      | _ => .Invalid "structGetS: not a struct"
    | .anyref none :: _ => .Trap st "null structure reference"
    | _ => .Invalid "structGetS: ill-shaped operand stack"
  | .structSet t f => match s.values with
    | val :: .anyref (some (.struct addr)) :: vs => match st.gcHeap[addr]? with
      | some (.struct ty fields) =>
        let pval := match m.structField? t f with | some ft => ft.pack val | none => val
        .Fallthrough { st with gcHeap := st.gcHeap.set addr (.struct ty (fields.set f pval)) }
          { s with values := vs }
      | _ => .Invalid "structSet: not a struct"
    | _ :: .anyref none :: _ => .Trap st "null structure reference"
    | _ => .Invalid "structSet: ill-shaped operand stack"
  | .arrayNew t => match s.values with
    | .i32 len :: init :: vs =>
      let pinit := match m.arrayElem? t with | some ft => ft.pack init | none => init
      .Fallthrough { st with gcHeap := st.gcHeap ++ [.array t (List.replicate len.toNat pinit)] }
        { s with values := .anyref (some (.array st.gcHeap.length)) :: vs }
    | _ => .Invalid "arrayNew: ill-shaped operand stack"
  | .arrayNewDefault t => match s.values with
    | .i32 len :: vs =>
      let z := match m.arrayElem? t with | some ft => ft.storage.zero | none => .i32 0
      .Fallthrough { st with gcHeap := st.gcHeap ++ [.array t (List.replicate len.toNat z)] }
        { s with values := .anyref (some (.array st.gcHeap.length)) :: vs }
    | _ => .Invalid "arrayNewDefault: ill-shaped operand stack"
  | .arrayNewFixed t n =>
    if s.values.length < n then .Invalid "arrayNewFixed: operand stack underflow"
    else
      let elems := (s.values.take n).reverse
      let pelems := match m.arrayElem? t with | some ft => elems.map ft.pack | none => elems
      .Fallthrough { st with gcHeap := st.gcHeap ++ [.array t pelems] }
        { s with values := .anyref (some (.array st.gcHeap.length)) :: s.values.drop n }
  | .arrayGet _ => match s.values with
    | .i32 idx :: .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array _ elems) => match elems[idx.toNat]? with
        | some v => .Fallthrough st { s with values := v :: vs }
        | none   => .Trap st "out of bounds array access"
      | _ => .Invalid "arrayGet: not an array"
    | _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayGet: ill-shaped operand stack"
  | .arrayGetU _ => match s.values with
    | .i32 idx :: .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array _ elems) => match elems[idx.toNat]? with
        | some v => .Fallthrough st { s with values := v :: vs }
        | none   => .Trap st "out of bounds array access"
      | _ => .Invalid "arrayGetU: not an array"
    | _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayGetU: ill-shaped operand stack"
  | .arrayGetS t => match s.values with
    | .i32 idx :: .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array _ elems) => match elems[idx.toNat]?, m.arrayElem? t with
        | some v, some ft => .Fallthrough st { s with values := ft.readS v :: vs }
        | _, _ => .Trap st "out of bounds array access"
      | _ => .Invalid "arrayGetS: not an array"
    | _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayGetS: ill-shaped operand stack"
  | .arraySet t => match s.values with
    | val :: .i32 idx :: .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array ty elems) =>
        if idx.toNat ≥ elems.length then .Trap st "out of bounds array access"
        else
          let pval := match m.arrayElem? t with | some ft => ft.pack val | none => val
          .Fallthrough { st with gcHeap := st.gcHeap.set addr (.array ty (elems.set idx.toNat pval)) }
            { s with values := vs }
      | _ => .Invalid "arraySet: not an array"
    | _ :: _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arraySet: ill-shaped operand stack"
  | .arrayLen => match s.values with
    | .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array _ elems) =>
        .Fallthrough st { s with values := .i32 (UInt32.ofNat elems.length) :: vs }
      | _ => .Invalid "arrayLen: not an array"
    | .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayLen: ill-shaped operand stack"
  | .arrayFill t => match s.values with
    | .i32 n :: val :: .i32 d :: .anyref (some (.array addr)) :: vs => match st.gcHeap[addr]? with
      | some (.array ty elems) =>
        if d.toNat + n.toNat > elems.length then .Trap st "out of bounds array access"
        else
          let pval := match m.arrayElem? t with | some ft => ft.pack val | none => val
          let elems' := (List.range elems.length).map fun i =>
            if d.toNat ≤ i && i < d.toNat + n.toNat then pval else elems[i]!
          .Fallthrough { st with gcHeap := st.gcHeap.set addr (.array ty elems') } { s with values := vs }
      | _ => .Invalid "arrayFill: not an array"
    | _ :: _ :: _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayFill: ill-shaped operand stack"
  | .arrayCopy _ _ => match s.values with
    | .i32 n :: .i32 srcD :: .anyref (some (.array srcAddr)) :: .i32 dstD
        :: .anyref (some (.array dstAddr)) :: vs =>
      match st.gcHeap[srcAddr]?, st.gcHeap[dstAddr]? with
      | some (.array _ srcElems), some (.array dty dstElems) =>
        if srcD.toNat + n.toNat > srcElems.length || dstD.toNat + n.toNat > dstElems.length then
          .Trap st "out of bounds array access"
        else
          let dstElems' := (List.range dstElems.length).map fun i =>
            if dstD.toNat ≤ i && i < dstD.toNat + n.toNat then srcElems[srcD.toNat + (i - dstD.toNat)]!
            else dstElems[i]!
          .Fallthrough { st with gcHeap := st.gcHeap.set dstAddr (.array dty dstElems') } { s with values := vs }
      | _, _ => .Invalid "arrayCopy: not an array"
    | .i32 _ :: .i32 _ :: .anyref none :: _ => .Trap st "null array reference"
    | .i32 _ :: .i32 _ :: _ :: .i32 _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayCopy: ill-shaped operand stack"
  | .arrayNewData t d => match s.values with
    | .i32 n :: .i32 off :: vs => match m.arrayElem? t, st.dataSegments[d]? with
      | some ft, some (some bytes) =>
        let sz := ft.storage.byteSize
        if off.toNat + n.toNat * sz > bytes.length then .Trap st "out of bounds memory access"
        else
          let elems := (List.range n.toNat).map fun i => readStorageLE ft.storage bytes (off.toNat + i * sz)
          .Fallthrough { st with gcHeap := st.gcHeap ++ [.array t elems] }
            { s with values := .anyref (some (.array st.gcHeap.length)) :: vs }
      | _, _ => .Trap st "out of bounds memory access"
    | _ => .Invalid "arrayNewData: ill-shaped operand stack"
  | .arrayInitData t d => match s.values with
    | .i32 n :: .i32 off :: .i32 dstD :: .anyref (some (.array addr)) :: vs =>
      match m.arrayElem? t, st.gcHeap[addr]?, st.dataSegments[d]? with
      | some ft, some (.array ty elems), some segment =>
        let sz := ft.storage.byteSize
        let bytes := segment.getD []
        if dstD.toNat + n.toNat > elems.length then
          .Trap st "out of bounds array access"
        else if off.toNat + n.toNat * sz > bytes.length then
          .Trap st "out of bounds memory access"
        else
          let elems' := (List.range elems.length).map fun i =>
            if dstD.toNat ≤ i && i < dstD.toNat + n.toNat then
              readStorageLE ft.storage bytes (off.toNat + (i - dstD.toNat) * sz)
            else elems[i]!
          .Fallthrough { st with gcHeap := st.gcHeap.set addr (.array ty elems') } { s with values := vs }
      | _, _, _ => .Trap st "out of bounds memory access"
    | _ :: _ :: _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayInitData: ill-shaped operand stack"
  | .arrayNewElem t e => match s.values with
    | .i32 n :: .i32 off :: vs =>
      match st.elementSegments[e]?, st.elementValues[e]? with
      | some status, some cached =>
        let refs := if status.isSome then cached.getD [] else []
        if off.toNat + n.toNat > refs.length then .Trap st "out of bounds table access"
        else
          let elems := (List.range n.toNat).map fun i => refs[off.toNat + i]!
          .Fallthrough { st with gcHeap := st.gcHeap ++ [.array t elems] }
            { s with values := .anyref (some (.array st.gcHeap.length)) :: vs }
      | _, _ => .Trap st "out of bounds table access"
    | _ => .Invalid "arrayNewElem: ill-shaped operand stack"
  | .arrayInitElem _ e => match s.values with
    | .i32 n :: .i32 off :: .i32 dstD :: .anyref (some (.array addr)) :: vs =>
      match st.gcHeap[addr]?, st.elementSegments[e]?, st.elementValues[e]? with
      | some (.array ty elems), some status, some cached =>
        let refs := if status.isSome then cached.getD [] else []
        if dstD.toNat + n.toNat > elems.length then
          .Trap st "out of bounds array access"
        else if off.toNat + n.toNat > refs.length then
          .Trap st "out of bounds table access"
        else
          let elems' := (List.range elems.length).map fun i =>
            if dstD.toNat ≤ i && i < dstD.toNat + n.toNat then refs[off.toNat + (i - dstD.toNat)]!
            else elems[i]!
          .Fallthrough { st with gcHeap := st.gcHeap.set addr (.array ty elems') } { s with values := vs }
      | _, _, _ => .Trap st "out of bounds table access"
    | _ :: _ :: _ :: .anyref none :: _ => .Trap st "null array reference"
    | _ => .Invalid "arrayInitElem: ill-shaped operand stack"
namespace SmallStep

inductive TrapReason where
  | unreachable
  | integerDivideByZero
  | integerOverflow
  | invalidConversionToInteger
  | outOfBoundsMemory
  | outOfBoundsTable
  | undefinedElement
  | uninitializedElement (index : Nat)
  | indirectCallTypeMismatch
  | nullReference
  | nullFunctionReference
  | nullExceptionReference
  | nullI31Reference
  | nullStructureReference
  | nullArrayReference
  | castFailure
  | outOfBoundsArray
  | uncaughtException (tag : Nat) (arguments : List Value)
  | host (message : String)

  | gc (message : String)
deriving Repr, Inhabited, DecidableEq, BEq

def TrapReason.message : TrapReason → String
  | .unreachable => "unreachable"
  | .integerDivideByZero => "integer divide by zero"
  | .integerOverflow => "integer overflow"
  | .invalidConversionToInteger => "invalid conversion to integer"
  | .outOfBoundsMemory => "out of bounds memory access"
  | .outOfBoundsTable => "out of bounds table access"
  | .undefinedElement => "undefined element"
  | .uninitializedElement index => s!"uninitialized element {index}"
  | .indirectCallTypeMismatch => "indirect call type mismatch"
  | .nullReference => "null reference"
  | .nullFunctionReference => "null function reference"
  | .nullExceptionReference => "null exception reference"
  | .nullI31Reference => "null i31 reference"
  | .nullStructureReference => "null structure reference"
  | .nullArrayReference => "null array reference"
  | .castFailure => "cast failure"
  | .outOfBoundsArray => "out of bounds array access"
  | .uncaughtException tag _ => s!"uncaught exception with tag {tag}"
  | .host message | .gc message => message

inductive AdministrativeStep where
  | finish
  | exitControl
  | returnFromFunction
  | returnFromCall
  | returnFromCallCrossInstance
  | callCrossInstance
  | unwindException
  | catchException
deriving Repr, Inhabited, DecidableEq, BEq

inductive StepKind where
  | instruction (instr : Instruction)
  | administrative (kind : AdministrativeStep)
  | host (functionIndex : Nat)
deriving Repr

structure ModuleInstanceId where
  id : Nat
deriving DecidableEq, Ord, Repr, BEq

inductive ResolvedImport (α : Type) where
  | host : HostFn α → ResolvedImport α
  | wasm : ModuleInstanceId → Nat → ResolvedImport α

structure ModuleInstance (α : Type) where
  module : Module
  host : HostEnv α
  resolvedImports : Array (ResolvedImport α) := #[]
deriving Inhabited

structure RuntimeEnv (α : Type) where
  instances : Array (ModuleInstance α)
  entry : ModuleInstanceId

@[reducible] def RuntimeEnv.currentInstance (re : RuntimeEnv α) : ModuleInstance α :=
  re.instances[re.entry.id]!

@[reducible] def RuntimeEnv.currentModule (re : RuntimeEnv α) : Module :=
  re.currentInstance.module

@[reducible] def RuntimeEnv.currentHost (re : RuntimeEnv α) : HostEnv α :=
  re.currentInstance.host

def foreignFunctionBase : Nat := 1 <<< 62

def isForeignFunctionIndex (importCount index : Nat) : Bool :=
  importCount ≤ index && foreignFunctionBase ≤ index

structure MachineStore (α : Type) where
  runtime : RuntimeEnv α
  wasm : Store α

inductive ControlKind where
  | block
  | loop
  | tryTable (catches : List CatchClause)
  | throwing (tag : Nat) (arguments : List Value)
deriving Repr, Inhabited, DecidableEq

structure ControlFrame where
  kind : ControlKind
  paramArity : Nat
  resultArity : Nat
  body : Program
  continuation : Program
  belowStack : List Value
deriving Repr

structure CallFrame where
  locals : Locals
  continuation : Program
  resultArity : Nat
  callerRemainder : List Value
  control : List ControlFrame
  returningInstance : ModuleInstanceId
deriving Repr

structure ThreadState (α : Type) where
  locals : Locals
  code : Program
  resultArity : Nat
  callerRemainder : List Value
  control : List ControlFrame := []
  calls : List CallFrame := []

inductive Expr (α : Type) where
  | running (thread : ThreadState α)
  | done (values : List Value)
  | trapped (reason : TrapReason)

inductive ObservableOutcome where
  | done (values : List Value)
  | trapped (reason : TrapReason)
  deriving BEq, Repr

structure Config (α : Type) where
  expr : Expr α
  store : MachineStore α

structure InternalError where
  message : String
deriving Repr, Inhabited, DecidableEq

private def gcTrapReasonOfMessage : String → TrapReason
  | "null i31 reference" => .nullI31Reference
  | "null structure reference" => .nullStructureReference
  | "null array reference" => .nullArrayReference
  | "cast failure" => .castFailure
  | "out of bounds array access" => .outOfBoundsArray
  | "out of bounds memory access" => .outOfBoundsMemory
  | "out of bounds table access" => .outOfBoundsTable
  | message => .gc message

private def returnedValues (thread : ThreadState α) : List Value :=
  thread.locals.values.take thread.resultArity ++ thread.callerRemainder

def resumeCaller (callee : ThreadState α) (caller : CallFrame)
    (calls : List CallFrame) : ThreadState α :=
  { locals :=
      { caller.locals with
        values :=
          callee.locals.values.take callee.resultArity ++ caller.locals.values }
    code := caller.continuation
    resultArity := caller.resultArity
    callerRemainder := caller.callerRemainder
    control := caller.control
    calls }

private def resumeExceptionCaller
    (throwingFrame : ControlFrame) (caller : CallFrame)
    (calls : List CallFrame) : ThreadState α :=
  { locals := caller.locals
    code := []
    resultArity := caller.resultArity
    callerRemainder := caller.callerRemainder
    control := throwingFrame :: caller.control
    calls }

def canonicalGlobalIndex (store : MachineStore α) : Nat → Nat
  | 0 => 0
  | index + 1 =>
    match store.wasm.globalIds[index + 1]? with
    | some id => (store.wasm.globalIds.findIdx? (· = id)).getD (index + 1)
    | none => index + 1

def globalAt? (store : MachineStore α) (index : Nat) : Option Value :=
  store.wasm.globals.globals[canonicalGlobalIndex store index]?

private def canonicalTagIndex (store : MachineStore α) (index : Nat) : Nat :=
  match store.wasm.tagIds[index]? with
  | some id => (store.wasm.tagIds.findIdx? (· = id)).getD index
  | none => index

private def setGlobal (store : MachineStore α) (index : Nat) (value : Value) :
    MachineStore α :=
  let index := canonicalGlobalIndex store index
  { store with wasm :=
      { store.wasm with globals :=
          { globals := store.wasm.globals.globals.set index value } } }

private def setMemory (store : MachineStore α) (memory : Mem) : MachineStore α :=
  { store with wasm := { store.wasm with mem := memory } }

private def rawMemoryAt? (store : MachineStore α) (index : Nat) : Option Mem :=
  if index = 0 then some store.wasm.mem
  else store.wasm.extraMems[index - 1]?

private def canonicalMemoryIndex (store : MachineStore α) (index : Nat) : Nat :=
  match store.wasm.memoryIds[index]? with
  | some id => (store.wasm.memoryIds.findIdx? (· = id)).getD index
  | none => index

def memoryAt? (store : MachineStore α) (index : Nat) : Option Mem :=
  rawMemoryAt? store (canonicalMemoryIndex store index)

def setMemoryAt
    (store : MachineStore α) (index : Nat) (memory : Mem) : MachineStore α :=
  let index := canonicalMemoryIndex store index
  if index = 0 then setMemory store memory
  else
    { store with wasm :=
        { store.wasm with
          extraMems := store.wasm.extraMems.set (index - 1) memory } }

private def enterIndexedMemory?
    (store : MachineStore α) (index : Nat) : Option (MachineStore α) :=
  match memoryAt? store index,
      store.runtime.currentModule.extraMemories[index - 1]? with
  | some memory, some declaration =>
      let selectedCap := store.wasm.memoryCap store.runtime.currentModule index
      let selectedId := store.wasm.memoryIds[index]?
      some
        { runtime :=
            { store.runtime with
              instances := store.runtime.instances.modify
                store.runtime.entry.id
                (fun inst => { inst with module := { inst.module with memory := some declaration } }) }
          wasm :=
            { store.wasm with
              mem := memory
              memoryCaps := [selectedCap]
              memoryIds := selectedId.toList } }
  | _, _ => none

private def leaveIndexedMemory
    (original stepped : MachineStore α) (index : Nat) : MachineStore α :=
  let restored : MachineStore α :=
    { runtime := original.runtime
      wasm :=
        { stepped.wasm with
          mem := original.wasm.mem
          memoryCaps := original.wasm.memoryCaps
          memoryIds := original.wasm.memoryIds
          extraMems := original.wasm.extraMems } }
  setMemoryAt restored index stepped.wasm.mem

private def resumeAfterIndexedMemory
    (rest : Program) (original : MachineStore α) (index : Nat)
    (config : Config α) : Config α :=
  let expr :=
    match config.expr with
    | .running thread => .running { thread with code := thread.code ++ rest }
    | .done values => .done values
    | .trapped reason => .trapped reason
  { expr, store := leaveIndexedMemory original config.store index }

private def isMemOp : Instruction → Bool
  | .memOp _ _ => true
  | _ => false

private def setDataSegments (store : MachineStore α)
    (segments : List (Option (List UInt8))) : MachineStore α :=
  { store with wasm := { store.wasm with dataSegments := segments } }

private def setTables (store : MachineStore α) (tables : List TableInst) :
    MachineStore α :=
  { store with wasm := { store.wasm with tables := tables } }

private def setElementSegments (store : MachineStore α)
    (segments : List (Option (List (Option Nat)))) : MachineStore α :=
  { store with wasm := { store.wasm with elementSegments := segments } }

def elementSegmentValues (store : MachineStore α) (elementIndex : Nat)
    (segmentState : Option (List (Option Nat))) : List Value :=
  match segmentState with
  | none => []
  | some _ =>
    (store.runtime.currentModule.elements[elementIndex]?.map
      ElementSegment.values).getD []

private def rotateLeft32 (value count : UInt32) : UInt32 :=
  let count := count % 32
  if count = 0 then value
  else (value <<< count) ||| (value >>> (32 - count))

private def rotateRight32 (value count : UInt32) : UInt32 :=
  let count := count % 32
  if count = 0 then value
  else (value >>> count) ||| (value <<< (32 - count))

private def rotateLeft64 (value count : UInt64) : UInt64 :=
  let count := count % 64
  if count = 0 then value
  else (value <<< count) ||| (value >>> (64 - count))

private def rotateRight64 (value count : UInt64) : UInt64 :=
  let count := count % 64
  if count = 0 then value
  else (value >>> count) ||| (value <<< (64 - count))

private def signedDiv32 (dividend divisor : UInt32) : UInt32 :=
  (Int32.ofInt
    (Int.tdiv dividend.toInt32.toInt divisor.toInt32.toInt)).toUInt32

private def signedRem32 (dividend divisor : UInt32) : UInt32 :=
  (Int32.ofInt
    (Int.tmod dividend.toInt32.toInt divisor.toInt32.toInt)).toUInt32

private def signedDiv64 (dividend divisor : UInt64) : UInt64 :=
  (Int64.ofInt
    (Int.tdiv dividend.toInt64.toInt divisor.toInt64.toInt)).toUInt64

private def signedRem64 (dividend divisor : UInt64) : UInt64 :=
  (Int64.ofInt
    (Int.tmod dividend.toInt64.toInt divisor.toInt64.toInt)).toUInt64

private def wrap64To32 (value : UInt64) : UInt32 :=
  UInt32.ofNat (value.toNat % 2 ^ 32)

private def extendSigned32To64 (value : UInt32) : UInt64 :=
  (Int64.ofInt value.toInt32.toInt).toUInt64

private def extendUnsigned32To64 (value : UInt32) : UInt64 :=
  UInt64.ofNat value.toNat

private def extend8To32 (value : UInt32) : UInt32 :=
  (Int32.ofInt (signExtend (value.toNat % 256) 8)).toUInt32

private def extend16To32 (value : UInt32) : UInt32 :=
  (Int32.ofInt (signExtend (value.toNat % 65536) 16)).toUInt32

private def extend8To64 (value : UInt64) : UInt64 :=
  (Int64.ofInt (signExtend (value.toNat % 256) 8)).toUInt64

private def extend16To64 (value : UInt64) : UInt64 :=
  (Int64.ofInt (signExtend (value.toNat % 65536) 16)).toUInt64

private def extend32To64 (value : UInt64) : UInt64 :=
  (Int64.ofInt (signExtend (value.toNat % 2 ^ 32) 32)).toUInt64

private def memoryAddress? : Value → Option (Nat × UInt32)
  | .i32 address => some (address.toNat, address)
  | .i64 address => some (address.toNat, address.toUInt32)
  | _ => none

def evalScalarFloat0? : Instruction → Option Value
  | .f32Const value => some (.f32 value)
  | .f64Const value => some (.f64 value)
  | _ => none

def evalScalarFloat1? : Instruction → Value → Option Value
  | .f32Abs, .f32 value => some (.f32 (f32Abs value))
  | .f32Neg, .f32 value => some (.f32 (f32Neg value))
  | .f32Sqrt, .f32 value => some (.f32 (f32Sqrt value))
  | .f32Ceil, .f32 value => some (.f32 (f32Ceil value))
  | .f32Floor, .f32 value => some (.f32 (f32Floor value))
  | .f32Trunc, .f32 value => some (.f32 (f32Trunc value))
  | .f32Nearest, .f32 value => some (.f32 (f32Nearest value))
  | .f64Abs, .f64 value => some (.f64 (f64Abs value))
  | .f64Neg, .f64 value => some (.f64 (f64Neg value))
  | .f64Sqrt, .f64 value => some (.f64 (f64Sqrt value))
  | .f64Ceil, .f64 value => some (.f64 (f64Ceil value))
  | .f64Floor, .f64 value => some (.f64 (f64Floor value))
  | .f64Trunc, .f64 value => some (.f64 (f64Trunc value))
  | .f64Nearest, .f64 value => some (.f64 (f64Nearest value))
  | .f32ConvertI32S, .i32 value => some (.f32 (f32ConvertI32S value))
  | .f32ConvertI32U, .i32 value => some (.f32 (f32ConvertI32U value))
  | .f32ConvertI64S, .i64 value => some (.f32 (f32ConvertI64S value))
  | .f32ConvertI64U, .i64 value => some (.f32 (f32ConvertI64U value))
  | .f64ConvertI32S, .i32 value => some (.f64 (f64ConvertI32S value))
  | .f64ConvertI32U, .i32 value => some (.f64 (f64ConvertI32U value))
  | .f64ConvertI64S, .i64 value => some (.f64 (f64ConvertI64S value))
  | .f64ConvertI64U, .i64 value => some (.f64 (f64ConvertI64U value))
  | .i32TruncSatF32S, .f32 value => some (.i32 (i32TruncSatF32S value))
  | .i32TruncSatF32U, .f32 value => some (.i32 (i32TruncSatF32U value))
  | .i32TruncSatF64S, .f64 value => some (.i32 (i32TruncSatF64S value))
  | .i32TruncSatF64U, .f64 value => some (.i32 (i32TruncSatF64U value))
  | .i64TruncSatF32S, .f32 value => some (.i64 (i64TruncSatF32S value))
  | .i64TruncSatF32U, .f32 value => some (.i64 (i64TruncSatF32U value))
  | .i64TruncSatF64S, .f64 value => some (.i64 (i64TruncSatF64S value))
  | .i64TruncSatF64U, .f64 value => some (.i64 (i64TruncSatF64U value))
  | .f32DemoteF64, .f64 value => some (.f32 (f32DemoteF64 value))
  | .f64PromoteF32, .f32 value => some (.f64 (f64PromoteF32 value))
  | .i32ReinterpretF32, .f32 value => some (.i32 value)
  | .i64ReinterpretF64, .f64 value => some (.i64 value)
  | .f32ReinterpretI32, .i32 value => some (.f32 value)
  | .f64ReinterpretI64, .i64 value => some (.f64 value)
  | _, _ => none

def evalScalarTrunc? :
    Instruction → Value → Option (Except TrapReason Value)
  | .i32TruncF32S, .f32 value =>
      some <| match i32TruncF32S value with
        | some result => .ok (.i32 result)
        | none => .error (if f32IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i32TruncF32U, .f32 value =>
      some <| match i32TruncF32U value with
        | some result => .ok (.i32 result)
        | none => .error (if f32IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i32TruncF64S, .f64 value =>
      some <| match i32TruncF64S value with
        | some result => .ok (.i32 result)
        | none => .error (if f64IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i32TruncF64U, .f64 value =>
      some <| match i32TruncF64U value with
        | some result => .ok (.i32 result)
        | none => .error (if f64IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i64TruncF32S, .f32 value =>
      some <| match i64TruncF32S value with
        | some result => .ok (.i64 result)
        | none => .error (if f32IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i64TruncF32U, .f32 value =>
      some <| match i64TruncF32U value with
        | some result => .ok (.i64 result)
        | none => .error (if f32IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i64TruncF64S, .f64 value =>
      some <| match i64TruncF64S value with
        | some result => .ok (.i64 result)
        | none => .error (if f64IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | .i64TruncF64U, .f64 value =>
      some <| match i64TruncF64U value with
        | some result => .ok (.i64 result)
        | none => .error (if f64IsNaN value then
            .invalidConversionToInteger else .integerOverflow)
  | _, _ => none

private def simdExtractLane
    (shape : Simd.Shape) (signed : Bool) (lane : Nat)
    (value : BitVec 128) : Value :=
  let laneValue := Simd.getLane shape.laneBits lane value
  match shape with
  | .i8x16 => .i32 (if signed then
      UInt32.ofNat (Simd.toU 32 (Simd.sx 8 laneValue))
    else UInt32.ofNat laneValue)
  | .i16x8 => .i32 (if signed then
      UInt32.ofNat (Simd.toU 32 (Simd.sx 16 laneValue))
    else UInt32.ofNat laneValue)
  | .i32x4 => .i32 (UInt32.ofNat laneValue)
  | .i64x2 => .i64 (UInt64.ofNat laneValue)
  | .f32x4 => .f32 (UInt32.ofNat laneValue)
  | .f64x2 => .f64 (UInt64.ofNat laneValue)

private def readV128 (memory : Mem) (address : UInt32) : BitVec 128 :=
  let lo := memory.read64 address
  let hi := memory.read64 (address + 8)
  BitVec.ofNat 128 (lo.toNat + hi.toNat * 2 ^ 64)

private def writeV128
    (memory : Mem) (address : UInt32) (value : BitVec 128) : Mem :=
  let lo := UInt64.ofNat (value.toNat % 2 ^ 64)
  let hi := UInt64.ofNat (value.toNat / 2 ^ 64)
  (memory.write64 address lo).write64 (address + 8) hi

private def readLaneNat (memory : Mem) (address : UInt32) (bits : Nat) : Nat :=
  match bits with
  | 8 => (memory.read8 address).toNat
  | 16 => (memory.read16 address).toNat
  | 32 => (memory.read32 address).toNat
  | _ => (memory.read64 address).toNat

private def writeLaneNat
    (memory : Mem) (address : UInt32) (bits value : Nat) : Mem :=
  match bits with
  | 8 => memory.write8 address (UInt8.ofNat value)
  | 16 => memory.write16 address (UInt32.ofNat value)
  | 32 => memory.write32 address (UInt32.ofNat value)
  | _ => memory.write64 address (UInt64.ofNat value)

private def loadV128Ext
    (memory : Mem) (address : UInt32) (srcBits : Nat) (signed : Bool) :
    BitVec 128 :=
  let word := memory.read64 address
  let dstBits := srcBits * 2
  let count := 64 / srcBits
  let lanes := (List.range count).map fun i =>
    let value := (word.toNat >>> (i * srcBits)) % 2 ^ srcBits
    if signed then Simd.toU dstBits (Simd.sx srcBits value) else value
  Simd.ofLanes dstBits lanes

def evalScalarFloat2? : Instruction → Value → Value → Option Value
  | .f32Add, .f32 lhs, .f32 rhs => some (.f32 (f32Add lhs rhs))
  | .f32Sub, .f32 lhs, .f32 rhs => some (.f32 (f32Sub lhs rhs))
  | .f32Mul, .f32 lhs, .f32 rhs => some (.f32 (f32Mul lhs rhs))
  | .f32Div, .f32 lhs, .f32 rhs => some (.f32 (f32Div lhs rhs))
  | .f32Min, .f32 lhs, .f32 rhs => some (.f32 (f32Min lhs rhs))
  | .f32Max, .f32 lhs, .f32 rhs => some (.f32 (f32Max lhs rhs))
  | .f32Copysign, .f32 lhs, .f32 rhs =>
      some (.f32 (f32Copysign lhs rhs))
  | .f64Add, .f64 lhs, .f64 rhs => some (.f64 (f64Add lhs rhs))
  | .f64Sub, .f64 lhs, .f64 rhs => some (.f64 (f64Sub lhs rhs))
  | .f64Mul, .f64 lhs, .f64 rhs => some (.f64 (f64Mul lhs rhs))
  | .f64Div, .f64 lhs, .f64 rhs => some (.f64 (f64Div lhs rhs))
  | .f64Min, .f64 lhs, .f64 rhs => some (.f64 (f64Min lhs rhs))
  | .f64Max, .f64 lhs, .f64 rhs => some (.f64 (f64Max lhs rhs))
  | .f64Copysign, .f64 lhs, .f64 rhs =>
      some (.f64 (f64Copysign lhs rhs))
  | .f32Eq, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Eq lhs rhs then 1 else 0))
  | .f32Ne, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Ne lhs rhs then 1 else 0))
  | .f32Lt, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Lt lhs rhs then 1 else 0))
  | .f32Gt, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Gt lhs rhs then 1 else 0))
  | .f32Le, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Le lhs rhs then 1 else 0))
  | .f32Ge, .f32 lhs, .f32 rhs =>
      some (.i32 (if f32Ge lhs rhs then 1 else 0))
  | .f64Eq, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Eq lhs rhs then 1 else 0))
  | .f64Ne, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Ne lhs rhs then 1 else 0))
  | .f64Lt, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Lt lhs rhs then 1 else 0))
  | .f64Gt, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Gt lhs rhs then 1 else 0))
  | .f64Le, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Le lhs rhs then 1 else 0))
  | .f64Ge, .f64 lhs, .f64 rhs =>
      some (.i32 (if f64Ge lhs rhs then 1 else 0))
  | _, _, _ => none

def branchTarget? (functionArity : Nat) : Nat → List ControlFrame → List Value →
    Option (Program × List ControlFrame × List Value)
  | 0, [], values => some ([], [], values.take functionArity)
  | _ + 1, [], _ => none
  | 0, frame :: outer, values =>
      let arity :=
        match frame.kind with
        | .block | .tryTable _ => frame.resultArity
        | .loop => frame.paramArity
        | .throwing _ _ => 0
      let values := values.take arity ++ frame.belowStack
      match frame.kind with
      | .block | .tryTable _ => some (frame.continuation, outer, values)
      | .loop => some (frame.body, frame :: outer, values)
      | .throwing _ _ => none
  | depth + 1, _ :: outer, values =>
      branchTarget? functionArity depth outer values

def matchingCatch? (tag : Nat) :
    List CatchClause → Option CatchClause
  | [] => none
  | clause :: clauses =>
      let doesMatch : Bool :=
        match clause with
        | .catch expected _ | .catchRef expected _ => expected == tag
        | .catchAll _ | .catchAllRef _ => true
      if doesMatch then some clause else matchingCatch? tag clauses

def catchLabel : CatchClause → Nat
  | .catch _ label | .catchRef _ label
  | .catchAll label | .catchAllRef label => label

def prepareCatch
    (tag : Nat) (arguments : List Value) (clause : CatchClause)
    (store : MachineStore α) : List Value × MachineStore α :=
  match clause with
  | .catch _ _ => (arguments, store)
  | .catchAll _ => ([], store)
  | .catchRef _ _ =>
      let index := store.wasm.exns.length
      (.exnref (some index) :: arguments,
        { store with
          wasm :=
            { store.wasm with
              exns := store.wasm.exns ++ [(tag, arguments)] } })
  | .catchAllRef _ =>
      let index := store.wasm.exns.length
      ([.exnref (some index)],
        { store with
          wasm :=
            { store.wasm with
              exns := store.wasm.exns ++ [(tag, arguments)] } })

private def stepPlainChecked?
    (config : Config α) : Except InternalError (Option (StepKind × Config α)) :=
  match config with
  | ⟨.done _, _⟩ | ⟨.trapped _, _⟩ => .ok none
  | ⟨.running thread, store⟩ =>
    match thread.code with
    | [] =>
      match thread.control with
      | throwingFrame :: handler :: outer =>
        match throwingFrame.kind with
        | .throwing tag arguments =>
          match handler.kind with
          | .tryTable catches =>
            match matchingCatch? tag catches with
            | some clause =>
              let (caughtValues, store') :=
                prepareCatch tag arguments clause store
              match branchTarget? thread.resultArity (catchLabel clause) outer
                  (caughtValues ++ handler.belowStack) with
              | some (code, control, values) =>
                .ok (some (.administrative .catchException,
                  ⟨.running
                    { thread with
                      locals := { thread.locals with values }
                      code
                      control },
                    store'⟩))
              | none =>
                .error ⟨s!"exception catch label {catchLabel clause} is invalid"⟩
            | none =>
              .ok (some (.administrative .unwindException,
                ⟨.running
                  { thread with control := throwingFrame :: outer }, store⟩))
          | .block | .loop =>
            .ok (some (.administrative .unwindException,
              ⟨.running
                { thread with control := throwingFrame :: outer }, store⟩))
          | .throwing _ _ =>
            .ok (some (.administrative .unwindException,
              ⟨.running
                { thread with control := throwingFrame :: outer }, store⟩))
        | _ =>
          .ok (some (.administrative .exitControl,
            ⟨.running
              { thread with
                locals :=
                  { thread.locals with
                    values :=
                      thread.locals.values.take throwingFrame.resultArity ++
                        throwingFrame.belowStack }
                code := throwingFrame.continuation
                control := handler :: outer },
              store⟩))
      | [throwingFrame] =>
        match throwingFrame.kind with
        | .throwing tag arguments =>
          match thread.calls with
          | caller :: calls =>
            .ok (some (.administrative .unwindException,
              ⟨.running
                (resumeExceptionCaller throwingFrame caller calls), store⟩))
          | [] =>
            .ok (some (.administrative .unwindException,
              ⟨.trapped (.uncaughtException tag arguments), store⟩))
        | _ =>
          .ok (some (.administrative .exitControl,
            ⟨.running
              { thread with
                locals :=
                  { thread.locals with
                    values :=
                      thread.locals.values.take throwingFrame.resultArity ++
                        throwingFrame.belowStack }
                code := throwingFrame.continuation
                control := [] },
              store⟩))
      | [] =>
        match thread.calls with
        | [] => .ok (some (.administrative .finish,
            ⟨.done (returnedValues thread), store⟩))
        | caller :: calls =>
          if caller.returningInstance = store.runtime.entry then
            .ok (some (.administrative .returnFromCall,
              ⟨.running (resumeCaller thread caller calls), store⟩))
          else
            .ok (some (.administrative .returnFromCallCrossInstance,
              ⟨.running (resumeCaller thread caller calls),
                { store with runtime :=
                    { store.runtime with entry := caller.returningInstance } }⟩))
    | instr :: rest =>
      let next (locals : Locals) (store' := store) :=
        .ok (some (.instruction instr,
          ⟨.running { thread with locals := locals, code := rest }, store'⟩))
      match instr with
      | .ret =>
        match thread.calls with
        | [] => .ok (some (.administrative .returnFromFunction,
            ⟨.done (returnedValues thread), store⟩))
        | caller :: calls =>
          if caller.returningInstance = store.runtime.entry then
            .ok (some (.administrative .returnFromCall,
              ⟨.running (resumeCaller thread caller calls), store⟩))
          else
            .ok (some (.administrative .returnFromCallCrossInstance,
              ⟨.running (resumeCaller thread caller calls),
                { store with runtime :=
                    { store.runtime with entry := caller.returningInstance } }⟩))
      | .block paramArity resultArity body _ _ =>
        let frame : ControlFrame :=
          { kind := .block, paramArity, resultArity, body,
            continuation := rest,
            belowStack := thread.locals.values.drop paramArity }
        .ok (some (.instruction instr,
          ⟨.running
            { thread with code := body, control := frame :: thread.control },
            store⟩))
      | .loop paramArity resultArity body _ _ =>
        let frame : ControlFrame :=
          { kind := .loop, paramArity, resultArity, body,
            continuation := rest,
            belowStack := thread.locals.values.drop paramArity }
        .ok (some (.instruction instr,
          ⟨.running
            { thread with code := body, control := frame :: thread.control },
            store⟩))
      | .tryTable paramArity resultArity catches body _ _ =>
        let frame : ControlFrame :=
          { kind := .tryTable catches, paramArity, resultArity, body,
            continuation := rest,
            belowStack := thread.locals.values.drop paramArity }
        .ok (some (.instruction instr,
          ⟨.running
            { thread with code := body, control := frame :: thread.control },
            store⟩))
      | .throwI tagIndex =>
        match store.runtime.currentModule.tags[tagIndex]? with
        | some tagType =>
          let count := tagType.params.length
          if thread.locals.values.length < count then
            .error ⟨"throw requires its tag arguments"⟩
          else
            let throwingFrame : ControlFrame :=
              { kind :=
                  .throwing (canonicalTagIndex store tagIndex)
                    (thread.locals.values.take count)
                paramArity := 0
                resultArity := 0
                body := []
                continuation := []
                belowStack := [] }
            .ok (some (.instruction instr,
              ⟨.running
                { thread with
                  locals :=
                    { thread.locals with
                      values := thread.locals.values.drop count }
                  code := []
                  control := throwingFrame :: thread.control },
                store⟩))
        | none => .error ⟨s!"tag index {tagIndex} is invalid"⟩
      | .throwRef =>
        match thread.locals.values with
        | .exnref none :: _ =>
          .ok (some (.instruction instr,
            ⟨.trapped .nullExceptionReference, store⟩))
        | .exnref (some exceptionIndex) :: values =>
          match store.wasm.exns[exceptionIndex]? with
          | some (tag, arguments) =>
            let throwingFrame : ControlFrame :=
              { kind := .throwing tag arguments
                paramArity := 0
                resultArity := 0
                body := []
                continuation := []
                belowStack := [] }
            .ok (some (.instruction instr,
              ⟨.running
                { thread with
                  locals := { thread.locals with values }
                  code := []
                  control := throwingFrame :: thread.control },
                store⟩))
          | none =>
            .error ⟨s!"exception index {exceptionIndex} is invalid"⟩
        | _ => .error ⟨"throw_ref requires an exception reference"⟩
      | .iff paramArity resultArity thenBody elseBody _ _ =>
        match thread.locals.values with
        | .i32 condition :: values =>
          let body := if condition ≠ 0 then thenBody else elseBody
          let frame : ControlFrame :=
            { kind := .block, paramArity, resultArity, body,
              continuation := rest,
              belowStack := values.drop paramArity }
          .ok (some (.instruction instr,
            ⟨.running
              { thread with locals := { thread.locals with values }, code := body, control := frame :: thread.control },
              store⟩))
        | _ => .error ⟨"if requires one i32 condition operand"⟩
      | .br depth =>
        match branchTarget? thread.resultArity depth thread.control
            thread.locals.values with
        | some (code, control, values) =>
          .ok (some (.instruction instr,
            ⟨.running
              { thread with locals := { thread.locals with values }, code, control },
              store⟩))
        | none => .error ⟨s!"branch depth {depth} is invalid"⟩
      | .br_if depth =>
        match thread.locals.values with
        | .i32 0 :: values =>
          next { thread.locals with values }
        | .i32 _ :: values =>
          match branchTarget? thread.resultArity depth thread.control values with
          | some (code, control, values) =>
            .ok (some (.instruction instr,
              ⟨.running
                { thread with locals := { thread.locals with values }, code, control },
                store⟩))
          | none => .error ⟨s!"branch depth {depth} is invalid"⟩
        | _ => .error ⟨"br_if requires one i32 condition operand"⟩
      | .brTable targets defaultTarget =>
        match thread.locals.values with
        | .i32 index :: values =>
          let depth := targets[index.toNat]?.getD defaultTarget
          match branchTarget? thread.resultArity depth thread.control values with
          | some (code, control, values) =>
            .ok (some (.instruction instr,
              ⟨.running
                { thread with
                  locals := { thread.locals with values }, code, control },
                store⟩))
          | none => .error ⟨s!"branch depth {depth} is invalid"⟩
        | _ => .error ⟨"br_table requires one i32 selector operand"⟩
      | .call functionIndex =>
        if functionIndex < store.runtime.currentModule.imports.length then
          match store.runtime.currentModule.imports[functionIndex]?,
              store.runtime.currentHost.funcs[functionIndex]? with
          | some imp, some hostFunction =>
            let hostArgs :=
              (thread.locals.values.take imp.params.length).reverse
            let remaining := thread.locals.values.drop imp.params.length
            match hostFunction.invoke store.wasm hostArgs with
            | .Return results wasm =>
              .ok (some (.host functionIndex,
                ⟨.running
                  { thread with
                    locals :=
                      { thread.locals with
                        values := results.take imp.results.length ++ remaining }
                    code := rest },
                  { store with wasm }⟩))
            | .Trap wasm message =>
              .ok (some (.host functionIndex,
                ⟨.trapped (.host message), { store with wasm }⟩))
            | .Throw wasm tag arguments =>
              let throwingFrame : ControlFrame :=
                { kind := .throwing tag arguments
                  paramArity := 0
                  resultArity := 0
                  body := []
                  continuation := []
                  belowStack := [] }
              .ok (some (.host functionIndex,
                ⟨.running
                  { thread with
                    locals := { thread.locals with values := remaining }
                    code := []
                    control := throwingFrame :: thread.control },
                  { store with wasm }⟩))
          | some imp, none =>
            match store.runtime.currentInstance.resolvedImports[functionIndex]? with
            | some (.wasm calleeId localIdx) =>
              match store.runtime.instances[calleeId.id]? with
              | none => .error ⟨s!"callCrossInstance: instance {calleeId.id} not found"⟩
              | some calleeInstance =>
                match calleeInstance.module.funcs[localIdx]? with
                | none => .error ⟨s!"callCrossInstance: function {localIdx} not found"⟩
                | some fn =>
                  let args := (thread.locals.values.take imp.params.length).reverse
                  let remaining := thread.locals.values.drop imp.params.length
                  let caller : CallFrame :=
                    { locals := { thread.locals with values := remaining }
                      continuation := rest
                      resultArity := thread.resultArity
                      callerRemainder := thread.callerRemainder
                      control := thread.control
                      returningInstance := store.runtime.entry }
                  .ok (some (.administrative .callCrossInstance,
                    ⟨.running
                      { locals := fn.toLocals args
                        code := fn.body
                        resultArity := fn.results.length
                        callerRemainder := []
                        control := []
                        calls := caller :: thread.calls },
                      { store with runtime :=
                          { store.runtime with entry := calleeId } }⟩))
            | _ => .error ⟨s!"unresolved import: index {functionIndex}"⟩
          | _, _ => .error ⟨s!"unresolved host function: index {functionIndex}"⟩
        else
          match store.runtime.currentModule.funcs[
              functionIndex - store.runtime.currentModule.imports.length]? with
          | none => .error ⟨s!"function index {functionIndex} is invalid"⟩
          | some fn =>
            let caller : CallFrame :=
              { locals :=
                  { thread.locals with
                    values := thread.locals.values.drop fn.numParams }
                continuation := rest
                resultArity := thread.resultArity
                callerRemainder := thread.callerRemainder
                control := thread.control
                returningInstance := store.runtime.entry }
            let calleeLocals :=
              fn.toLocals
                (thread.locals.values.take fn.numParams).reverse
            .ok (some (.instruction instr,
              ⟨.running
                { locals := calleeLocals
                  code := fn.body
                  resultArity := fn.results.length
                  callerRemainder := []
                  control := []
                  calls := caller :: thread.calls },
                store⟩))
      | .returnCall functionIndex =>
        if functionIndex < store.runtime.currentModule.imports.length then
          match store.runtime.currentModule.imports[functionIndex]?,
              store.runtime.currentHost.funcs[functionIndex]? with
          | some imp, some hostFunction =>
            let hostArgs :=
              (thread.locals.values.take imp.params.length).reverse
            match hostFunction.invoke store.wasm hostArgs with
            | .Return results wasm =>
              .ok (some (.host functionIndex,
                ⟨.running
                  { thread with
                    locals :=
                      { thread.locals with
                        values := results.take imp.results.length }
                    code := []
                    control := [] },
                  { store with wasm }⟩))
            | .Trap wasm message =>
              .ok (some (.host functionIndex,
                ⟨.trapped (.host message), { store with wasm }⟩))
            | .Throw wasm tag arguments =>
              let throwingFrame : ControlFrame :=
                { kind := .throwing tag arguments
                  paramArity := 0
                  resultArity := 0
                  body := []
                  continuation := []
                  belowStack := [] }
              .ok (some (.host functionIndex,
                ⟨.running
                  { thread with
                    locals := { thread.locals with values := [] }
                    code := []
                    control := [throwingFrame] },
                  { store with wasm }⟩))
          | _, _ => .error ⟨s!"unresolved host function: index {functionIndex}"⟩
        else
          match store.runtime.currentModule.funcs[
              functionIndex - store.runtime.currentModule.imports.length]? with
          | none => .error ⟨s!"function index {functionIndex} is invalid"⟩
          | some fn =>
            let calleeLocals :=
              fn.toLocals
                (thread.locals.values.take fn.numParams).reverse
            .ok (some (.instruction instr,
              ⟨.running
                { locals := calleeLocals
                  code := fn.body
                  resultArity := thread.resultArity
                  callerRemainder := thread.callerRemainder
                  control := []
                  calls := thread.calls },
                store⟩))
      | .callIndirect typeIndex tableIndex =>
        match thread.locals.values with
        | selector :: values =>
          match selector.addrNat?, store.wasm.tables[tableIndex]? with
          | some elementIndex, some table =>
            match table[elementIndex]? with
            | none =>
              .ok (some (.instruction instr,
                ⟨.trapped .undefinedElement, store⟩))
            | some (.funcref none) =>
              .ok (some (.instruction instr,
                ⟨.trapped (.uninitializedElement elementIndex), store⟩))
            | some (.funcref (some functionIndex)) =>
              if isForeignFunctionIndex
                  store.runtime.currentModule.imports.length functionIndex then
                let address := functionIndex - foreignFunctionBase
                match store.runtime.currentHost.foreignFuncs[address]?,
                    store.runtime.currentModule.types[typeIndex]? with
                | some hostFunction, some expected =>
                  if hostFunction.params == expected.params &&
                      hostFunction.results == expected.results then
                    let hostArgs :=
                      (values.take hostFunction.params.length).reverse
                    let remaining := values.drop hostFunction.params.length
                    match hostFunction.invoke store.wasm hostArgs with
                    | .Return results wasm =>
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals :=
                              { thread.locals with
                                values :=
                                  results.take hostFunction.results.length ++
                                    remaining }
                            code := rest },
                          { store with wasm }⟩))
                    | .Trap wasm message =>
                      .ok (some (.host functionIndex,
                        ⟨.trapped (.host message), { store with wasm }⟩))
                    | .Throw wasm tag arguments =>
                      let throwingFrame : ControlFrame :=
                        { kind := .throwing tag arguments
                          paramArity := 0
                          resultArity := 0
                          body := []
                          continuation := []
                          belowStack := [] }
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals := { thread.locals with values := remaining }
                            code := []
                            control := throwingFrame :: thread.control },
                          { store with wasm }⟩))
                  else
                    .ok (some (.instruction instr,
                      ⟨.trapped .indirectCallTypeMismatch, store⟩))
                | _, _ =>
                  .error ⟨"foreign indirect call has an invalid function or type index"⟩
              else if functionIndex < store.runtime.currentModule.imports.length then
                match store.runtime.currentModule.imports[functionIndex]?,
                    store.runtime.currentHost.funcs[functionIndex]?,
                    store.runtime.currentModule.funcSig? functionIndex,
                    store.runtime.currentModule.types[typeIndex]? with
                | some imp, some hostFunction, some signature, some expected =>
                  if store.runtime.currentModule.indirectCallTypeOk
                      functionIndex typeIndex signature expected = true then
                    let hostArgs := (values.take imp.params.length).reverse
                    let remaining := values.drop imp.params.length
                    match hostFunction.invoke store.wasm hostArgs with
                    | .Return results wasm =>
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals :=
                              { thread.locals with
                                values :=
                                  results.take imp.results.length ++ remaining }
                            code := rest },
                          { store with wasm }⟩))
                    | .Trap wasm message =>
                      .ok (some (.host functionIndex,
                        ⟨.trapped (.host message), { store with wasm }⟩))
                    | .Throw wasm tag arguments =>
                      let throwingFrame : ControlFrame :=
                        { kind := .throwing tag arguments
                          paramArity := 0
                          resultArity := 0
                          body := []
                          continuation := []
                          belowStack := [] }
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals := { thread.locals with values := remaining }
                            code := []
                            control := throwingFrame :: thread.control },
                          { store with wasm }⟩))
                  else
                    .ok (some (.instruction instr,
                      ⟨.trapped .indirectCallTypeMismatch, store⟩))
                | some imp, none, some signature, some expected =>
                  match store.runtime.currentInstance.resolvedImports[functionIndex]? with
                  | some (.wasm calleeId localIdx) =>
                    if store.runtime.currentModule.indirectCallTypeOk
                        functionIndex typeIndex signature expected = true then
                      match store.runtime.instances[calleeId.id]? with
                      | some calleeInstance =>
                        match calleeInstance.module.funcs[localIdx]? with
                        | some fn =>
                          let args := (values.take imp.params.length).reverse
                          let remaining := values.drop imp.params.length
                          let caller : CallFrame :=
                            { locals := { thread.locals with values := remaining }
                              continuation := rest
                              resultArity := thread.resultArity
                              callerRemainder := thread.callerRemainder
                              control := thread.control
                              returningInstance := store.runtime.entry }
                          .ok (some (.administrative .callCrossInstance,
                            ⟨.running
                              { locals := fn.toLocals args
                                code := fn.body
                                resultArity := fn.results.length
                                callerRemainder := []
                                control := []
                                calls := caller :: thread.calls },
                              { store with runtime :=
                                  { store.runtime with entry := calleeId } }⟩))
                        | none =>
                          .error ⟨s!"callIndirect cross-instance: function {localIdx} not found"⟩
                      | none =>
                        .error ⟨s!"callIndirect cross-instance: instance {calleeId.id} not found"⟩
                    else
                      .ok (some (.instruction instr,
                        ⟨.trapped .indirectCallTypeMismatch, store⟩))
                  | _ => .error ⟨s!"callIndirect: unresolved import {functionIndex}"⟩
                | _, _, _, _ =>
                  .error ⟨"indirect host call has an invalid function or type index"⟩
              else
                match store.runtime.currentModule.funcs[
                    functionIndex - store.runtime.currentModule.imports.length]?,
                    store.runtime.currentModule.funcSig? functionIndex,
                    store.runtime.currentModule.types[typeIndex]? with
                | some fn, some signature, some expected =>
                  if store.runtime.currentModule.indirectCallTypeOk
                      functionIndex typeIndex signature expected = true then
                    let caller : CallFrame :=
                      { locals :=
                          { thread.locals with
                            values := values.drop fn.numParams }
                        continuation := rest
                        resultArity := thread.resultArity
                        callerRemainder := thread.callerRemainder
                        control := thread.control
                        returningInstance := store.runtime.entry }
                    .ok (some (.instruction instr,
                      ⟨.running
                        { locals :=
                            fn.toLocals
                              (values.take fn.numParams).reverse
                          code := fn.body
                          resultArity := fn.results.length
                          callerRemainder := []
                          control := []
                          calls := caller :: thread.calls },
                        store⟩))
                  else
                    .ok (some (.instruction instr,
                      ⟨.trapped .indirectCallTypeMismatch, store⟩))
                | _, _, _ =>
                  .error ⟨"indirect call has an invalid function or type index"⟩
            | some _ => .error ⟨"indirect call requires a funcref table entry"⟩
          | none, _ => .error ⟨"call_indirect requires an integer selector"⟩
          | _, none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | [] => .error ⟨"call_indirect requires an integer selector"⟩
      | .returnCallIndirect typeIndex tableIndex =>
        match thread.locals.values with
        | selector :: values =>
          match selector.addrNat?, store.wasm.tables[tableIndex]? with
          | some elementIndex, some table =>
            match table[elementIndex]? with
            | none =>
              .ok (some (.instruction instr,
                ⟨.trapped .undefinedElement, store⟩))
            | some (.funcref none) =>
              .ok (some (.instruction instr,
                ⟨.trapped (.uninitializedElement elementIndex), store⟩))
            | some (.funcref (some functionIndex)) =>
              if functionIndex < store.runtime.currentModule.imports.length then
                match store.runtime.currentModule.imports[functionIndex]?,
                    store.runtime.currentHost.funcs[functionIndex]?,
                    store.runtime.currentModule.funcSig? functionIndex,
                    store.runtime.currentModule.types[typeIndex]? with
                | some imp, some hostFunction, some signature, some expected =>
                  if store.runtime.currentModule.indirectCallTypeOk
                      functionIndex typeIndex signature expected = true then
                    let hostArgs := (values.take imp.params.length).reverse
                    match hostFunction.invoke store.wasm hostArgs with
                    | .Return results wasm =>
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals :=
                              { thread.locals with
                                values := results.take imp.results.length }
                            code := []
                            control := [] },
                          { store with wasm }⟩))
                    | .Trap wasm message =>
                      .ok (some (.host functionIndex,
                        ⟨.trapped (.host message), { store with wasm }⟩))
                    | .Throw wasm tag arguments =>
                      let throwingFrame : ControlFrame :=
                        { kind := .throwing tag arguments
                          paramArity := 0
                          resultArity := 0
                          body := []
                          continuation := []
                          belowStack := [] }
                      .ok (some (.host functionIndex,
                        ⟨.running
                          { thread with
                            locals := { thread.locals with values := [] }
                            code := []
                            control := [throwingFrame] },
                          { store with wasm }⟩))
                  else
                    .ok (some (.instruction instr,
                      ⟨.trapped .indirectCallTypeMismatch, store⟩))
                | _, _, _, _ =>
                  .error ⟨"indirect host tail call has an invalid function or type index"⟩
              else
                match store.runtime.currentModule.funcs[
                    functionIndex - store.runtime.currentModule.imports.length]?,
                    store.runtime.currentModule.funcSig? functionIndex,
                    store.runtime.currentModule.types[typeIndex]? with
                | some fn, some signature, some expected =>
                  if store.runtime.currentModule.indirectCallTypeOk
                      functionIndex typeIndex signature expected = true then
                    .ok (some (.instruction instr,
                      ⟨.running
                        { locals :=
                            fn.toLocals
                              (values.take fn.numParams).reverse
                          code := fn.body
                          resultArity := thread.resultArity
                          callerRemainder := thread.callerRemainder
                          control := []
                          calls := thread.calls },
                        store⟩))
                  else
                    .ok (some (.instruction instr,
                      ⟨.trapped .indirectCallTypeMismatch, store⟩))
                | _, _, _ =>
                  .error ⟨"indirect tail call has an invalid function or type index"⟩
            | some _ => .error ⟨"indirect tail call requires a funcref table entry"⟩
          | none, _ => .error ⟨"return_call_indirect requires an integer selector"⟩
          | _, none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | [] => .error ⟨"return_call_indirect requires an integer selector"⟩
      | .refNull _ =>
        next { thread.locals with
          values := .funcref none :: thread.locals.values }
      | .refNullExtern _ =>
        next { thread.locals with
          values := .externref none :: thread.locals.values }
      | .refNullExn _ =>
        next { thread.locals with
          values := .exnref none :: thread.locals.values }
      | .refFunc functionIndex =>
        next { thread.locals with
          values := .funcref (some functionIndex) :: thread.locals.values }
      | .callRef _ =>
        match thread.locals.values with
        | .funcref none :: _ =>
          .ok (some (.instruction instr,
            ⟨.trapped .nullFunctionReference, store⟩))
        | .funcref (some functionIndex) :: values =>
          if functionIndex < store.runtime.currentModule.imports.length then
            match store.runtime.currentModule.imports[functionIndex]?,
                store.runtime.currentHost.funcs[functionIndex]? with
            | some imp, some hostFunction =>
              let hostArgs := (values.take imp.params.length).reverse
              let remaining := values.drop imp.params.length
              match hostFunction.invoke store.wasm hostArgs with
              | .Return results wasm =>
                .ok (some (.host functionIndex,
                  ⟨.running
                    { thread with
                      locals :=
                        { thread.locals with
                          values := results.take imp.results.length ++ remaining }
                      code := rest },
                    { store with wasm }⟩))
              | .Trap wasm message =>
                .ok (some (.host functionIndex,
                  ⟨.trapped (.host message), { store with wasm }⟩))
              | .Throw wasm tag arguments =>
                let throwingFrame : ControlFrame :=
                  { kind := .throwing tag arguments
                    paramArity := 0
                    resultArity := 0
                    body := []
                    continuation := []
                    belowStack := [] }
                .ok (some (.host functionIndex,
                  ⟨.running
                    { thread with
                      locals := { thread.locals with values := remaining }
                      code := []
                      control := throwingFrame :: thread.control },
                    { store with wasm }⟩))
            | _, _ =>
              .error ⟨s!"unresolved host function: index {functionIndex}"⟩
          else
            match store.runtime.currentModule.funcs[
                functionIndex - store.runtime.currentModule.imports.length]? with
            | some fn =>
              let caller : CallFrame :=
                { locals :=
                    { thread.locals with
                      values := values.drop fn.numParams }
                  continuation := rest
                  resultArity := thread.resultArity
                  callerRemainder := thread.callerRemainder
                  control := thread.control
                  returningInstance := store.runtime.entry }
              .ok (some (.instruction instr,
                ⟨.running
                  { locals :=
                      fn.toLocals (values.take fn.numParams).reverse
                    code := fn.body
                    resultArity := fn.results.length
                    callerRemainder := []
                    control := []
                    calls := caller :: thread.calls },
                  store⟩))
            | none => .error ⟨s!"function index {functionIndex} is invalid"⟩
        | _ => .error ⟨"call_ref requires a funcref operand"⟩
      | .returnCallRef _ =>
        match thread.locals.values with
        | .funcref none :: _ =>
          .ok (some (.instruction instr,
            ⟨.trapped .nullFunctionReference, store⟩))
        | .funcref (some functionIndex) :: values =>
          if functionIndex < store.runtime.currentModule.imports.length then
            match store.runtime.currentModule.imports[functionIndex]?,
                store.runtime.currentHost.funcs[functionIndex]? with
            | some imp, some hostFunction =>
              let hostArgs := (values.take imp.params.length).reverse
              match hostFunction.invoke store.wasm hostArgs with
              | .Return results wasm =>
                .ok (some (.host functionIndex,
                  ⟨.running
                    { thread with
                      locals :=
                        { thread.locals with
                          values := results.take imp.results.length }
                      code := []
                      control := [] },
                    { store with wasm }⟩))
              | .Trap wasm message =>
                .ok (some (.host functionIndex,
                  ⟨.trapped (.host message), { store with wasm }⟩))
              | .Throw wasm tag arguments =>
                let throwingFrame : ControlFrame :=
                  { kind := .throwing tag arguments
                    paramArity := 0
                    resultArity := 0
                    body := []
                    continuation := []
                    belowStack := [] }
                .ok (some (.host functionIndex,
                  ⟨.running
                    { thread with
                      locals := { thread.locals with values := [] }
                      code := []
                      control := [throwingFrame] },
                    { store with wasm }⟩))
            | _, _ =>
              .error ⟨s!"unresolved host function: index {functionIndex}"⟩
          else
            match store.runtime.currentModule.funcs[
                functionIndex - store.runtime.currentModule.imports.length]? with
            | some fn =>
              .ok (some (.instruction instr,
                ⟨.running
                  { locals :=
                      fn.toLocals (values.take fn.numParams).reverse
                    code := fn.body
                    resultArity := thread.resultArity
                    callerRemainder := thread.callerRemainder
                    control := []
                    calls := thread.calls },
                  store⟩))
            | none => .error ⟨s!"function index {functionIndex} is invalid"⟩
        | _ => .error ⟨"return_call_ref requires a funcref operand"⟩
      | .refIsNull =>
        match thread.locals.values with
        | value :: values =>
          match value.isNullRef? with
          | some isNull =>
            next { thread.locals with
              values := .i32 (if isNull then 1 else 0) :: values }
          | none => .error ⟨"ref.is_null requires a reference operand"⟩
        | [] => .error ⟨"ref.is_null requires a reference operand"⟩
      | .refAsNonNull =>
        match thread.locals.values with
        | value :: _ =>
          match value.isNullRef? with
          | some true =>
            .ok (some (.instruction instr, ⟨.trapped .nullReference, store⟩))
          | some false => next thread.locals
          | none => .error ⟨"ref.as_non_null requires a reference operand"⟩
        | [] => .error ⟨"ref.as_non_null requires a reference operand"⟩
      | .brOnNull depth =>
        match thread.locals.values with
        | value :: values =>
          match value.isNullRef? with
          | some true =>
            match branchTarget? thread.resultArity depth thread.control values with
            | some (targetCode, targetControl, targetValues) =>
              .ok (some (.instruction instr,
                ⟨.running
                  { thread with
                    locals := { thread.locals with values := targetValues }
                    code := targetCode
                    control := targetControl },
                  store⟩))
            | none => .error ⟨s!"branch depth {depth} is invalid"⟩
          | some false => next thread.locals
          | none => .error ⟨"br_on_null requires a reference operand"⟩
        | [] => .error ⟨"br_on_null requires a reference operand"⟩
      | .brOnNonNull depth =>
        match thread.locals.values with
        | value :: values =>
          match value.isNullRef? with
          | some true => next { thread.locals with values }
          | some false =>
            match branchTarget? thread.resultArity depth thread.control
                (value :: values) with
            | some (targetCode, targetControl, targetValues) =>
              .ok (some (.instruction instr,
                ⟨.running
                  { thread with
                    locals := { thread.locals with values := targetValues }
                    code := targetCode
                    control := targetControl },
                  store⟩))
            | none => .error ⟨s!"branch depth {depth} is invalid"⟩
          | none => .error ⟨"br_on_non_null requires a reference operand"⟩
        | [] => .error ⟨"br_on_non_null requires a reference operand"⟩
      | .tableGet tableIndex =>
        match thread.locals.values with
        | index :: values =>
          match index.addrNat?, store.wasm.tables[tableIndex]? with
          | some elementIndex, some table =>
            match table[elementIndex]? with
            | some value =>
              next { thread.locals with values := value :: values }
            | none =>
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsTable, store⟩))
          | none, _ => .error ⟨"table.get requires an integer index operand"⟩
          | _, none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | [] => .error ⟨"table.get requires an integer index operand"⟩
      | .tableSize tableIndex =>
        match store.wasm.tables[tableIndex]? with
        | some table =>
          next { thread.locals with
            values :=
              sizeValue (store.runtime.currentModule.tableIs64 tableIndex)
                table.length :: thread.locals.values }
        | none => .error ⟨s!"table index {tableIndex} is invalid"⟩
      | .tableSet tableIndex =>
        match thread.locals.values with
        | value :: index :: values =>
          match index.addrNat?, store.wasm.tables[tableIndex]? with
          | some elementIndex, some table =>
            if elementIndex < table.length then
              next { thread.locals with values }
                (setTables store
                  (listSetAt store.wasm.tables tableIndex
                    (listSetAt table elementIndex value)))
            else
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsTable, store⟩))
          | none, _ => .error ⟨"table.set requires an integer index operand"⟩
          | _, none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | _ => .error ⟨"table.set requires a value and integer index operands"⟩
      | .tableGrow tableIndex =>
        match thread.locals.values with
        | .i32 delta :: initial :: values =>
          match store.wasm.tables[tableIndex]? with
          | some table =>
            if table.length + delta.toNat ≤
                store.runtime.currentModule.tableCap tableIndex then
              next { thread.locals with
                values := .i32 table.length.toUInt32 :: values }
                (setTables store
                  (listSetAt store.wasm.tables tableIndex
                    (table ++ List.replicate delta.toNat initial)))
            else
              next { thread.locals with
                values := .i32 (0xFFFFFFFF : UInt32) :: values }
          | none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | .i64 delta :: initial :: values =>
          match store.wasm.tables[tableIndex]? with
          | some table =>
            if table.length + delta.toNat ≤
                store.runtime.currentModule.tableCap tableIndex then
              next { thread.locals with
                values := .i64 table.length.toUInt64 :: values }
                (setTables store
                  (listSetAt store.wasm.tables tableIndex
                    (table ++ List.replicate delta.toNat initial)))
            else
              next { thread.locals with
                values := .i64 (0xFFFFFFFFFFFFFFFF : UInt64) :: values }
          | none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | _ => .error ⟨"table.grow requires a reference and integer delta operands"⟩
      | .tableFill tableIndex =>
        match thread.locals.values with
        | length :: value :: destination :: values =>
          match length.addrNat?, destination.addrNat?,
              store.wasm.tables[tableIndex]? with
          | some length, some destination, some table =>
            if destination + length > table.length then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsTable, store⟩))
            else
              next { thread.locals with values }
                (setTables store
                  (listSetAt store.wasm.tables tableIndex
                    (listWriteAt table destination
                      (List.replicate length value))))
          | none, _, _ | _, none, _ =>
            .error ⟨"table.fill requires integer destination and length operands"⟩
          | _, _, none => .error ⟨s!"table index {tableIndex} is invalid"⟩
        | _ => .error ⟨"table.fill requires destination, value, and length operands"⟩
      | .tableCopy destinationTableIndex sourceTableIndex =>
        match thread.locals.values with
        | length :: source :: destination :: values =>
          match length.addrNat?, source.addrNat?, destination.addrNat?,
              store.wasm.tables[destinationTableIndex]?,
              store.wasm.tables[sourceTableIndex]? with
          | some length, some source, some destination,
              some destinationTable, some sourceTable =>
            if destination + length > destinationTable.length ∨
                source + length > sourceTable.length then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsTable, store⟩))
            else
              let slice := (sourceTable.drop source).take length
              next { thread.locals with values }
                (setTables store
                  (listSetAt store.wasm.tables destinationTableIndex
                    (listWriteAt destinationTable destination slice)))
          | none, _, _, _, _ | _, none, _, _, _ | _, _, none, _, _ =>
            .error ⟨"table.copy requires integer destination, source, and length operands"⟩
          | _, _, _, none, _ | _, _, _, _, none =>
            .error ⟨"table.copy table index is invalid"⟩
        | _ => .error ⟨"table.copy requires destination, source, and length operands"⟩
      | .tableInit tableIndex elementIndex =>
        match thread.locals.values with
        | .i32 length :: .i32 source :: destination :: values =>
          match destination.addrNat?, store.wasm.tables[tableIndex]?,
              store.wasm.elementSegments[elementIndex]? with
          | some destination, some table, some segmentState =>
            let segmentValues :=
              elementSegmentValues store elementIndex segmentState
            if source.toNat + length.toNat > segmentValues.length ∨
                destination + length.toNat > table.length then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsTable, store⟩))
            else
              let slice :=
                (segmentValues.drop source.toNat).take length.toNat
              next { thread.locals with values }
                (setTables store
                  (listSetAt store.wasm.tables tableIndex
                    (listWriteAt table destination slice)))
          | none, _, _ =>
            .error ⟨"table.init requires an integer destination operand"⟩
          | _, none, _ => .error ⟨s!"table index {tableIndex} is invalid"⟩
          | _, _, none => .error ⟨s!"element segment index {elementIndex} is invalid"⟩
        | _ =>
          .error ⟨"table.init requires destination, i32 source, and i32 length operands"⟩
      | .elemDrop elementIndex =>
        match store.wasm.elementSegments[elementIndex]? with
        | some _ =>
          next thread.locals
            (setElementSegments store
              (store.wasm.elementSegments.set elementIndex none))
        | none => .error ⟨s!"element segment index {elementIndex} is invalid"⟩
      | .unreachable => .ok (some (.instruction instr, ⟨.trapped .unreachable, store⟩))
      | .nop => next thread.locals
      | .drop =>
        match thread.locals.values with
        | _ :: values => next { thread.locals with values }
        | _ => .error ⟨"drop requires one operand"⟩
      | .select _ =>
        match thread.locals.values with
        | .i32 condition :: second :: first :: values =>
          next { thread.locals with
            values := (if condition ≠ 0 then first else second) :: values }
        | _ => .error ⟨"select requires two values and an i32 condition"⟩
      | .const value =>
          next { thread.locals with values := .i32 value :: thread.locals.values }
      | .constI64 value =>
          next { thread.locals with values := .i64 value :: thread.locals.values }
      | .localGet index =>
        match thread.locals.get index with
        | some value => next { thread.locals with values := value :: thread.locals.values }
        | none => .error ⟨s!"local.get index {index} is invalid"⟩
      | .localSet index =>
        match thread.locals.values with
        | value :: values =>
          match thread.locals.set? index value with
          | some locals => next { locals with values := values }
          | none => .error ⟨s!"local.set index {index} is invalid"⟩
        | _ => .error ⟨"local.set requires one operand"⟩
      | .localTee index =>
        match thread.locals.values with
        | value :: _ =>
          match thread.locals.set? index value with
          | some locals => next locals
          | none => .error ⟨s!"local.tee index {index} is invalid"⟩
        | _ => .error ⟨"local.tee requires one operand"⟩
      | .globalGet index =>
        match globalAt? store index with
        | some value => next { thread.locals with values := value :: thread.locals.values }
        | none => .error ⟨s!"global.get index {index} is invalid"⟩
      | .globalSet index =>
        match thread.locals.values, globalAt? store index with
        | value :: values, some _ =>
          next { thread.locals with values := values }
            (setGlobal store index value)
        | [], _ => .error ⟨"global.set requires one operand"⟩
        | _, none => .error ⟨s!"global.set index {index} is invalid"⟩
      | .add =>
        match thread.locals.values with
        | .i32 a :: .i32 b :: values =>
            next { thread.locals with values := .i32 (a + b) :: values }
        | _ => .error ⟨"i32.add requires two i32 operands"⟩
      | .sub =>
        match thread.locals.values with
        | .i32 a :: .i32 b :: values =>
            next { thread.locals with values := .i32 (b - a) :: values }
        | _ => .error ⟨"i32.sub requires two i32 operands"⟩
      | .mul =>
        match thread.locals.values with
        | .i32 a :: .i32 b :: values =>
            next { thread.locals with values := .i32 (a * b) :: values }
        | _ => .error ⟨"i32.mul requires two i32 operands"⟩
      | .and =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with values := .i32 (lhs &&& rhs) :: values }
        | _ => .error ⟨"i32.and requires two i32 operands"⟩
      | .or =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with values := .i32 (lhs ||| rhs) :: values }
        | _ => .error ⟨"i32.or requires two i32 operands"⟩
      | .xor =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with values := .i32 (lhs ^^^ rhs) :: values }
        | _ => .error ⟨"i32.xor requires two i32 operands"⟩
      | .shl =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with values := .i32 (lhs <<< (rhs % 32)) :: values }
        | _ => .error ⟨"i32.shl requires two i32 operands"⟩
      | .shrU =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with values := .i32 (lhs >>> (rhs % 32)) :: values }
        | _ => .error ⟨"i32.shr_u requires two i32 operands"⟩
      | .shrS =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          let shifted := UInt32.ofNat
            (BitVec.sshiftRight lhs.toBitVec (rhs % 32).toNat).toNat
          next { thread.locals with values := .i32 shifted :: values }
        | _ => .error ⟨"i32.shr_s requires two i32 operands"⟩
      | .rotl =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (rotateLeft32 lhs rhs) :: values }
        | _ => .error ⟨"i32.rotl requires two i32 operands"⟩
      | .rotr =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (rotateRight32 lhs rhs) :: values }
        | _ => .error ⟨"i32.rotr requires two i32 operands"⟩
      | .clz =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with
            values := .i32 (UInt32.ofNat (clz32 32 value)) :: values }
        | _ => .error ⟨"i32.clz requires one i32 operand"⟩
      | .ctz =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with
            values := .i32 (UInt32.ofNat (ctz32 32 value)) :: values }
        | _ => .error ⟨"i32.ctz requires one i32 operand"⟩
      | .popcnt =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with
            values := .i32 (UInt32.ofNat (popcnt32 32 value 0)) :: values }
        | _ => .error ⟨"i32.popcnt requires one i32 operand"⟩
      | .addI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
            next { thread.locals with values := .i64 (lhs + rhs) :: values }
        | _ => .error ⟨"i64.add requires two i64 operands"⟩
      | .subI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
            next { thread.locals with values := .i64 (lhs - rhs) :: values }
        | _ => .error ⟨"i64.sub requires two i64 operands"⟩
      | .mulI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
            next { thread.locals with values := .i64 (lhs * rhs) :: values }
        | _ => .error ⟨"i64.mul requires two i64 operands"⟩
      | .andI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with values := .i64 (lhs &&& rhs) :: values }
        | _ => .error ⟨"i64.and requires two i64 operands"⟩
      | .orI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with values := .i64 (lhs ||| rhs) :: values }
        | _ => .error ⟨"i64.or requires two i64 operands"⟩
      | .xorI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with values := .i64 (lhs ^^^ rhs) :: values }
        | _ => .error ⟨"i64.xor requires two i64 operands"⟩
      | .shlI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with values := .i64 (lhs <<< (rhs % 64)) :: values }
        | _ => .error ⟨"i64.shl requires two i64 operands"⟩
      | .shrUI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with values := .i64 (lhs >>> (rhs % 64)) :: values }
        | _ => .error ⟨"i64.shr_u requires two i64 operands"⟩
      | .shrSI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          let shifted := UInt64.ofNat
            (BitVec.sshiftRight lhs.toBitVec (rhs % 64).toNat).toNat
          next { thread.locals with values := .i64 shifted :: values }
        | _ => .error ⟨"i64.shr_s requires two i64 operands"⟩
      | .rotlI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i64 (rotateLeft64 lhs rhs) :: values }
        | _ => .error ⟨"i64.rotl requires two i64 operands"⟩
      | .rotrI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i64 (rotateRight64 lhs rhs) :: values }
        | _ => .error ⟨"i64.rotr requires two i64 operands"⟩
      | .clzI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with
            values := .i64 (UInt64.ofNat (clz64 64 value)) :: values }
        | _ => .error ⟨"i64.clz requires one i64 operand"⟩
      | .ctzI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with
            values := .i64 (UInt64.ofNat (ctz64 64 value)) :: values }
        | _ => .error ⟨"i64.ctz requires one i64 operand"⟩
      | .popcntI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with
            values := .i64 (UInt64.ofNat (popcnt64 64 value 0)) :: values }
        | _ => .error ⟨"i64.popcnt requires one i64 operand"⟩
      | .divU =>
        match thread.locals.values with
        | .i32 0 :: .i32 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i32 divisor :: .i32 dividend :: values =>
            next { thread.locals with values := .i32 (dividend / divisor) :: values }
        | _ => .error ⟨"i32.div_u requires two i32 operands"⟩
      | .divS =>
        match thread.locals.values with
        | .i32 0 :: .i32 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i32 0xFFFFFFFF :: .i32 0x80000000 :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerOverflow, store⟩))
        | .i32 divisor :: .i32 dividend :: values =>
            next { thread.locals with
              values := .i32 (signedDiv32 dividend divisor) :: values }
        | _ => .error ⟨"i32.div_s requires two i32 operands"⟩
      | .remU =>
        match thread.locals.values with
        | .i32 0 :: .i32 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i32 divisor :: .i32 dividend :: values =>
            next { thread.locals with values := .i32 (dividend % divisor) :: values }
        | _ => .error ⟨"i32.rem_u requires two i32 operands"⟩
      | .remS =>
        match thread.locals.values with
        | .i32 0 :: .i32 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i32 divisor :: .i32 dividend :: values =>
            next { thread.locals with
              values := .i32 (signedRem32 dividend divisor) :: values }
        | _ => .error ⟨"i32.rem_s requires two i32 operands"⟩
      | .divUI64 =>
        match thread.locals.values with
        | .i64 0 :: .i64 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i64 divisor :: .i64 dividend :: values =>
            next { thread.locals with values := .i64 (dividend / divisor) :: values }
        | _ => .error ⟨"i64.div_u requires two i64 operands"⟩
      | .divSI64 =>
        match thread.locals.values with
        | .i64 0 :: .i64 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i64 0xFFFFFFFFFFFFFFFF :: .i64 0x8000000000000000 :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerOverflow, store⟩))
        | .i64 divisor :: .i64 dividend :: values =>
            next { thread.locals with
              values := .i64 (signedDiv64 dividend divisor) :: values }
        | _ => .error ⟨"i64.div_s requires two i64 operands"⟩
      | .remUI64 =>
        match thread.locals.values with
        | .i64 0 :: .i64 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i64 divisor :: .i64 dividend :: values =>
            next { thread.locals with values := .i64 (dividend % divisor) :: values }
        | _ => .error ⟨"i64.rem_u requires two i64 operands"⟩
      | .remSI64 =>
        match thread.locals.values with
        | .i64 0 :: .i64 _ :: _ =>
            .ok (some (.instruction instr, ⟨.trapped .integerDivideByZero, store⟩))
        | .i64 divisor :: .i64 dividend :: values =>
            next { thread.locals with
              values := .i64 (signedRem64 dividend divisor) :: values }
        | _ => .error ⟨"i64.rem_s requires two i64 operands"⟩
      | .i32TruncF32S | .i32TruncF32U =>
        match thread.locals.values with
        | operand@(.f32 _) :: values =>
          match evalScalarTrunc? instr operand with
          | some (.ok value) =>
            next { thread.locals with values := value :: values }
          | some (.error reason) =>
            .ok (some (.instruction instr, ⟨.trapped reason, store⟩))
          | none => .error ⟨"invalid i32 truncation operation"⟩
        | _ => .error ⟨"i32 truncation requires one f32 operand"⟩
      | .i32TruncF64S | .i32TruncF64U =>
        match thread.locals.values with
        | operand@(.f64 _) :: values =>
          match evalScalarTrunc? instr operand with
          | some (.ok value) =>
            next { thread.locals with values := value :: values }
          | some (.error reason) =>
            .ok (some (.instruction instr, ⟨.trapped reason, store⟩))
          | none => .error ⟨"invalid i32 truncation operation"⟩
        | _ => .error ⟨"i32 truncation requires one f64 operand"⟩
      | .i64TruncF32S | .i64TruncF32U =>
        match thread.locals.values with
        | operand@(.f32 _) :: values =>
          match evalScalarTrunc? instr operand with
          | some (.ok value) =>
            next { thread.locals with values := value :: values }
          | some (.error reason) =>
            .ok (some (.instruction instr, ⟨.trapped reason, store⟩))
          | none => .error ⟨"invalid i64 truncation operation"⟩
        | _ => .error ⟨"i64 truncation requires one f32 operand"⟩
      | .i64TruncF64S | .i64TruncF64U =>
        match thread.locals.values with
        | operand@(.f64 _) :: values =>
          match evalScalarTrunc? instr operand with
          | some (.ok value) =>
            next { thread.locals with values := value :: values }
          | some (.error reason) =>
            .ok (some (.instruction instr, ⟨.trapped reason, store⟩))
          | none => .error ⟨"invalid i64 truncation operation"⟩
        | _ => .error ⟨"i64 truncation requires one f64 operand"⟩
      | .vConst bits =>
        next { thread.locals with values := .v128 bits :: thread.locals.values }
      | .vUnOp op =>
        match thread.locals.values with
        | .v128 value :: values =>
          next { thread.locals with values := .v128 (op.eval value) :: values }
        | _ => .error ⟨"SIMD unary operation requires one v128 operand"⟩
      | .vBinOp op =>
        match thread.locals.values with
        | .v128 rhs :: .v128 lhs :: values =>
          next { thread.locals with
            values := .v128 (op.eval lhs rhs) :: values }
        | _ => .error ⟨"SIMD binary operation requires two v128 operands"⟩
      | .vBitselect =>
        match thread.locals.values with
        | .v128 mask :: .v128 rhs :: .v128 lhs :: values =>
          next { thread.locals with
            values := .v128
              ((lhs &&& mask) ||| (rhs &&& ~~~mask)) :: values }
        | _ => .error ⟨"v128.bitselect requires three v128 operands"⟩
      | .vTestOp op =>
        match thread.locals.values with
        | .v128 value :: values =>
          next { thread.locals with values := .i32 (op.eval value) :: values }
        | _ => .error ⟨"SIMD test operation requires one v128 operand"⟩
      | .vShiftOp op =>
        match thread.locals.values with
        | .i32 amount :: .v128 value :: values =>
          next { thread.locals with
            values := .v128 (op.eval value amount) :: values }
        | _ => .error ⟨"SIMD shift requires v128 and i32 operands"⟩
      | .vSplat shape =>
        match thread.locals.values with
        | value :: values =>
          match value.scalarBitsFor? shape with
          | some bits =>
            next { thread.locals with
              values := .v128 (Simd.splat shape bits) :: values }
          | none =>
            .error ⟨"SIMD splat operand has the wrong scalar type"⟩
        | _ => .error ⟨"SIMD splat requires one scalar operand"⟩
      | .vExtractLane shape signed lane =>
        match thread.locals.values with
        | .v128 value :: values =>
          next { thread.locals with values :=
            (simdExtractLane shape signed lane value) :: values }
        | _ => .error ⟨"SIMD extract_lane requires one v128 operand"⟩
      | .vReplaceLane shape lane =>
        match thread.locals.values with
        | replacement :: .v128 value :: values =>
          match replacement.scalarBitsFor? shape with
          | some bits =>
            next { thread.locals with values :=
              (.v128 (Simd.setLane shape.laneBits lane value bits)) :: values }
          | none =>
            .error ⟨"SIMD replace_lane operand has the wrong scalar type"⟩
        | _ => .error ⟨"SIMD replace_lane requires scalar and v128 operands"⟩
      | .vShuffle indices =>
        match thread.locals.values with
        | .v128 rhs :: .v128 lhs :: values =>
          next { thread.locals with values :=
            (.v128 (Simd.shuffle indices lhs rhs)) :: values }
        | _ => .error ⟨"i8x16.shuffle requires two v128 operands"⟩
      | .vFma shape neg =>
        match thread.locals.values with
        | .v128 addend :: .v128 rhs :: .v128 lhs :: values =>
          next { thread.locals with values :=
            (.v128 (Simd.fma shape neg lhs rhs addend)) :: values }
        | _ => .error ⟨"relaxed SIMD multiply-add requires three v128 operands"⟩
      | .vDotAdd =>
        match thread.locals.values with
        | .v128 addend :: .v128 rhs :: .v128 lhs :: values =>
          next { thread.locals with values :=
            (.v128 (Simd.dotAdd lhs rhs addend)) :: values }
        | _ => .error ⟨"relaxed SIMD dot-add requires three v128 operands"⟩
      | .v128Load offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 16 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values :=
                (.v128 (readV128 store.wasm.mem (physicalAddress + offset))) ::
                  values }
          | none => .error ⟨"v128.load requires one integer address operand"⟩
        | _ => .error ⟨"v128.load requires one integer address operand"⟩
      | .v128Store offset =>
        match thread.locals.values with
        | .v128 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 16 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (writeV128 store.wasm.mem (physicalAddress + offset) value))
          | none =>
            .error ⟨"v128.store requires v128 and integer address operands"⟩
        | _ => .error ⟨"v128.store requires v128 and integer address operands"⟩
      | .v128LoadExt srcBits signed offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values :=
                (.v128 (loadV128Ext store.wasm.mem (physicalAddress + offset)
                  srcBits signed)) :: values }
          | none =>
            .error ⟨"v128.load_ext requires one integer address operand"⟩
        | _ => .error ⟨"v128.load_ext requires one integer address operand"⟩
      | .v128LoadSplat bits offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + bits / 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              let lane :=
                readLaneNat store.wasm.mem (physicalAddress + offset) bits
              next { thread.locals with values :=
                (.v128 (Simd.ofLanes bits
                  (List.replicate (128 / bits) lane))) :: values }
          | none =>
            .error ⟨"v128.load_splat requires one integer address operand"⟩
        | _ => .error ⟨"v128.load_splat requires one integer address operand"⟩
      | .v128LoadZero bits offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + bits / 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              let lane :=
                readLaneNat store.wasm.mem (physicalAddress + offset) bits
              next { thread.locals with values :=
                (.v128 (BitVec.ofNat 128 lane)) :: values }
          | none =>
            .error ⟨"v128.load_zero requires one integer address operand"⟩
        | _ => .error ⟨"v128.load_zero requires one integer address operand"⟩
      | .v128LoadLane bits lane offset =>
        match thread.locals.values with
        | .v128 vector :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + bits / 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              let laneValue :=
                readLaneNat store.wasm.mem (physicalAddress + offset) bits
              next { thread.locals with values :=
                (.v128 (Simd.setLane bits lane vector laneValue)) :: values }
          | none =>
            .error ⟨"v128.load_lane requires v128 and integer address operands"⟩
        | _ =>
          .error ⟨"v128.load_lane requires v128 and integer address operands"⟩
      | .v128StoreLane bits lane offset =>
        match thread.locals.values with
        | .v128 vector :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + bits / 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (writeLaneNat store.wasm.mem (physicalAddress + offset) bits
                    (Simd.getLane bits lane vector)))
          | none =>
            .error ⟨"v128.store_lane requires v128 and integer address operands"⟩
        | _ =>
          .error ⟨"v128.store_lane requires v128 and integer address operands"⟩
      | .eqz =>
        match thread.locals.values with
        | .i32 value :: values =>
            next { thread.locals with
              values := .i32 (if value = 0 then 1 else 0) :: values }
        | _ => .error ⟨"i32.eqz requires one i32 operand"⟩
      | .eq =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs = rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.eq requires two i32 operands"⟩
      | .ne =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs ≠ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.ne requires two i32 operands"⟩
      | .ltU =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs < rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.lt_u requires two i32 operands"⟩
      | .gtU =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs > rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.gt_u requires two i32 operands"⟩
      | .leU =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs ≤ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.le_u requires two i32 operands"⟩
      | .geU =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
            next { thread.locals with
              values := .i32 (if lhs ≥ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i32.ge_u requires two i32 operands"⟩
      | .ltS =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt32 < rhs.toInt32 then 1 else 0) :: values }
        | _ => .error ⟨"i32.lt_s requires two i32 operands"⟩
      | .gtS =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt32 > rhs.toInt32 then 1 else 0) :: values }
        | _ => .error ⟨"i32.gt_s requires two i32 operands"⟩
      | .leS =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt32 ≤ rhs.toInt32 then 1 else 0) :: values }
        | _ => .error ⟨"i32.le_s requires two i32 operands"⟩
      | .geS =>
        match thread.locals.values with
        | .i32 rhs :: .i32 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt32 ≥ rhs.toInt32 then 1 else 0) :: values }
        | _ => .error ⟨"i32.ge_s requires two i32 operands"⟩
      | .eqzI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with
            values := .i32 (if value = 0 then 1 else 0) :: values }
        | _ => .error ⟨"i64.eqz requires one i64 operand"⟩
      | .eqI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs = rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.eq requires two i64 operands"⟩
      | .neI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs ≠ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.ne requires two i64 operands"⟩
      | .ltUI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs < rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.lt_u requires two i64 operands"⟩
      | .ltSI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt64 < rhs.toInt64 then 1 else 0) :: values }
        | _ => .error ⟨"i64.lt_s requires two i64 operands"⟩
      | .gtUI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs > rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.gt_u requires two i64 operands"⟩
      | .gtSI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt64 > rhs.toInt64 then 1 else 0) :: values }
        | _ => .error ⟨"i64.gt_s requires two i64 operands"⟩
      | .leUI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs ≤ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.le_u requires two i64 operands"⟩
      | .leSI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt64 ≤ rhs.toInt64 then 1 else 0) :: values }
        | _ => .error ⟨"i64.le_s requires two i64 operands"⟩
      | .geUI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs ≥ rhs then 1 else 0) :: values }
        | _ => .error ⟨"i64.ge_u requires two i64 operands"⟩
      | .geSI64 =>
        match thread.locals.values with
        | .i64 rhs :: .i64 lhs :: values =>
          next { thread.locals with
            values := .i32 (if lhs.toInt64 ≥ rhs.toInt64 then 1 else 0) :: values }
        | _ => .error ⟨"i64.ge_s requires two i64 operands"⟩
      | .wrapI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with
            values := .i32 (wrap64To32 value) :: values }
        | _ => .error ⟨"i32.wrap_i64 requires one i64 operand"⟩
      | .extendUI32 =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with
            values := .i64 (extendUnsigned32To64 value) :: values }
        | _ => .error ⟨"i64.extend_i32_u requires one i32 operand"⟩
      | .extendSI32 =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with
            values := .i64 (extendSigned32To64 value) :: values }
        | _ => .error ⟨"i64.extend_i32_s requires one i32 operand"⟩
      | .extend8S =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with values := .i32 (extend8To32 value) :: values }
        | _ => .error ⟨"i32.extend8_s requires one i32 operand"⟩
      | .extend16S =>
        match thread.locals.values with
        | .i32 value :: values =>
          next { thread.locals with values := .i32 (extend16To32 value) :: values }
        | _ => .error ⟨"i32.extend16_s requires one i32 operand"⟩
      | .extend8SI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with values := .i64 (extend8To64 value) :: values }
        | _ => .error ⟨"i64.extend8_s requires one i64 operand"⟩
      | .extend16SI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with values := .i64 (extend16To64 value) :: values }
        | _ => .error ⟨"i64.extend16_s requires one i64 operand"⟩
      | .extend32SI64 =>
        match thread.locals.values with
        | .i64 value :: values =>
          next { thread.locals with values := .i64 (extend32To64 value) :: values }
        | _ => .error ⟨"i64.extend32_s requires one i64 operand"⟩
      | .load8U offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i32
                  (store.wasm.mem.read8
                    (physicalAddress + offset)).toUInt32 :: values }
          | none => .error ⟨"i32.load8_u requires one i32 address operand"⟩
        | _ => .error ⟨"i32.load8_u requires one i32 address operand"⟩
      | .load8S offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i32
                  (extend8To32
                    (store.wasm.mem.read8
                      (physicalAddress + offset)).toUInt32) :: values }
          | none => .error ⟨"i32.load8_s requires one i32 address operand"⟩
        | _ => .error ⟨"i32.load8_s requires one i32 address operand"⟩
      | .load16U offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i32
                  (store.wasm.mem.read16
                    (physicalAddress + offset)) :: values }
          | none => .error ⟨"i32.load16_u requires one i32 address operand"⟩
        | _ => .error ⟨"i32.load16_u requires one i32 address operand"⟩
      | .load16S offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i32
                  (extend16To32
                    (store.wasm.mem.read16
                      (physicalAddress + offset))) :: values }
          | none => .error ⟨"i32.load16_s requires one i32 address operand"⟩
        | _ => .error ⟨"i32.load16_s requires one i32 address operand"⟩
      | .store8 offset =>
        match thread.locals.values with
        | .i32 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write8
                    (physicalAddress + offset) value.toUInt8))
          | none =>
            .error ⟨"i32.store8 requires i32 value and address operands"⟩
        | _ => .error ⟨"i32.store8 requires i32 value and address operands"⟩
      | .store16 offset =>
        match thread.locals.values with
        | .i32 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write16 (physicalAddress + offset) value))
          | none =>
            .error ⟨"i32.store16 requires i32 value and address operands"⟩
        | _ => .error ⟨"i32.store16 requires i32 value and address operands"⟩
      | .load32 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i32
                  (store.wasm.mem.read32
                    (physicalAddress + offset)) :: values }
          | none => .error ⟨"i32.load requires one i32 address operand"⟩
        | _ => .error ⟨"i32.load requires one i32 address operand"⟩
      | .store32 offset =>
        match thread.locals.values with
        | .i32 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write32 (physicalAddress + offset) value))
          | none =>
            .error ⟨"i32.store requires i32 value and address operands"⟩
        | _ => .error ⟨"i32.store requires i32 value and address operands"⟩
      | .load64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (store.wasm.mem.read64 (physicalAddress + offset)) :: values }
          | none => .error ⟨"i64.load requires one integer address operand"⟩
        | _ => .error ⟨"i64.load requires one integer address operand"⟩
      | .store64 offset =>
        match thread.locals.values with
        | .i64 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write64 (physicalAddress + offset) value))
          | none =>
            .error ⟨"i64.store requires i64 value and integer address operands"⟩
        | _ =>
          .error ⟨"i64.store requires i64 value and integer address operands"⟩
      | .f32Load offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .f32
                  (store.wasm.mem.read32 (physicalAddress + offset)) :: values }
          | none => .error ⟨"f32.load requires one integer address operand"⟩
        | _ => .error ⟨"f32.load requires one integer address operand"⟩
      | .f32Store offset =>
        match thread.locals.values with
        | .f32 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write32 (physicalAddress + offset) value))
          | none =>
            .error ⟨"f32.store requires f32 value and integer address operands"⟩
        | _ =>
          .error ⟨"f32.store requires f32 value and integer address operands"⟩
      | .f64Load offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .f64
                  (store.wasm.mem.read64 (physicalAddress + offset)) :: values }
          | none => .error ⟨"f64.load requires one integer address operand"⟩
        | _ => .error ⟨"f64.load requires one integer address operand"⟩
      | .f64Store offset =>
        match thread.locals.values with
        | .f64 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 8 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write64 (physicalAddress + offset) value))
          | none =>
            .error ⟨"f64.store requires f64 value and integer address operands"⟩
        | _ =>
          .error ⟨"f64.store requires f64 value and integer address operands"⟩
      | .load8UI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (store.wasm.mem.read8
                    (physicalAddress + offset)).toUInt64 :: values }
          | none => .error ⟨"i64.load8_u requires one integer address operand"⟩
        | _ => .error ⟨"i64.load8_u requires one integer address operand"⟩
      | .load8SI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (extend8To64
                    (store.wasm.mem.read8
                      (physicalAddress + offset)).toUInt64) :: values }
          | none => .error ⟨"i64.load8_s requires one integer address operand"⟩
        | _ => .error ⟨"i64.load8_s requires one integer address operand"⟩
      | .load16UI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (store.wasm.mem.read16
                    (physicalAddress + offset)).toUInt64 :: values }
          | none => .error ⟨"i64.load16_u requires one integer address operand"⟩
        | _ => .error ⟨"i64.load16_u requires one integer address operand"⟩
      | .load16SI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (extend16To64
                    (store.wasm.mem.read16
                      (physicalAddress + offset)).toUInt64) :: values }
          | none => .error ⟨"i64.load16_s requires one integer address operand"⟩
        | _ => .error ⟨"i64.load16_s requires one integer address operand"⟩
      | .load32UI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (store.wasm.mem.read32
                    (physicalAddress + offset)).toUInt64 :: values }
          | none => .error ⟨"i64.load32_u requires one integer address operand"⟩
        | _ => .error ⟨"i64.load32_u requires one integer address operand"⟩
      | .load32SI64 offset =>
        match thread.locals.values with
        | address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with
                values := .i64
                  (extend32To64
                    (store.wasm.mem.read32
                      (physicalAddress + offset)).toUInt64) :: values }
          | none => .error ⟨"i64.load32_s requires one integer address operand"⟩
        | _ => .error ⟨"i64.load32_s requires one integer address operand"⟩
      | .store8I64 offset =>
        match thread.locals.values with
        | .i64 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 1 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write8
                    (physicalAddress + offset) value.toUInt8))
          | none =>
            .error ⟨"i64.store8 requires i64 value and integer address operands"⟩
        | _ =>
          .error ⟨"i64.store8 requires i64 value and integer address operands"⟩
      | .store16I64 offset =>
        match thread.locals.values with
        | .i64 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 2 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write16
                    (physicalAddress + offset) value.toUInt32))
          | none =>
            .error ⟨"i64.store16 requires i64 value and integer address operands"⟩
        | _ =>
          .error ⟨"i64.store16 requires i64 value and integer address operands"⟩
      | .store32I64 offset =>
        match thread.locals.values with
        | .i64 value :: address :: values =>
          match memoryAddress? address with
          | some (logicalAddress, physicalAddress) =>
            if logicalAddress + offset.toNat + 4 >
                store.wasm.mem.pages * 65536 then
              .ok (some
                (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.write32
                    (physicalAddress + offset) value.toUInt32))
          | none =>
            .error ⟨"i64.store32 requires i64 value and integer address operands"⟩
        | _ =>
          .error ⟨"i64.store32 requires i64 value and integer address operands"⟩
      | .memorySize =>
        next { thread.locals with
          values :=
            sizeValue store.runtime.currentModule.memIs64 store.wasm.mem.pages ::
              thread.locals.values }
      | .memoryGrow =>
        match thread.locals.values with
        | .i32 delta :: values =>
          match store.wasm.mem.grow delta
              (store.wasm.memoryCap store.runtime.currentModule 0) with
          | some (memory, previousPages) =>
            next { thread.locals with
              values := .i32 previousPages.toUInt32 :: values }
              (setMemory store memory)
          | none =>
            next { thread.locals with
              values := .i32 (0xFFFFFFFF : UInt32) :: values }
        | .i64 delta :: values =>
          if delta.toNat ≥ 2 ^ 32 then
            next { thread.locals with
              values := .i64 (0xFFFFFFFFFFFFFFFF : UInt64) :: values }
          else
            match store.wasm.mem.grow delta.toUInt32
                (store.wasm.memoryCap store.runtime.currentModule 0) with
            | some (memory, previousPages) =>
              next { thread.locals with
                values := .i64 previousPages.toUInt64 :: values }
                (setMemory store memory)
            | none =>
              next { thread.locals with
                values := .i64 (0xFFFFFFFFFFFFFFFF : UInt64) :: values }
        | _ =>
          .error ⟨"small-step memory.grow requires one integer delta operand"⟩
      | .memoryFill =>
        match thread.locals.values with
        | .i32 len :: .i32 value :: .i32 destination :: values =>
          if destination.toNat + len.toNat >
              store.wasm.mem.pages * 65536 then
            .ok (some (.instruction instr,
              ⟨.trapped .outOfBoundsMemory, store⟩))
          else
            next { thread.locals with values }
              (setMemory store
                (store.wasm.mem.fill destination.toNat len.toNat value.toUInt8))
        | .i64 len :: .i32 value :: .i64 destination :: values =>
          if destination.toNat + len.toNat >
              store.wasm.mem.pages * 65536 then
            .ok (some (.instruction instr,
              ⟨.trapped .outOfBoundsMemory, store⟩))
          else
            next { thread.locals with values }
              (setMemory store
                (store.wasm.mem.fill destination.toNat len.toNat value.toUInt8))
        | _ =>
          .error ⟨"memory.fill requires destination, i32 value, and length operands"⟩
      | .memoryCopy =>
        match thread.locals.values with
        | .i32 len :: .i32 source :: .i32 destination :: values =>
          if destination.toNat + len.toNat >
                store.wasm.mem.pages * 65536 ∨
              source.toNat + len.toNat >
                store.wasm.mem.pages * 65536 then
            .ok (some (.instruction instr,
              ⟨.trapped .outOfBoundsMemory, store⟩))
          else
            next { thread.locals with values }
              (setMemory store
                (store.wasm.mem.copy destination.toNat source.toNat len.toNat))
        | .i64 len :: .i64 source :: .i64 destination :: values =>
          if destination.toNat + len.toNat >
                store.wasm.mem.pages * 65536 ∨
              source.toNat + len.toNat >
                store.wasm.mem.pages * 65536 then
            .ok (some (.instruction instr,
              ⟨.trapped .outOfBoundsMemory, store⟩))
          else
            next { thread.locals with values }
              (setMemory store
                (store.wasm.mem.copy destination.toNat source.toNat len.toNat))
        | _ =>
          .error ⟨"memory.copy requires destination, source, and length operands"⟩
      | .memoryInit segmentIndex =>
        match thread.locals.values with
        | .i32 len :: .i32 source :: .i32 destination :: values =>
          match store.wasm.dataSegments[segmentIndex]? with
          | none =>
            .error ⟨s!"memory.init segment index {segmentIndex} is invalid"⟩
          | some none =>
            if 0 < len.toNat ∨
                destination.toNat + len.toNat >
                  store.wasm.mem.pages * 65536 then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
          | some (some segmentBytes) =>
            if source.toNat + len.toNat > segmentBytes.length ∨
                destination.toNat + len.toNat >
                  store.wasm.mem.pages * 65536 then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.writeBytesFrom destination.toNat
                    segmentBytes source.toNat len.toNat))
        | .i32 len :: .i32 source :: .i64 destination :: values =>
          match store.wasm.dataSegments[segmentIndex]? with
          | none =>
            .error ⟨s!"memory.init segment index {segmentIndex} is invalid"⟩
          | some none =>
            if 0 < len.toNat ∨
                destination.toNat + len.toNat >
                  store.wasm.mem.pages * 65536 then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
          | some (some segmentBytes) =>
            if source.toNat + len.toNat > segmentBytes.length ∨
                destination.toNat + len.toNat >
                  store.wasm.mem.pages * 65536 then
              .ok (some (.instruction instr,
                ⟨.trapped .outOfBoundsMemory, store⟩))
            else
              next { thread.locals with values }
                (setMemory store
                  (store.wasm.mem.writeBytesFrom destination.toNat
                    segmentBytes source.toNat len.toNat))
        | _ =>
          .error ⟨"memory.init requires destination, source, and length operands"⟩
      | .dataDrop segmentIndex =>
        match store.wasm.dataSegments[segmentIndex]? with
        | none =>
          .error ⟨s!"data.drop segment index {segmentIndex} is invalid"⟩
        | some _ =>
          next thread.locals
            (setDataSegments store
              (store.wasm.dataSegments.set segmentIndex none))
      | .memoryCopyBetween destinationMemory sourceMemory =>
        match thread.locals.values with
        | lengthValue :: sourceValue :: destinationValue :: values =>
          match lengthValue.addrNat?, sourceValue.addrNat?,
              destinationValue.addrNat? with
          | some length, some source, some destination =>
            match memoryAt? store destinationMemory,
                memoryAt? store sourceMemory with
            | some destinationMem, some sourceMem =>
              if destination + length > destinationMem.pages * 65536 ∨
                  source + length > sourceMem.pages * 65536 then
                .ok (some
                  (.instruction instr, ⟨.trapped .outOfBoundsMemory, store⟩))
              else
                let memory :=
                  destinationMem.writeBytes destination
                    (sourceMem.readBytes source length)
                next { thread.locals with values }
                  (setMemoryAt store destinationMemory memory)
            | _, _ =>
              .error ⟨"memory.copy memory index is invalid"⟩
          | _, _, _ =>
            .error ⟨"memory.copy requires integer destination, source, and length operands"⟩
        | _ =>
          .error ⟨"memory.copy requires destination, source, and length operands"⟩
      | .gc operation =>
        match execGcOp store.runtime.currentModule store.wasm thread.locals operation with
        | .Fallthrough wasm locals =>
          next locals { store with wasm }
        | .Trap wasm message =>
          .ok (some (.instruction instr,
            ⟨.trapped (gcTrapReasonOfMessage message), { store with wasm }⟩))
        | .Break depth wasm locals =>
          match branchTarget? thread.resultArity depth thread.control
              locals.values with
          | some (code, control, values) =>
            .ok (some (.instruction instr,
              ⟨.running
                { thread with
                  locals := { locals with values }
                  code
                  control },
                { store with wasm }⟩))
          | none =>
            .error ⟨s!"GC branch depth {depth} is invalid"⟩
        | .Invalid message => .error ⟨message⟩
        | _ =>
          .error ⟨"GC instruction produced an invalid control result"⟩
      | .memOp _ _ =>
        .error ⟨"indexed memory instruction must be handled by stepChecked?"⟩
      | .f32Const _ | .f64Const _
        | .f32Abs | .f32Neg | .f32Sqrt | .f32Ceil | .f32Floor
        | .f32Trunc | .f32Nearest
        | .f64Abs | .f64Neg | .f64Sqrt | .f64Ceil | .f64Floor
        | .f64Trunc | .f64Nearest
        | .f32ConvertI32S | .f32ConvertI32U
        | .f32ConvertI64S | .f32ConvertI64U
        | .f64ConvertI32S | .f64ConvertI32U
        | .f64ConvertI64S | .f64ConvertI64U
        | .i32TruncSatF32S | .i32TruncSatF32U
        | .i32TruncSatF64S | .i32TruncSatF64U
        | .i64TruncSatF32S | .i64TruncSatF32U
        | .i64TruncSatF64S | .i64TruncSatF64U
        | .f32DemoteF64 | .f64PromoteF32
        | .i32ReinterpretF32 | .i64ReinterpretF64
        | .f32ReinterpretI32 | .f64ReinterpretI64
        | .f32Add | .f32Sub | .f32Mul | .f32Div
        | .f32Min | .f32Max | .f32Copysign
        | .f64Add | .f64Sub | .f64Mul | .f64Div
        | .f64Min | .f64Max | .f64Copysign
        | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge
        | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge =>
        match evalScalarFloat0? instr with
        | some value =>
          next { thread.locals with
            values := value :: thread.locals.values }
        | none =>
          match thread.locals.values with
          | operand :: values =>
            match evalScalarFloat1? instr operand with
            | some value =>
              next { thread.locals with values := value :: values }
            | none =>
              match thread.locals.values with
              | rhs :: lhs :: values =>
                match evalScalarFloat2? instr lhs rhs with
                | some value =>
                  next { thread.locals with values := value :: values }
                | none =>
                  .error ⟨s!"scalar float instruction has invalid operands: {repr instr}"⟩
              | _ =>
                .error ⟨s!"scalar float instruction has too few operands: {repr instr}"⟩
          | [] =>
            .error ⟨s!"scalar float instruction has no operands: {repr instr}"⟩

def stepChecked?
    (config : Config α) : Except InternalError (Option (StepKind × Config α)) :=
  match config with
  | ⟨.running thread, store⟩ =>
    match thread.code with
    | .memOp memoryIndex inner :: rest =>
      if isMemOp inner then
        .error ⟨"nested indexed-memory instruction is invalid"⟩
      else
        match enterIndexedMemory? store memoryIndex with
        | none =>
          .error ⟨s!"memory index {memoryIndex} is invalid"⟩
        | some indexedStore =>
          let indexedConfig : Config α :=
            ⟨.running { thread with code := [inner] }, indexedStore⟩
          match stepPlainChecked? indexedConfig with
          | .error error => .error error
          | .ok none =>
            .error ⟨"indexed memory instruction did not take a step"⟩
          | .ok (some (_, stepped)) =>
            .ok (some (.instruction (.memOp memoryIndex inner),
              resumeAfterIndexedMemory rest store memoryIndex stepped))
    | _ => stepPlainChecked? config
  | _ => stepPlainChecked? config

def initConfig (instance_ : ModuleInstance α) (entry : Nat) (initial : Store α)
    (params : List Value) : Except InternalError (Config α) :=
  let runtime : RuntimeEnv α := { instances := #[instance_], entry := ⟨0⟩ }
  if entry < instance_.module.imports.length then
    match instance_.module.imports[entry]?, instance_.host.funcs[entry]? with
    | some imp, some _ =>
      let callerRemainder := params.drop imp.params.length
      .ok ⟨.running
        { locals := { values := params.take imp.params.length }
          code := [.call entry]
          resultArity := imp.results.length
          callerRemainder },
        { runtime, wasm := initial }⟩
    | _, _ => .error ⟨s!"unresolved host function: index {entry}"⟩
  else
    match instance_.module.funcs[entry - instance_.module.imports.length]? with
    | none => .error ⟨s!"function index {entry} is invalid"⟩
    | some fn =>
      let callerRemainder := params.drop fn.numParams
      let locals := fn.toLocals (params.take fn.numParams).reverse
      .ok ⟨.running
        { locals, code := fn.body, resultArity := fn.results.length, callerRemainder },
        { runtime, wasm := initial }⟩

inductive RunnerResult (α : Type) where
  | success (values : List Value) (store : MachineStore α)
  | trapped (reason : TrapReason) (store : MachineStore α)
  | outOfFuel (config : Config α)
  | internalError (error : InternalError) (config : Config α)

def RunnerResult.values? : RunnerResult α → Option (List Value)
  | .success values _ => some values
  | _ => none

def RunnerResult.trapReason? : RunnerResult α → Option TrapReason
  | .trapped reason _ => some reason
  | _ => none

structure TraceResult (α : Type) where
  trace : List StepKind
  result : RunnerResult α

def runSteps : Nat → Config α → TraceResult α
  | 0, config =>
    match config.expr with
    | .done values => ⟨[], .success values config.store⟩
    | .trapped reason => ⟨[], .trapped reason config.store⟩
    | .running _ => ⟨[], .outOfFuel config⟩
  | fuel + 1, config =>
    match config.expr with
    | .done values => ⟨[], .success values config.store⟩
    | .trapped reason => ⟨[], .trapped reason config.store⟩
    | .running _ =>
      match stepChecked? config with
      | .error error => ⟨[], .internalError error config⟩
      | .ok none => ⟨[], .internalError ⟨"running configuration has no successor"⟩ config⟩
      | .ok (some (kind, next)) =>
        let tail := runSteps fuel next
        ⟨kind :: tail.trace, tail.result⟩

end SmallStep
end Wasm

namespace Wasm.Examples
open Wasm.SmallStep

private def smallStepFuel (fuel : Nat) : Nat := fuel * 16

def runValues (fuel : Nat) (m : Module) (idx : Nat) (st : Store Unit)
    (args : List Value) (env : HostEnv Unit := {}) : List Value :=
  match initConfig { module := m, host := env } idx st args with
  | .error _ => []
  | .ok config =>
    match (runSteps (smallStepFuel fuel) config).result with
    | .success values _ => values
    | _ => []

def runTrapMsg (fuel : Nat) (m : Module) (idx : Nat) (st : Store Unit)
    (args : List Value) (env : HostEnv Unit := {}) : Option String :=
  match initConfig { module := m, host := env } idx st args with
  | .error _ => none
  | .ok config =>
    match (runSteps (smallStepFuel fuel) config).result with
    | .trapped reason _ => some reason.message
    | _ => none

end Wasm.Examples

namespace Wasm.Examples.SmallStep

open Wasm.SmallStep

def arithmeticModule : Module :=
  { funcs :=
      [ { body := [.const 40, .const 2, .add], results := [.i32] }
      , { body := [.const 1, .const 0, .divU], results := [.i32] } ] }

def arithmeticRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := arithmeticModule, host := {} }], entry := ⟨0⟩ }

def arithmeticConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := [.const 40, .const 2, .add],
        resultArity := 1, callerRemainder := [] }
    store := { runtime := arithmeticRuntime, wasm := arithmeticModule.initialStore } }

def divideByZeroConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := [.const 1, .const 0, .divU],
        resultArity := 1, callerRemainder := [] }
    store := { runtime := arithmeticRuntime, wasm := arithmeticModule.initialStore } }

def comparisonModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 7, .const 9, .ltU,
            .const 9, .const 9, .eq,
            .const 0, .eqz ],
          results := [.i32, .i32, .i32] } ] }

def comparisonConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := comparisonModule.funcs[0]!.body,
        resultArity := 3, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := comparisonModule, host := {} }], entry := ⟨0⟩ },
        wasm := comparisonModule.initialStore } }

def memoryModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 16, .const 0x12345678, .store32 0,
            .const 16, .load32 0 ],
          results := [.i32] }
      , { body := [.const 65535, .load32 0], results := [.i32] }
      , { body :=
          [ .const 24, .const 0x1234AB, .store8 0,
            .const 24, .load8U 0 ],
          results := [.i32] } ]
    memory := some { pagesMin := 1 } }

def memoryRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := memoryModule, host := {} }], entry := ⟨0⟩ }

def memoryRoundtripConfig : Config Unit :=
  { expr := .running
      { locals := {},
        code :=
          [ .const 16, .const 0x12345678, .store32 0,
            .const 16, .load32 0 ],
        resultArity := 1, callerRemainder := [] }
    store := { runtime := memoryRuntime, wasm := memoryModule.initialStore } }

def memoryTrapConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := [.const 65535, .load32 0],
        resultArity := 1, callerRemainder := [] }
    store := { runtime := memoryRuntime, wasm := memoryModule.initialStore } }

def memoryResultMatches : RunnerResult Unit → Bool
  | .success [.i32 value] store =>
      value == 0x12345678 && store.wasm.mem.read32 16 == 0x12345678
  | _ => false

def memoryFinalStore : MachineStore Unit :=
  { memoryRoundtripConfig.store with
    wasm :=
      { memoryRoundtripConfig.store.wasm with
        mem := memoryRoundtripConfig.store.wasm.mem.write32 16 0x12345678 } }

def memoryGrowthModule : Module :=
  { funcs :=
      [ { body :=
          [ .memorySize,
            .const 1, .memoryGrow, .memorySize,
            .const 1, .memoryGrow, .memorySize ],
          results := [.i32, .i32, .i32, .i32, .i32] } ]
    memory := some { pagesMin := 1, pagesMax := some 2 } }

def memoryGrowthConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memoryGrowthModule.funcs[0]!.body,
        resultArity := 5, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memoryGrowthModule, host := {} }], entry := ⟨0⟩ },
        wasm := memoryGrowthModule.initialStore } }

def memory64GrowthModule : Module :=
  { funcs :=
      [ { body :=
          [ .memorySize,
            .constI64 1, .memoryGrow, .memorySize,
            .constI64 1, .memoryGrow, .memorySize,
            .constI64 0x100000000, .memoryGrow, .memorySize ],
          results := [.i64, .i64, .i64, .i64, .i64, .i64, .i64] } ]
    memory := some { pagesMin := 1, pagesMax := some 2, is64 := true } }

def memory64GrowthConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memory64GrowthModule.funcs[0]!.body,
        resultArity := 7, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memory64GrowthModule, host := {} }], entry := ⟨0⟩ },
        wasm := memory64GrowthModule.initialStore } }

def memoryFillProgram : Program :=
  [ .const 16, .const 0xAB, .const 4, .memoryFill,
    .const 16, .load32 0,
    .const 32, .load32 0 ]

def memoryFillModule : Module :=
  { funcs := [{ body := memoryFillProgram, results := [.i32, .i32] }]
    memory := some { pagesMin := 1 } }

def memoryFillInitialStore : Store Unit :=
  { memoryFillModule.initialStore (α := Unit) with
    mem := (memoryFillModule.initialStore (α := Unit)).mem.write32
      32 0x12345678 }

def memoryFillConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memoryFillProgram,
        resultArity := 2, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memoryFillModule, host := {} }], entry := ⟨0⟩ },
        wasm := memoryFillInitialStore } }

def memory64FillModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 20, .const 0xCD, .constI64 3, .memoryFill,
            .memorySize],
         results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def memory64FillConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memory64FillModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memory64FillModule, host := {} }], entry := ⟨0⟩ },
        wasm := memory64FillModule.initialStore } }

def overlappingCopyProgram : Program :=
  [ .const 2, .const 0, .const 4, .memoryCopy,
    .const 0, .load32 0,
    .const 2, .load32 0 ]

def overlappingCopyModule : Module :=
  { funcs := [{ body := overlappingCopyProgram, results := [.i32, .i32] }]
    memory := some { pagesMin := 1 } }

def overlappingCopyInitialStore : Store Unit :=
  { overlappingCopyModule.initialStore (α := Unit) with
    mem := (overlappingCopyModule.initialStore (α := Unit)).mem.write32
      0 0x04030201 }

def overlappingCopyConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := overlappingCopyProgram,
        resultArity := 2, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := overlappingCopyModule, host := {} }], entry := ⟨0⟩ },
        wasm := overlappingCopyInitialStore } }

def memory64CopyModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 8, .constI64 0, .constI64 4, .memoryCopy,
            .memorySize],
         results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def memory64CopyInitialStore : Store Unit :=
  { memory64CopyModule.initialStore (α := Unit) with
    mem := (memory64CopyModule.initialStore (α := Unit)).mem.write32
      0 0x12345678 }

def memory64CopyConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memory64CopyModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memory64CopyModule, host := {} }], entry := ⟨0⟩ },
        wasm := memory64CopyInitialStore } }

def memoryInitProgram : Program :=
  [ .const 16, .const 0, .const 4, .memoryInit 0,
    .const 16, .load32 0,
    .dataDrop 0,
    .const 16, .const 0, .const 0, .memoryInit 0 ]

def memoryInitModule : Module :=
  { funcs := [{ body := memoryInitProgram, results := [.i32] }]
    memory := some
      { pagesMin := 1
        data := [{ offset := none, bytes := [1, 2, 3, 4] }] } }

def memoryInitConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memoryInitProgram,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memoryInitModule, host := {} }], entry := ⟨0⟩ },
        wasm := memoryInitModule.initialStore } }

def memory64InitModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 20, .const 1, .const 2, .memoryInit 0,
            .memorySize],
         results := [.i64] }]
    memory := some
      { pagesMin := 1
        is64 := true
        data := [{ offset := none, bytes := [0xAA, 0xBB, 0xCC, 0xDD] }] } }

def memory64InitConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := memory64InitModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := memory64InitModule, host := {} }], entry := ⟨0⟩ },
        wasm := memory64InitModule.initialStore } }

def byteRoundtripConfig : Config Unit :=
  { expr := .running
      { locals := {},
        code :=
          [ .const 24, .const 0x1234AB, .store8 0,
            .const 24, .load8U 0 ],
        resultArity := 1, callerRemainder := [] }
    store := { runtime := memoryRuntime, wasm := memoryModule.initialStore } }

def narrowMemoryProgram : Program :=
  [ .const 24, .const 0x80, .store8 0,
    .const 24, .load8S 0,
    .const 26, .const 0x12348001, .store16 0,
    .const 26, .load16U 0,
    .const 26, .load16S 0 ]

def narrowMemoryModule : Module :=
  { funcs := [{ body := narrowMemoryProgram,
                results := [.i32, .i32, .i32] }]
    memory := some { pagesMin := 1 } }

def narrowMemoryConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := narrowMemoryProgram,
        resultArity := 3, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := narrowMemoryModule, host := {} }], entry := ⟨0⟩ },
        wasm := narrowMemoryModule.initialStore } }

def i64MemoryModule (is64 : Bool) : Module :=
  { funcs :=
      [{ body :=
          (if is64 then
            [ .constI64 32, .constI64 0x0123456789ABCDEF, .store64 0,
              .constI64 32, .load64 0 ]
           else
            [ .const 32, .constI64 0x0123456789ABCDEF, .store64 0,
              .const 32, .load64 0 ]),
         results := [.i64] }]
    memory := some { pagesMin := 1, is64 } }

def i64MemoryConfig (is64 : Bool) : Config Unit :=
  let module := i64MemoryModule is64
  { expr := .running
      { locals := {}, code := module.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module, host := {} }], entry := ⟨0⟩ },
        wasm := module.initialStore } }

def i64MemoryFinalStore (is64 : Bool) : MachineStore Unit :=
  let config := i64MemoryConfig is64
  { config.store with
    wasm :=
      { config.store.wasm with
        mem := config.store.wasm.mem.write64 32 0x0123456789ABCDEF } }

def i32Memory64Module : Module :=
  { funcs :=
      [{ body :=
          [ .constI64 24, .const 0x12345678, .store32 0,
            .constI64 24, .load32 0 ],
         results := [.i32] }]
    memory := some { pagesMin := 1, is64 := true } }

def i32Memory64Config : Config Unit :=
  { expr := .running
      { locals := {}, code := i32Memory64Module.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := i32Memory64Module, host := {} }], entry := ⟨0⟩ },
        wasm := i32Memory64Module.initialStore } }

def i64Load8Config (is64 : Bool) : Config Unit :=
  { expr := .running
      { locals := {},
        code := if is64 then [.constI64 32, .load8UI64 0]
                else [.const 32, .load8UI64 0],
        resultArity := 1, callerRemainder := [] }
    store := i64MemoryFinalStore is64 }

def i64NarrowLoadConfig (is64 : Bool) : Config Unit :=
  let address : Instruction := if is64 then .constI64 32 else .const 32
  { expr := .running
      { locals := {},
        code :=
          [address, .load8SI64 0,
           address, .load16UI64 0,
           address, .load16SI64 0,
           address, .load32UI64 0,
           address, .load32SI64 0],
        resultArity := 5, callerRemainder := [] }
    store := i64MemoryFinalStore is64 }

def i64NarrowStoreModule (is64 : Bool) : Module :=
  let address (n : UInt32) : Instruction :=
    if is64 then .constI64 n.toUInt64 else .const n
  { funcs :=
      [{ body :=
          [ address 40, .constI64 0x0123456789ABCDEF, .store8I64 0,
            address 42, .constI64 0x0123456789ABCDEF, .store16I64 0,
            address 44, .constI64 0x0123456789ABCDEF, .store32I64 0,
            address 40, .load8UI64 0,
            address 42, .load16UI64 0,
            address 44, .load32UI64 0 ],
         results := [.i64, .i64, .i64] }]
    memory := some { pagesMin := 1, is64 } }

def i64NarrowStoreConfig (is64 : Bool) : Config Unit :=
  let module := i64NarrowStoreModule is64
  { expr := .running
      { locals := {}, code := module.funcs[0]!.body,
        resultArity := 3, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module, host := {} }], entry := ⟨0⟩ },
        wasm := module.initialStore } }

def swapProgram : Program :=
  [ .const 0, .load32 0, .localSet 0,
    .const 4, .load32 0, .localSet 1,
    .const 0, .localGet 1, .store32 0,
    .const 4, .localGet 0, .store32 0,
    .const 0, .load32 0,
    .const 4, .load32 0 ]

def swapModule : Module :=
  { funcs :=
      [ { body := swapProgram, locals := [.i32, .i32],
          results := [.i32, .i32] } ]
    memory := some { pagesMin := 1 } }

def swapInitialStore : Store Unit :=
  { swapModule.initialStore (α := Unit) with
    mem := ((swapModule.initialStore (α := Unit)).mem.write32 0 11).write32 4 22 }

def swapRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := swapModule, host := {} }], entry := ⟨0⟩ }

def swapConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0, .i32 0] },
        code := swapProgram, resultArity := 2, callerRemainder := [] }
    store := { runtime := swapRuntime, wasm := swapInitialStore } }

def reverseThreeProgram : Program :=
  [ .const 0, .load32 0, .localSet 0,
    .const 8, .load32 0, .localSet 1,
    .const 0, .localGet 1, .store32 0,
    .const 8, .localGet 0, .store32 0,
    .const 0, .load32 0,
    .const 8, .load32 0 ]

def reverseThreeModule : Module :=
  { funcs :=
      [ { body := reverseThreeProgram, locals := [.i32, .i32],
          results := [.i32, .i32] } ]
    memory := some { pagesMin := 1 } }

def reverseThreeInitialStore : Store Unit :=
  { reverseThreeModule.initialStore (α := Unit) with
    mem :=
      Mem.write32
        (Mem.write32
          (Mem.write32 (reverseThreeModule.initialStore (α := Unit)).mem 0 11)
          4 22)
        8 33 }

def reverseThreeConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0, .i32 0] },
        code := reverseThreeProgram, resultArity := 2, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := reverseThreeModule, host := {} }], entry := ⟨0⟩ },
        wasm := reverseThreeInitialStore } }

def partitionThreeProgram : Program :=
  [ .const 0, .load32 0, .localSet 0,
    .const 4, .load32 0, .localSet 1,
    .const 8, .load32 0, .localSet 2,
    .const 0, .localGet 1, .store32 0,
    .const 4, .localGet 2, .store32 0,
    .const 8, .localGet 0, .store32 0 ]

def partitionThreeModule : Module :=
  { funcs :=
      [ { body := partitionThreeProgram, locals := [.i32, .i32, .i32] } ]
    memory := some { pagesMin := 1 } }

def partitionThreeInitialStore : Store Unit :=
  { partitionThreeModule.initialStore (α := Unit) with
    mem :=
      Mem.write32
        (Mem.write32
          (Mem.write32 (partitionThreeModule.initialStore (α := Unit)).mem 0 33)
          4 11)
        8 22 }

def partitionThreeConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0, .i32 0, .i32 0] },
        code := partitionThreeProgram, resultArity := 0,
        callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := partitionThreeModule, host := {} }], entry := ⟨0⟩ },
        wasm := partitionThreeInitialStore } }

def mergeTwoKeepBody : Program :=
  [ .const 0, .localGet 0, .store32 0,
    .const 4, .localGet 1, .store32 0 ]

def mergeTwoSwapBody : Program :=
  [ .const 0, .localGet 1, .store32 0,
    .const 4, .localGet 0, .store32 0 ]

def mergeTwoProgram : Program :=
  [ .const 0, .load32 0, .localSet 0,
    .const 4, .load32 0, .localSet 1,
    .localGet 0, .localGet 1, .ltU,
    .iff 0 0 mergeTwoKeepBody mergeTwoSwapBody ]

def mergeTwoModule : Module :=
  { funcs :=
      [ { body := mergeTwoProgram, locals := [.i32, .i32] } ]
    memory := some { pagesMin := 1 } }

def mergeTwoInitialStore : Store Unit :=
  { mergeTwoModule.initialStore (α := Unit) with
    mem := ((mergeTwoModule.initialStore (α := Unit)).mem.write32 0 9)
      |>.write32 4 4 }

def mergeTwoConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0, .i32 0] },
        code := mergeTwoProgram, resultArity := 0,
        callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := mergeTwoModule, host := {} }], entry := ⟨0⟩ },
        wasm := mergeTwoInitialStore } }

def mergeTwoKeepInitialStore : Store Unit :=
  { mergeTwoModule.initialStore (α := Unit) with
    mem := ((mergeTwoModule.initialStore (α := Unit)).mem.write32 0 4)
      |>.write32 4 9 }

def mergeTwoKeepConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0, .i32 0] },
        code := mergeTwoProgram, resultArity := 0,
        callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := mergeTwoModule, host := {} }], entry := ⟨0⟩ },
        wasm := mergeTwoKeepInitialStore } }

def controlModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 99,
            .block 0 1 [.const 7, .br 0, .const 8],
            .add ],
          results := [.i32] }
      , { body :=
          [ .const 3, .localSet 0,
            .loop 0 0
              [ .localGet 0, .const 1, .sub, .localSet 0,
                .localGet 0, .br_if 0 ],
            .localGet 0 ],
          locals := [.i32], results := [.i32] }
      , { body :=
          [ .const 1,
            .iff 0 1 [.const 42] [.const 0] ],
          results := [.i32] } ] }

def controlRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := controlModule, host := {} }], entry := ⟨0⟩ }

def blockBranchConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := controlModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store := { runtime := controlRuntime, wasm := controlModule.initialStore } }

def loopConfig : Config Unit :=
  { expr := .running
      { locals := { locals := [.i32 0] }, code := controlModule.funcs[1]!.body,
        resultArity := 1, callerRemainder := [] }
    store := { runtime := controlRuntime, wasm := controlModule.initialStore } }

def ifConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := controlModule.funcs[2]!.body,
        resultArity := 1, callerRemainder := [] }
    store := { runtime := controlRuntime, wasm := controlModule.initialStore } }

def functionLabelBranchModule : Module :=
  { funcs :=
      [ { body := [.const 42, .br 0, .const 0], results := [.i32] }
      , { body :=
          [.block 0 0 [.const 42, .br 1, .const 0], .const 1],
          results := [.i32] } ] }

def functionLabelBranchConfig (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := functionLabelBranchModule.funcs[index]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := functionLabelBranchModule, host := {} }], entry := ⟨0⟩ },
        wasm := functionLabelBranchModule.initialStore } }

def callModule : Module :=
  { funcs :=
      [ { body := [.const 41, .call 1], results := [.i32] }
      , { params := [.i32],
          body := [.localGet 0, .const 1, .add],
          results := [.i32] } ] }

def callRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := callModule, host := {} }], entry := ⟨0⟩ }

def callConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := callModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store := { runtime := callRuntime, wasm := callModule.initialStore } }

def factorialModule : Module :=
  { funcs :=
      [ { params := [.i32],
          body :=
            [ .localGet 0, .eqz,
              .iff 0 1
                [.const 1]
                [ .localGet 0, .localGet 0, .const 1, .sub,
                  .call 0, .mul ] ],
          results := [.i32] } ] }

def factorialRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := factorialModule, host := {} }], entry := ⟨0⟩ }

def factorialConfig : Config Unit :=
  { expr := .running
      { locals := factorialModule.funcs[0]!.toLocals [.i32 5],
        code := factorialModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := factorialRuntime, wasm := factorialModule.initialStore } }

def parametricModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 10, .const 20, .const 1, .select,
            .const 99, .drop ],
          results := [.i32] }
      , { body :=
          [ .const 42,
            .block 0 1
              [.const 99, .const 0, .brTable [0] 0, .drop] ],
          results := [.i32] } ] }

def parametricConfig (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := parametricModule.funcs[index]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := parametricModule, host := {} }], entry := ⟨0⟩ },
        wasm := parametricModule.initialStore } }

def tailCallModule : Module :=
  { funcs :=
      [ { body := [.returnCall 1], results := [.i32] }
      , { body := [.const 42], results := [.i32] } ] }

def tailCallConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := tailCallModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := tailCallModule, host := {} }], entry := ⟨0⟩ },
        wasm := tailCallModule.initialStore } }

def i64ArithmeticModule : Module :=
  { funcs :=
      [ { body :=
          [ .constI64 6, .constI64 7, .mulI64,
            .constI64 2, .addI64, .constI64 1, .subI64 ],
          results := [.i64] } ] }

def i64ArithmeticConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := i64ArithmeticModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := i64ArithmeticModule, host := {} }], entry := ⟨0⟩ },
        wasm := i64ArithmeticModule.initialStore } }

def bitwiseModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 0xF0F0, .const 0x0FF0, .and,
            .const 0xF0F0, .const 0x0FF0, .or,
            .const 0xF0F0, .const 0x0FF0, .xor,
            .const 1, .const 33, .shl,
            .const 0x80000000, .const 1, .shrU,
            .const 0x80000000, .const 1, .shrS,
            .const 0x12345678, .const 8, .rotl,
            .const 0x12345678, .const 8, .rotr ],
          results := List.replicate 8 .i32 }
      , { body :=
          [ .constI64 0xF0F0, .constI64 0x0FF0, .andI64,
            .constI64 1, .constI64 65, .shlI64,
            .constI64 0x8000000000000000, .constI64 1, .shrSI64,
            .constI64 0x0123456789ABCDEF, .constI64 8, .rotlI64,
            .constI64 0x0123456789ABCDEF, .constI64 8, .rotrI64 ],
          results := List.replicate 5 .i64 } ] }

def bitwiseConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := bitwiseModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := bitwiseModule, host := {} }], entry := ⟨0⟩ },
        wasm := bitwiseModule.initialStore } }

def divisionModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 20, .const 3, .divU,
            .const 0xFFFFFFEC, .const 3, .divS,
            .const 20, .const 6, .remU,
            .const 0xFFFFFFEC, .const 6, .remS ],
          results := List.replicate 4 .i32 }
      , { body :=
          [ .constI64 20, .constI64 3, .divUI64,
            .constI64 0xFFFFFFFFFFFFFFEC, .constI64 3, .divSI64,
            .constI64 20, .constI64 6, .remUI64,
            .constI64 0xFFFFFFFFFFFFFFEC, .constI64 6, .remSI64 ],
          results := List.replicate 4 .i64 }
      , { body := [.const 1, .const 0, .remU], results := [.i32] }
      , { body := [.const 0x80000000, .const 0xFFFFFFFF, .divS],
          results := [.i32] }
      , { body :=
          [.constI64 0x8000000000000000, .constI64 0xFFFFFFFFFFFFFFFF, .divSI64],
          results := [.i64] } ] }

def divisionConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := divisionModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := divisionModule, host := {} }], entry := ⟨0⟩ },
        wasm := divisionModule.initialStore } }

def integerComparisonModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 0xFFFFFFFF, .const 0, .ltS,
            .const 0, .const 0xFFFFFFFF, .gtS,
            .const 0xFFFFFFFF, .const 0, .leS,
            .const 0, .const 0xFFFFFFFF, .geS,
            .constI64 0, .eqzI64,
            .constI64 5, .constI64 5, .eqI64,
            .constI64 5, .constI64 6, .neI64,
            .constI64 1, .constI64 2, .ltUI64,
            .constI64 0xFFFFFFFFFFFFFFFF, .constI64 0, .ltSI64,
            .constI64 2, .constI64 1, .gtUI64,
            .constI64 0, .constI64 0xFFFFFFFFFFFFFFFF, .gtSI64,
            .constI64 1, .constI64 1, .leUI64,
            .constI64 0xFFFFFFFFFFFFFFFF, .constI64 0, .leSI64,
            .constI64 2, .constI64 1, .geUI64,
            .constI64 0, .constI64 0xFFFFFFFFFFFFFFFF, .geSI64 ],
          results := List.replicate 15 .i32 } ] }

def integerComparisonConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := integerComparisonModule.funcs[0]!.body,
        resultArity := 15, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := integerComparisonModule, host := {} }], entry := ⟨0⟩ },
        wasm := integerComparisonModule.initialStore } }

def integerConversionModule : Module :=
  { funcs :=
      [ { body :=
          [ .constI64 0x123456789ABCDEF0, .wrapI64,
            .const 0xFFFFFFFF, .extendUI32,
            .const 0xFFFFFFFF, .extendSI32,
            .const 0x80, .extend8S,
            .const 0x8000, .extend16S,
            .constI64 0x80, .extend8SI64,
            .constI64 0x8000, .extend16SI64,
            .constI64 0x80000000, .extend32SI64 ],
          results :=
            [.i32, .i64, .i64, .i32, .i32, .i64, .i64, .i64] } ] }

def integerConversionConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := integerConversionModule.funcs[0]!.body,
        resultArity := 8, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := integerConversionModule, host := {} }], entry := ⟨0⟩ },
        wasm := integerConversionModule.initialStore } }

def referenceModule : Module :=
  { funcs :=
      [ { body :=
          [ .refNull, .refIsNull,
            .refFunc 0, .refIsNull,
            .refNullExtern, .refIsNull,
            .refNullExn, .refIsNull ],
          results := List.replicate 4 .i32 }
      , { body := [.refNull, .refAsNonNull], results := [.funcref] } ] }

def referenceConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := referenceModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := referenceModule, host := {} }], entry := ⟨0⟩ },
        wasm := referenceModule.initialStore } }

def tableModule : Module :=
  { tables := [{ min := 2 }]
    funcs :=
      [ { body :=
          [ .const 0, .refFunc 0, .tableSet 0,
            .const 0, .tableGet 0, .refIsNull,
            .const 1, .tableGet 0, .refIsNull,
            .tableSize 0 ],
          results := [.i32, .i32, .i32] }
      , { body := [.const 2, .tableGet 0], results := [.funcref] } ] }

def tableConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := tableModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := tableModule, host := {} }], entry := ⟨0⟩ },
        wasm := tableModule.initialStore } }

def tableBulkModule : Module :=
  { tables := [{ min := 4, max := some 6 }]
    funcs :=
      [ { body :=
          [ .const 0, .refFunc 0, .const 2, .tableFill 0,
            .const 1, .const 0, .const 3, .tableCopy 0 0,
            .refNull, .const 2, .tableGrow 0,
            .tableSize 0 ],
          results := [.i32, .i32] }
      , { body := [.refNull, .const 3, .tableGrow 0], results := [.i32] }
      , { body := [.const 3, .refNull, .const 2, .tableFill 0],
          results := [] } ] }

def tableBulkConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := tableBulkModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := tableBulkModule, host := {} }], entry := ⟨0⟩ },
        wasm := tableBulkModule.initialStore } }

def indirectCallModule : Module :=
  { types :=
      [{ results := [.i32] }, { results := [.i64] }]
    tables := [{ min := 3 }]
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         funcs := [some 0, some 1, none] }]
    funcs :=
      [ { body := [.const 42], results := [.i32] }
      , { body := [.constI64 7], results := [.i64] }
      , { body := [.const 0, .callIndirect 0 0], results := [.i32] }
      , { body := [.const 0, .returnCallIndirect 0 0], results := [.i32] }
      , { body := [.refFunc 0, .callRef 0], results := [.i32] }
      , { body := [.refFunc 0, .returnCallRef 0], results := [.i32] }
      , { body := [.const 3, .callIndirect 0 0], results := [.i32] }
      , { body := [.const 2, .callIndirect 0 0], results := [.i32] }
      , { body := [.const 1, .callIndirect 0 0], results := [.i32] }
      , { body := [.refNull, .callRef 0], results := [.i32] } ] }

def indirectCallConfig (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := indirectCallModule.funcs[index]!.body,
        resultArity := 1, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := indirectCallModule, host := {} }], entry := ⟨0⟩ },
        wasm := indirectCallModule.initialStore } }

def scalarFloatModule : Module :=
  { funcs :=
      [ { body :=
          [ .f32Const 0x3FC00000,
            .f32Const 0x40000000, .f32Mul,
            .f32Const 0xC0600000, .f32Abs,
            .f32Const 0x40800000, .f32Sqrt,
            .f32Const 0x3F800000,
            .f32Const 0x40000000, .f32Lt ],
          results := [.f32, .f32, .f32, .i32] }
      , { body :=
          [ .f64Const 0x3FF8000000000000,
            .f64Const 0x4004000000000000, .f64Add,
            .f64Const 0x401C000000000000,
            .f64Const 0x4008000000000000, .f64Min,
            .f64Const 0x400C000000000000, .f64Nearest,
            .f64Const 0x4000000000000000,
            .f64Const 0xBFF0000000000000, .f64Copysign ],
          results := [.f64, .f64, .f64, .f64] }
      , { body :=
          [ .const 7, .f32ConvertI32S,
            .constI64 9, .f64ConvertI64U,
            .const 0x3F800000, .f32ReinterpretI32,
            .f64Const 0x4004000000000000, .i64ReinterpretF64,
            .f32Const 0x4079999A, .i32TruncSatF32S ],
          results := [.f32, .f64, .f32, .i64, .i32] }
      , { body :=
          [ .f32Const 0x40F80000, .i32TruncF32S ],
          results := [.i32] }
      , { body := [ .f32Const 0x7FC00000, .i32TruncF32S ],
          results := [.i32] }
      , { body :=
          [ .f64Const 0x7E37E43C8800759C, .i32TruncF64S ],
          results := [.i32] } ] }

def scalarFloatConfig (index resultArity : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := scalarFloatModule.funcs[index]!.body,
        resultArity, callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := scalarFloatModule, host := {} }], entry := ⟨0⟩ },
        wasm := scalarFloatModule.initialStore } }

def floatMemoryModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 32, .f32Const 0x3FA00000, .f32Store 0,
            .constI64 40, .f64Const 0xC01E000000000000, .f64Store 0,
            .const 32, .f32Load 0,
            .constI64 40, .f64Load 0 ],
          results := [.f32, .f64] } ],
    memory := some { pagesMin := 1 } }

def floatMemoryConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := floatMemoryModule.funcs[0]!.body,
        resultArity := 2, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := floatMemoryModule, host := {} }], entry := ⟨0⟩ },
        wasm := floatMemoryModule.initialStore } }

def floatMemoryResultMatches : RunnerResult Unit → Bool
  | .success _ store =>
    store.wasm.mem.read32 32 == 0x3FA00000 &&
      store.wasm.mem.read64 40 == 0xC01E000000000000
  | _ => false

def simdModule : Module :=
  { funcs :=
      [ { body :=
          [ .vConst 1, .vConst 2, .vBinOp (.add .i32x4),
            .vExtractLane .i32x4 false 0 ],
          results := [.i32] },
        { body :=
          [ .vConst 0, .const 42, .vReplaceLane .i32x4 2,
            .vExtractLane .i32x4 false 2 ],
          results := [.i32] } ] }

def simdConfig (functionIndex : Nat) : Config Unit :=
  { expr := .running
      { locals := {}, code := simdModule.funcs[functionIndex]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := simdModule, host := {} }], entry := ⟨0⟩ },
        wasm := simdModule.initialStore } }

def simdMemoryValue : BitVec 128 :=
  0x112233445566778899AABBCCDDEEFF00

def simdMemoryModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 64, .vConst simdMemoryValue, .v128Store 0,
            .const 64, .v128Load 0 ],
          results := [.v128] } ],
    memory := some { pagesMin := 1 } }

def simdMemoryConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := simdMemoryModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := simdMemoryModule, host := {} }], entry := ⟨0⟩ },
        wasm := simdMemoryModule.initialStore } }

def simdMemoryPhysicalResult : RunnerResult Unit → Bool
  | .success _ store =>
    store.wasm.mem.read64 64 == UInt64.ofNat simdMemoryValue.toNat &&
      store.wasm.mem.read64 72 ==
        UInt64.ofNat (simdMemoryValue.toNat / 2 ^ 64)
  | _ => false

def simdMemoryVariantsModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 96, .constI64 0x8070605040302010, .store64 0,
            .const 96, .v128LoadExt 8 false 0 ],
          results := [.v128] },
        { body :=
          [ .const 104, .const 0x1234, .store16 0,
            .const 104, .v128LoadSplat 16 0 ],
          results := [.v128] },
        { body :=
          [ .const 108, .const 0x89ABCDEF, .store32 0,
            .const 108, .v128LoadZero 32 0 ],
          results := [.v128] },
        { body :=
          [ .const 120, .vConst simdMemoryValue, .v128StoreLane 16 2 0,
            .const 120, .vConst 0, .v128LoadLane 16 5 0,
            .vExtractLane .i16x8 false 5 ],
          results := [.i32] } ],
    memory := some { pagesMin := 1 } }

def simdMemoryVariantsConfig (functionIndex : Nat) : Config Unit :=
  { expr := .running
      { locals := {},
        code := simdMemoryVariantsModule.funcs[functionIndex]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := simdMemoryVariantsModule, host := {} }], entry := ⟨0⟩ },
        wasm := simdMemoryVariantsModule.initialStore } }

def crossMemoryModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 64, .const 32, .const 4, .memoryCopyBetween 0 1,
            .const 64, .load32 0 ],
          results := [.i32] } ],
    memory := some { pagesMin := 1 },
    extraMemories := [{ pagesMin := 1 }] }

def crossMemoryInitialStore : Store Unit :=
  let initial := crossMemoryModule.initialStore
  { initial with
    extraMems :=
      initial.extraMems.set 0
        (initial.extraMems[0]!.write32 32 0xC0DEC0DE) }

def crossMemoryConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := crossMemoryModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := crossMemoryModule, host := {} }], entry := ⟨0⟩ },
        wasm := crossMemoryInitialStore } }

def crossMemoryPhysicalResult : RunnerResult Unit → Bool
  | .success _ store =>
    store.wasm.mem.read32 64 == 0xC0DEC0DE &&
      store.wasm.extraMems[0]!.read32 32 == 0xC0DEC0DE
  | _ => false

def indexedMemoryModule : Module :=
  { funcs :=
      [ { body :=
          [ .const 24, .const 0xA1B2C3D4, .memOp 1 (.store32 0),
            .const 24, .memOp 1 (.load32 0) ],
          results := [.i32] } ],
    memory := some { pagesMin := 1 },
    extraMemories := [{ pagesMin := 1 }] }

def indexedMemoryConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := indexedMemoryModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := indexedMemoryModule, host := {} }], entry := ⟨0⟩ },
        wasm := indexedMemoryModule.initialStore } }

def indexedMemoryResultMatches : RunnerResult Unit → Bool
  | .success [.i32 value] store =>
      value == 0xA1B2C3D4 &&
        store.wasm.mem.read32 24 == 0 &&
        store.wasm.extraMems[0]!.read32 24 == 0xA1B2C3D4
  | _ => false

def smallStepHost : HostFn Unit :=
  { params := [.i32]
    results := [.i32]
    invoke := fun store args =>
      match args with
      | [.i32 value] =>
        .Return [.i32 (value + 1)]
          { store with mem := store.mem.write32 200 value }
      | _ => .Trap store "small-step host: bad arguments" }

def smallStepHostEnv : HostEnv Unit :=
  { funcs := [smallStepHost] }

def smallStepHostModule : Module :=
  { imports :=
      [{ «module» := "env", name := "write_and_increment",
         params := [.i32], results := [.i32] }]
    funcs :=
      [{ params := [.i32],
         body := [.localGet 0, .call 0],
         results := [.i32] }]
    memory := some { pagesMin := 1 } }

def smallStepHostRuntime : RuntimeEnv Unit :=
  { instances := #[{ module := smallStepHostModule, host := smallStepHostEnv }], entry := ⟨0⟩ }

def smallStepHostConfig : Config Unit :=
  { expr := .running
      { locals := smallStepHostModule.funcs[0]!.toLocals [.i32 41],
        code := smallStepHostModule.funcs[0]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := smallStepHostRuntime,
        wasm := smallStepHostModule.initialStore } }

def smallStepHostPhysicalResult : RunnerResult Unit → Bool
  | .success values store =>
    values == [.i32 42] && store.wasm.mem.read32 200 == 41
  | _ => false

def smallStepHostEntryConfig : Config Unit :=
  { expr := .running
      { locals := { values := [.i32 10] },
        code := [.call 0], resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := smallStepHostRuntime,
        wasm := smallStepHostModule.initialStore } }

def smallStepTrapHost : HostFn Unit :=
  { invoke := fun store _ =>
      .Trap { store with mem := store.mem.write8 255 0xAB } "host abort" }

def smallStepTrapModule : Module :=
  { imports := [{ «module» := "env", name := "abort" }]
    funcs := [{ body := [.call 0, .unreachable] }]
    memory := some { pagesMin := 1 } }

def smallStepTrapConfig : Config Unit :=
  { expr := .running
      { locals := {}, code := smallStepTrapModule.funcs[0]!.body,
        resultArity := 0, callerRemainder := [] },
    store :=
      { runtime :=
          { instances := #[{ module := smallStepTrapModule, host := { funcs := [smallStepTrapHost] } }],
            entry := ⟨0⟩ },
        wasm := smallStepTrapModule.initialStore } }

def smallStepHostTrapResult : RunnerResult Unit → Bool
  | .trapped (.host "host abort") store =>
    store.wasm.mem.read8 255 == 0xAB
  | _ => false

def smallStepHostDispatchModule : Module :=
  { types := [{ params := [.i32], results := [.i32] }]
    imports :=
      [{ «module» := "env", name := "write_and_increment",
         params := [.i32], results := [.i32] }]
    funcs :=
      [ { params := [.i32],
          body := [.localGet 0, .const 0, .callIndirect 0 0],
          results := [.i32] },
        { params := [.i32],
          body := [.localGet 0, .refFunc 0, .callRef 0],
          results := [.i32] } ]
    tables := [{ min := 1 }]
    elements := [{ tableIdx := some 0, offset := some 0, funcs := [some 0] }]
    memory := some { pagesMin := 1 } }

def smallStepHostDispatchConfig (localFunctionIndex : Nat) : Config Unit :=
  { expr := .running
      { locals :=
          smallStepHostDispatchModule.funcs[localFunctionIndex]!.toLocals
            [.i32 41],
        code := smallStepHostDispatchModule.funcs[localFunctionIndex]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime :=
          { instances := #[{ module := smallStepHostDispatchModule, host := smallStepHostEnv }],
            entry := ⟨0⟩ },
        wasm := smallStepHostDispatchModule.initialStore } }

def smallStepGcModule : Module :=
  { gcTypes :=
      [{ comp := .struct [{ storage := .val .i32 }] }]
    funcs :=
      [ { body :=
          [.const 0xFFFFFFFF, .gc .refI31, .gc .i31GetU],
          results := [.i32] },
        { body :=
          [.const 7, .gc (.structNew 0), .gc (.structGet 0 0)],
          results := [.i32] } ] }

def smallStepGcConfig (functionIndex : Nat) : Config Unit :=
  { expr := .running
      { locals := {},
        code := smallStepGcModule.funcs[functionIndex]!.body,
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := smallStepGcModule, host := {} }], entry := ⟨0⟩ },
        wasm := smallStepGcModule.initialStore } }

def smallStepGcPhysicalResult : RunnerResult Unit → Bool
  | .success [.i32 7] store => store.wasm.gcHeap.length == 1
  | _ => false

def smallStepGcNullI31Config : Config Unit :=
  { expr := .running
      { locals := {},
        code := [.gc .refNullAny, .gc .i31GetU],
        resultArity := 1, callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := smallStepGcModule, host := {} }], entry := ⟨0⟩ },
        wasm := smallStepGcModule.initialStore } }

def smallStepExceptionModule : Module :=
  { tags := [{ params := [.i32] }]
    funcs :=
      [ { body :=
          [ .block 0 1
              [ .tryTable 0 0 [.catch 0 0]
                  [.const 42, .throwI 0] ] ],
          results := [.i32] },
        { body := [.const 17, .throwI 0] },
        { body := [.const 31, .throwI 0] },
        { body :=
          [ .block 0 1
              [ .tryTable 0 0 [.catch 0 0] [.call 2] ] ],
          results := [.i32] },
        { body :=
          [ .block 0 2
              [ .tryTable 0 0 [.catchRef 0 0]
                  [.const 9, .throwI 0] ],
            .throwRef ] } ] }

def smallStepExceptionConfig (functionIndex : Nat) : Config Unit :=
  { expr := .running
      { locals := {},
        code := smallStepExceptionModule.funcs[functionIndex]!.body,
        resultArity := smallStepExceptionModule.funcs[functionIndex]!.results.length,
        callerRemainder := [] },
    store :=
      { runtime := { instances := #[{ module := smallStepExceptionModule, host := {} }], entry := ⟨0⟩ },
        wasm := smallStepExceptionModule.initialStore } }

def smallStepCatchRefPhysicalResult : RunnerResult Unit → Bool
  | .trapped (.uncaughtException 0 [.i32 9]) store =>
    store.wasm.exns.length == 1
  | _ => false

end Wasm.Examples.SmallStep

namespace Wasm

open SmallStep

private def memI64InitBytes : List UInt8 :=
  [0x88, 0xFF, 0x66, 0x55, 0x44, 0x33, 0x22, 0xFF]

def load64Body : Program := [.const 0, .load64 0]

def load8UI64Body : Program := [.const 1, .load8UI64 0]

def load8SI64Body : Program := [.const 1, .load8SI64 0]

def load16UI64Body : Program := [.const 0, .load16UI64 0]

def load16SI64Body : Program := [.const 0, .load16SI64 0]

def load32UI64Body : Program := [.const 4, .load32UI64 0]

def load32SI64Body : Program := [.const 4, .load32SI64 0]

def store8I64RoundtripBody : Program := [
  .const 8, .constI64 0xABCD, .store8I64 0, .const 8, .load8UI64 0
]

def store16I64RoundtripBody : Program := [
  .const 8, .constI64 0xABCDEF, .store16I64 0, .const 8, .load16UI64 0
]

def store32I64RoundtripBody : Program := [
  .const 8, .constI64 0xABCDEF01, .store32I64 0, .const 8, .load32UI64 0
]

def store64RoundtripBody : Program := [
  .const 16, .constI64 0x1122334455667788, .store64 0, .const 16, .load64 0
]

def i64MemModule : Module :=
  { funcs :=
      [ { body := load64Body, results := [.i64] }
      , { body := load8UI64Body, results := [.i64] }
      , { body := load8SI64Body, results := [.i64] }
      , { body := load16UI64Body, results := [.i64] }
      , { body := load16SI64Body, results := [.i64] }
      , { body := load32UI64Body, results := [.i64] }
      , { body := load32SI64Body, results := [.i64] }
      , { body := store8I64RoundtripBody, results := [.i64] }
      , { body := store16I64RoundtripBody, results := [.i64] }
      , { body := store32I64RoundtripBody, results := [.i64] }
      , { body := store64RoundtripBody, results := [.i64] } ]
    memory := some { pagesMin := 1, data := [{ offset := some 0, bytes := memI64InitBytes }] } }

def i64MemStore : MachineStore Unit :=
  { runtime := { instances := #[{ module := i64MemModule, host := {} }], entry := ⟨0⟩ }
    wasm := i64MemModule.initialStore }

def i64MemConfig (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}
        code := i64MemModule.funcs[index]!.body
        resultArity := 1
        callerRemainder := [] }
    store := i64MemStore }

def f64Arith : Program :=
  [ .f64Const 0x4000000000000000, .f64Const 0x4008000000000000, .f64Add,
    .f64Const 0x4010000000000000, .f64Mul ]

def f32Arith : Program :=
  [ .f32Const 0x3FC00000, .f32Const 0x40000000, .f32Mul ]

def f64Compare : Program :=
  [ .f64Const 0x4000000000000000, .f64Const 0x4008000000000000, .f64Lt ]

def f64Root : Program :=
  [ .f64Const 0x4022000000000000, .f64Sqrt ]

def f64Minimum : Program :=
  [ .f64Const 0x4008000000000000, .f64Const 0x4000000000000000, .f64Min ]

def convRoundtrip : Program :=
  [ .const 7, .f64ConvertI32S, .i32TruncF64S ]

def reinterpret : Program :=
  [ .const 0x3f800000, .f32ReinterpretI32 ]

def memRoundtrip : Program :=
  [ .const 0, .f64Const 0x400C000000000000, .f64Store 0,
    .const 0, .f64Load 0 ]

def floatModule : Module :=
  { funcs :=
      [ { body := f64Arith,     results := [.f64] }
      , { body := f32Arith,     results := [.f32] }
      , { body := f64Compare,   results := [.i32] }
      , { body := f64Root,      results := [.f64] }
      , { body := f64Minimum,   results := [.f64] }
      , { body := convRoundtrip, results := [.i32] }
      , { body := reinterpret,  results := [.f32] }
      , { body := memRoundtrip, results := [.f64] } ]
    memory := some { pagesMin := 1 } }

def floatConfig (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}
        code := floatModule.funcs[index]!.body
        resultArity := floatModule.funcs[index]!.results.length
        callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := floatModule, host := {} }], entry := ⟨0⟩ }
        wasm := floatModule.initialStore } }

private def memNarrowI32InitBytes : List UInt8 :=
  [0x42, 0xFF, 0xCD, 0xAB, 0xCD, 0xFF, 0, 0]

def load8UBody : Program := [.const 0, .load8U 0]

def load8SBody : Program := [.const 1, .load8S 0]

def load16UBody : Program := [.const 2, .load16U 0]

def load16SBody : Program := [.const 4, .load16S 0]

def store8RoundtripBody : Program := [
  .const 0, .const 0xAB, .store8 0, .const 0, .load8U 0
]

def store16RoundtripBody : Program := [
  .const 4, .const 0xABCD, .store16 0, .const 4, .load16U 0
]

def narrowI32Module : Module :=
  { funcs :=
      [ { body := load8UBody, results := [.i32] }
      , { body := load8SBody, results := [.i32] }
      , { body := load16UBody, results := [.i32] }
      , { body := load16SBody, results := [.i32] }
      , { body := store8RoundtripBody, results := [.i32] }
      , { body := store16RoundtripBody, results := [.i32] } ]
    memory := some { pagesMin := 1, data := [{ offset := some 0, bytes := memNarrowI32InitBytes }] } }

def narrowI32Store : MachineStore Unit :=
  { runtime := { instances := #[{ module := narrowI32Module, host := {} }], entry := ⟨0⟩ }
    wasm := narrowI32Module.initialStore }

def narrowI32Config (index : Nat) : Config Unit :=
  { expr := .running
      { locals := {}
        code := narrowI32Module.funcs[index]!.body
        resultArity := 1
        callerRemainder := [] }
    store := narrowI32Store }

def memModule : Module :=
  { funcs := [{ body := [.const 7], results := [.i32] }]
    memory := some
      { pagesMin := 1
        data := [{ offset := some 0, bytes := [0x42, 0x43, 0x44, 0x45] }] } }

def replaceBody : Program := [
  .const 0,
  .load32 0,
  .localSet 1,
  .const 0,
  .localGet 0,
  .store32 0,
  .localGet 1
]

def replaceModule : Module :=
  { funcs := [{ params := [.i32], locals := [.i32], body := replaceBody, results := [.i32] }]
    memory := some { pagesMin := 1, data := [{ offset := some 0, bytes := [42, 0, 0, 0] }] } }

def tickBody : Program := [
  .globalGet 0,
  .globalGet 0,
  .const 1,
  .add,
  .globalSet 0
]

def tickModule : Module :=
  { funcs := [{ body := tickBody, results := [.i32] }]
    globals := [{ init := .i32 0 }] }

namespace CallIndirectSubtype

def Impl : Program := [.localGet 0, .const 1000, .add]

def F : Program := [.const 7, .const 0, .callIndirect 1 0]

def G : Program := [.const 7, .const 0, .returnCallIndirect 1 0]

def m : Module :=
  { types    := [{ params := [.i32], results := [.i32] },   -- 0: $super
                 { params := [.i32], results := [.i32] }]    -- 1: $sub
    gcTypes  := [{ comp := .func { params := [.i32], results := [.i32] }, super := none,   «final» := false },
                 { comp := .func { params := [.i32], results := [.i32] }, super := some 0, «final» := true }]
    funcs    := [{ params := [.i32], body := Impl, results := [.i32], typeIdx := some 0 },   -- 0: $impl : $super
                 { params := [],     body := F,    results := [.i32] },                       -- 1: f
                 { params := [],     body := G,    results := [.i32] }]                        -- 2: g
    tables   := [{ min := 1 }]
    elements := [{ tableIdx := some 0, offset := some 0, funcs := [some 0] }] }

def callConfig : Config Unit :=
  { expr := .running
      { locals := {}
        code := F
        resultArity := 1
        callerRemainder := [] }
    store := { runtime := { instances := #[{ module := m, host := {} }], entry := ⟨0⟩ }, wasm := m.initialStore } }

end CallIndirectSubtype

namespace HostDispatch

def incHost : HostFn Unit :=
  { params := [.i32]
    results := [.i32]
    invoke := fun st args => match args with
      | [.i32 x] => .Return [.i32 (x + 1)] st
      | _ => .Trap st "inc: bad arity" }

def incEnv : HostEnv Unit := { funcs := [incHost] }

def incModule : Module :=
  { imports := [{
      «module» := "env", name := "inc"
      params := [.i32], results := [.i32] }]
    funcs := [{
      params := [.i32]
      body := [.localGet 0, .call 0]
      results := [.i32] }] }

def abortHost : HostFn Unit :=
  { invoke := fun st _ => .Trap st "host abort" }

def abortEnv : HostEnv Unit := { funcs := [abortHost] }

def abortModule : Module :=
  { imports := [{ «module» := "env", name := "abort" }]
    funcs := [{ body := [.call 0, .unreachable] }] }

def memLoadHost : HostFn Unit :=
  { params := [.i32]
    results := [.i32]
    invoke := fun st args => match args with
      | [.i32 addr] =>
        if addr.toNat + 4 > st.mem.pages * 65536 then
          .Trap st "memLoad: out of bounds"
        else
          .Return [.i32 (st.mem.read32 addr)] st
      | _ => .Trap st "memLoad: bad arity" }

def memLoadEnv : HostEnv Unit := { funcs := [memLoadHost] }

def memLoadModule : Module :=
  { imports := [{
      «module» := "env", name := "memLoad"
      params := [.i32], results := [.i32] }]
    funcs := [{
      params := [.i32]
      body := [.localGet 0, .call 0]
      results := [.i32] }]
    memory := some {
      pagesMin := 1
      data := [{ offset := some 0, bytes := [42, 0, 0, 0] }] } }

private def internalConfig (m : Module) (env : HostEnv Unit)
    (args : List Value) : Config Unit :=
  { expr := .running
      { locals := m.funcs[0]!.toLocals args.reverse
        code := m.funcs[0]!.body
        resultArity := m.funcs[0]!.results.length
        callerRemainder := [] }
    store :=
      { runtime := { instances := #[{ module := m, host := env }], entry := ⟨0⟩ }
        wasm := m.initialStore } }

def incConfig : Config Unit :=
  internalConfig incModule incEnv [.i32 41]

def abortConfig : Config Unit :=
  internalConfig abortModule abortEnv []

def memLoadConfig : Config Unit :=
  internalConfig memLoadModule memLoadEnv [.i32 0]

end HostDispatch

open Wasm.Examples

open Wasm.SmallStep

namespace RefCastFuncType

def Impl : Program := [.localGet 0, .const 1, .add]

def TestSame : Program := [.refFunc 0, .gc (.refTest false (.concrete 0))]

def TestTwin : Program := [.refFunc 0, .gc (.refTest false (.concrete 1))]

def TestSub : Program := [.refFunc 1, .gc (.refTest false (.concrete 0))]

def TestSuper : Program := [.refFunc 0, .gc (.refTest false (.concrete 2))]

def CastCall : Program :=
  [.const 5, .refFunc 0, .gc (.refCast false (.concrete 0)), .callRef 0]

def CastSuper : Program := [.refFunc 0, .gc (.refCast false (.concrete 2))]

def TestNullOk  : Program := [.refNull, .gc (.refTest true  (.concrete 0))]

def TestNullNot : Program := [.refNull, .gc (.refTest false (.concrete 0))]

def m : Module :=
  { types   := [{ params := [.i32], results := [.i32] },
                { params := [.i32], results := [.i32] },
                { params := [.i32], results := [.i32] }]
    gcTypes := [{ comp := .func { params := [.i32], results := [.i32] }, «final» := false },  -- 0: $ft
                { comp := .func { params := [.i32], results := [.i32] }, «final» := false },  -- 1: twin of $ft
                { comp := .func { params := [.i32], results := [.i32] }, super := some 0 }]   -- 2: $sub <: $ft
    funcs   := [{ params := [.i32], body := Impl, results := [.i32], typeIdx := some 0 },  -- 0: impl : $ft
                { params := [.i32], body := Impl, results := [.i32], typeIdx := some 2 },  -- 1: subImpl : $sub
                { body := TestSame,    results := [.i32] },   -- 2
                { body := TestTwin,    results := [.i32] },   -- 3
                { body := TestSub,     results := [.i32] },   -- 4
                { body := TestSuper,   results := [.i32] },   -- 5
                { body := CastCall,    results := [.i32] },   -- 6
                { body := CastSuper,   results := [.funcref] },  -- 7
                { body := TestNullOk,  results := [.i32] },   -- 8
                { body := TestNullNot, results := [.i32] }] } -- 9

def StructTwin : Program :=
  [.const 7, .gc (.structNew 0), .gc (.refTest false (.concrete 1))]

def StructOther : Program :=
  [.const 7, .gc (.structNew 0), .gc (.refTest false (.concrete 2))]

def structM : Module :=
  { gcTypes := [{ comp := .struct [{ storage := .val .i32 }] },              -- 0: $a
                { comp := .struct [{ storage := .val .i32 }] },              -- 1: $b, twin of $a
                { comp := .struct [{ storage := .val .i64 }] },              -- 2: different shape
                { comp := .struct [{ storage := .val .i32 }], recGroup := some 3 },
                { comp := .struct [{ storage := .val .i32 }], recGroup := some 3 }]
    funcs   := [{ body := StructTwin,  results := [.i32] },   -- 0
                { body := StructOther, results := [.i32] }] } -- 1

end RefCastFuncType

end Wasm

/-! ## Decision proofs -/

namespace Wasm.Examples.SmallStep

open Wasm.SmallStep

theorem arithmetic_small_step :
    (runSteps 4 arithmeticConfig).result.values? = some [.i32 42] := by decide +kernel

theorem arithmetic_matches_big_step :
    (runSteps 4 arithmeticConfig).result.values? =
      some (runValues 4 arithmeticModule 0 arithmeticModule.initialStore []) := by decide +kernel

theorem divide_by_zero_is_structured :
    ((runSteps 3 divideByZeroConfig).result.trapReason? ==
      some .integerDivideByZero) = true := by decide +kernel

theorem comparisons_small_step :
    (runSteps 11 comparisonConfig).result.values? =
      some [.i32 1, .i32 1, .i32 1] := by decide +kernel

theorem comparisons_match_big_step :
    (runSteps 11 comparisonConfig).result.values? =
      some (runValues 11 comparisonModule 0 comparisonModule.initialStore []) := by decide +kernel

theorem memory_roundtrip_result_matches :
    memoryResultMatches (runSteps 6 memoryRoundtripConfig).result = true := by decide +kernel

theorem memory_roundtrip_frames_disjoint_word :
    memoryFinalStore.wasm.mem.read32 32 =
      memoryRoundtripConfig.store.wasm.mem.read32 32 := by decide +kernel

theorem memory_roundtrip_matches_big_step :
    (runSteps 6 memoryRoundtripConfig).result.values? =
      some (runValues 6 memoryModule 0 memoryModule.initialStore []) := by decide +kernel

theorem memory_out_of_bounds_is_structured :
    ((runSteps 3 memoryTrapConfig).result.trapReason? ==
        some .integerDivideByZero) = false ∧
      ((runSteps 3 memoryTrapConfig).result.trapReason? ==
        some .outOfBoundsMemory) = true := by decide +kernel

theorem memory_growth_matches_big_step :
    (runSteps 8 memoryGrowthConfig).result.values? =
      some (runValues 20 memoryGrowthModule 0
        memoryGrowthModule.initialStore []) := by decide +kernel

theorem memory64_growth_matches_big_step :
    (runSteps 11 memory64GrowthConfig).result.values? =
      some (runValues 24 memory64GrowthModule 0
        memory64GrowthModule.initialStore []) := by decide +kernel

theorem memory_fill_matches_big_step :
    (runSteps 9 memoryFillConfig).result.values? =
      some (runValues 16 memoryFillModule 0 memoryFillInitialStore []) := by decide +kernel

theorem memory64_fill_matches_big_step :
    (runSteps 6 memory64FillConfig).result.values? =
      some (runValues 14 memory64FillModule 0
        memory64FillModule.initialStore []) := by decide +kernel

theorem overlapping_copy_matches_big_step :
    (runSteps 9 overlappingCopyConfig).result.values? =
      some (runValues 16 overlappingCopyModule 0
        overlappingCopyInitialStore []) := by decide +kernel

theorem memory64_copy_matches_big_step :
    (runSteps 6 memory64CopyConfig).result.values? =
      some (runValues 14 memory64CopyModule 0
        memory64CopyInitialStore []) := by decide +kernel

theorem memory_init_matches_big_step :
    (runSteps 12 memoryInitConfig).result.values? =
      some (runValues 24 memoryInitModule 0
        memoryInitModule.initialStore []) := by decide +kernel

theorem memory64_init_matches_big_step :
    (runSteps 6 memory64InitConfig).result.values? =
      some (runValues 14 memory64InitModule 0
        memory64InitModule.initialStore []) := by decide +kernel

theorem byte_roundtrip_matches_big_step :
    (runSteps 6 byteRoundtripConfig).result.values? =
      some (runValues 6 memoryModule 2 memoryModule.initialStore []) := by decide +kernel

theorem narrow_memory_matches_big_step :
    (runSteps 13 narrowMemoryConfig).result.values? =
      some (runValues 20 narrowMemoryModule 0
        narrowMemoryModule.initialStore []) := by decide +kernel

theorem i64_memory_matches_big_step :
    (runSteps 6 (i64MemoryConfig false)).result.values? =
        some (runValues 10 (i64MemoryModule false) 0
          (i64MemoryModule false).initialStore []) ∧
      (runSteps 6 (i64MemoryConfig true)).result.values? =
        some (runValues 10 (i64MemoryModule true) 0
          (i64MemoryModule true).initialStore []) := by decide +kernel

theorem i32_memory64_matches_big_step :
    (runSteps 6 i32Memory64Config).result.values? =
      some (runValues 10 i32Memory64Module 0
        i32Memory64Module.initialStore []) := by decide +kernel

theorem i64_load8_u_memory32 :
    (runSteps 3 (i64Load8Config false)).result.values? =
      some [.i64 0xEF] := by decide +kernel

theorem i64_load8_u_memory64 :
    (runSteps 3 (i64Load8Config true)).result.values? =
      some [.i64 0xEF] := by decide +kernel

theorem i64_narrow_loads_memory32 :
    (runSteps 11 (i64NarrowLoadConfig false)).result.values? =
      some
        [.i64 0xFFFFFFFF89ABCDEF, .i64 0x89ABCDEF,
          .i64 0xFFFFFFFFFFFFCDEF, .i64 0xCDEF,
          .i64 0xFFFFFFFFFFFFFFEF] := by decide +kernel

theorem i64_narrow_loads_memory64 :
    (runSteps 11 (i64NarrowLoadConfig true)).result.values? =
      some
        [.i64 0xFFFFFFFF89ABCDEF, .i64 0x89ABCDEF,
          .i64 0xFFFFFFFFFFFFCDEF, .i64 0xCDEF,
          .i64 0xFFFFFFFFFFFFFFEF] := by decide +kernel

theorem i64_narrow_store_matches_big_step :
    (runSteps 16 (i64NarrowStoreConfig false)).result.values? =
        some (runValues 24 (i64NarrowStoreModule false) 0
          (i64NarrowStoreModule false).initialStore []) ∧
      (runSteps 16 (i64NarrowStoreConfig true)).result.values? =
        some (runValues 24 (i64NarrowStoreModule true) 0
          (i64NarrowStoreModule true).initialStore []) := by decide +kernel

theorem swap_matches_big_step :
    (runSteps 17 swapConfig).result.values? =
      some (runValues 17 swapModule 0 swapInitialStore []) := by decide +kernel

theorem reverse_three_matches_big_step :
    (runSteps 17 reverseThreeConfig).result.values? =
      some (runValues 17 reverseThreeModule 0 reverseThreeInitialStore []) := by decide +kernel

theorem partition_three_matches_big_step :
    (runSteps 19 partitionThreeConfig).result.values? =
      some (runValues 19 partitionThreeModule 0 partitionThreeInitialStore []) := by decide +kernel

theorem merge_two_matches_big_step :
    (runSteps 18 mergeTwoConfig).result.values? =
      some (runValues 18 mergeTwoModule 0 mergeTwoInitialStore []) := by decide +kernel

theorem merge_two_both_branches_match_big_step :
    (runSteps 18 mergeTwoConfig).result.values? =
        some (runValues 18 mergeTwoModule 0 mergeTwoInitialStore []) ∧
      (runSteps 18 mergeTwoKeepConfig).result.values? =
        some (runValues 18 mergeTwoModule 0 mergeTwoKeepInitialStore []) := by decide +kernel

theorem block_branch_small_step :
    (runSteps 7 blockBranchConfig).result.values? = some [.i32 106] := by decide +kernel

theorem loop_small_step :
    (runSteps 24 loopConfig).result.values? = some [.i32 0] := by decide +kernel

theorem if_small_step :
    (runSteps 5 ifConfig).result.values? = some [.i32 42] := by decide +kernel

theorem control_matches_big_step :
    (runSteps 7 blockBranchConfig).result.values? =
        some (runValues 12 controlModule 0 controlModule.initialStore []) ∧
      (runSteps 24 loopConfig).result.values? =
        some (runValues 30 controlModule 1 controlModule.initialStore []) ∧
      (runSteps 5 ifConfig).result.values? =
        some (runValues 12 controlModule 2 controlModule.initialStore []) := by decide +kernel

theorem branch_to_function_label :
    (runSteps 3 (functionLabelBranchConfig 0)).result.values? =
      some [.i32 42] := by decide +kernel

theorem branch_through_block_to_function_label :
    (runSteps 4 (functionLabelBranchConfig 1)).result.values? =
      some [.i32 42] := by decide +kernel

theorem function_label_branch_matches_big_step :
    (runSteps 3 (functionLabelBranchConfig 0)).result.values? =
        some (runValues 8 functionLabelBranchModule 0
          functionLabelBranchModule.initialStore []) ∧
      (runSteps 4 (functionLabelBranchConfig 1)).result.values? =
        some (runValues 8 functionLabelBranchModule 1
          functionLabelBranchModule.initialStore []) := by decide +kernel

theorem direct_call_small_step :
    (runSteps 7 callConfig).result.values? = some [.i32 42] := by decide +kernel

theorem direct_call_matches_big_step :
    (runSteps 7 callConfig).result.values? =
      some (runValues 12 callModule 0 callModule.initialStore []) := by decide +kernel

theorem factorial_small_step :
    (runSteps 61 factorialConfig).result.values? = some [.i32 120] := by decide +kernel

theorem select_and_drop_small_step :
    (runSteps 7 (parametricConfig 0)).result.values? = some [.i32 10] := by decide +kernel

theorem br_table_small_step :
    (runSteps 6 (parametricConfig 1)).result.values? = some [.i32 99] := by decide +kernel

theorem parametric_matches_big_step :
    (runSteps 7 (parametricConfig 0)).result.values? =
        some (runValues 12 parametricModule 0 parametricModule.initialStore []) ∧
      (runSteps 6 (parametricConfig 1)).result.values? =
        some (runValues 12 parametricModule 1 parametricModule.initialStore []) := by decide +kernel

theorem tail_call_small_step :
    (runSteps 3 tailCallConfig).result.values? = some [.i32 42] := by decide +kernel

theorem tail_call_matches_big_step :
    (runSteps 3 tailCallConfig).result.values? =
      some (runValues 8 tailCallModule 0 tailCallModule.initialStore []) := by decide +kernel

theorem i64_arithmetic_small_step :
    (runSteps 8 i64ArithmeticConfig).result.values? = some [.i64 43] := by decide +kernel

theorem i64_arithmetic_matches_big_step :
    (runSteps 8 i64ArithmeticConfig).result.values? =
      some (runValues 12 i64ArithmeticModule 0
        i64ArithmeticModule.initialStore []) := by decide +kernel

theorem i32_bitwise_small_step :
    (runSteps 25 (bitwiseConfig 0 8)).result.values? =
      some
        [.i32 0x78123456, .i32 0x34567812,
          .i32 0xC0000000, .i32 0x40000000,
          .i32 2, .i32 0xFF00, .i32 0xFFF0, .i32 0x00F0] := by decide +kernel

theorem i64_bitwise_small_step :
    (runSteps 16 (bitwiseConfig 1 5)).result.values? =
      some
        [.i64 0xEF0123456789ABCD, .i64 0x23456789ABCDEF01,
          .i64 0xC000000000000000, .i64 2, .i64 0x00F0] := by decide +kernel

theorem bitwise_matches_big_step :
    (runSteps 25 (bitwiseConfig 0 8)).result.values? =
        some (runValues 40 bitwiseModule 0 bitwiseModule.initialStore []) ∧
      (runSteps 16 (bitwiseConfig 1 5)).result.values? =
        some (runValues 30 bitwiseModule 1 bitwiseModule.initialStore []) := by decide +kernel

theorem i32_division_small_step :
    (runSteps 13 (divisionConfig 0 4)).result.values? =
      some [.i32 0xFFFFFFFE, .i32 2, .i32 0xFFFFFFFA, .i32 6] := by decide +kernel

theorem i64_division_small_step :
    (runSteps 13 (divisionConfig 1 4)).result.values? =
      some
        [.i64 0xFFFFFFFFFFFFFFFE, .i64 2,
          .i64 0xFFFFFFFFFFFFFFFA, .i64 6] := by decide +kernel

theorem division_matches_big_step :
    (runSteps 13 (divisionConfig 0 4)).result.values? =
        some (runValues 20 divisionModule 0 divisionModule.initialStore []) ∧
      (runSteps 13 (divisionConfig 1 4)).result.values? =
        some (runValues 20 divisionModule 1 divisionModule.initialStore []) := by decide +kernel

theorem remainder_by_zero_traps :
    (runSteps 4 (divisionConfig 2 1)).result.trapReason? =
      some .integerDivideByZero := by decide +kernel

theorem signed_i32_overflow_traps :
    (runSteps 4 (divisionConfig 3 1)).result.trapReason? =
      some .integerOverflow := by decide +kernel

theorem signed_i64_overflow_traps :
    (runSteps 4 (divisionConfig 4 1)).result.trapReason? =
      some .integerOverflow := by decide +kernel

theorem integer_comparisons_small_step :
    (runSteps 45 integerComparisonConfig).result.values? =
      some (List.replicate 15 (.i32 1)) := by decide +kernel

theorem integer_comparisons_match_big_step :
    (runSteps 45 integerComparisonConfig).result.values? =
      some (runValues 60 integerComparisonModule 0
        integerComparisonModule.initialStore []) := by decide +kernel

theorem integer_conversions_small_step :
    (runSteps 17 integerConversionConfig).result.values? =
      some
        [ .i64 0xFFFFFFFF80000000, .i64 0xFFFFFFFFFFFF8000,
          .i64 0xFFFFFFFFFFFFFF80, .i32 0xFFFF8000,
          .i32 0xFFFFFF80, .i64 0xFFFFFFFFFFFFFFFF,
          .i64 0x00000000FFFFFFFF, .i32 0x9ABCDEF0 ] := by decide +kernel

theorem integer_conversions_match_big_step :
    (runSteps 17 integerConversionConfig).result.values? =
      some (runValues 25 integerConversionModule 0
        integerConversionModule.initialStore []) := by decide +kernel

theorem reference_values_small_step :
    (runSteps 9 (referenceConfig 0 4)).result.values? =
      some [.i32 1, .i32 1, .i32 0, .i32 1] := by decide +kernel

theorem null_as_non_null_traps :
    (runSteps 2 (referenceConfig 1 1)).result.trapReason? =
      some .nullReference := by decide +kernel

theorem reference_values_match_big_step :
    (runSteps 9 (referenceConfig 0 4)).result.values? =
      some (runValues 15 referenceModule 0 referenceModule.initialStore []) := by decide +kernel

theorem table_read_write_small_step :
    (runSteps 11 (tableConfig 0 3)).result.values? =
      some [.i32 2, .i32 1, .i32 0] := by decide +kernel

theorem table_get_out_of_bounds_traps :
    (runSteps 2 (tableConfig 1 1)).result.trapReason? =
      some .outOfBoundsTable := by decide +kernel

theorem table_read_write_matches_big_step :
    (runSteps 11 (tableConfig 0 3)).result.values? =
      some (runValues 18 tableModule 0 tableModule.initialStore []) := by decide +kernel

theorem table_bulk_matches_big_step :
    (runSteps 13 (tableBulkConfig 0 2)).result.values? =
      some (runValues 20 tableBulkModule 0 tableBulkModule.initialStore []) := by decide +kernel

theorem call_indirect_run :
    (runSteps 5 (indirectCallConfig 2)).result.values? =
      some [.i32 42] := by decide +kernel

theorem return_call_indirect_run :
    (runSteps 4 (indirectCallConfig 3)).result.values? =
      some [.i32 42] := by decide +kernel

theorem call_ref_run :
    (runSteps 5 (indirectCallConfig 4)).result.values? =
      some [.i32 42] := by decide +kernel

theorem return_call_ref_run :
    (runSteps 4 (indirectCallConfig 5)).result.values? =
      some [.i32 42] := by decide +kernel

theorem call_indirect_undefined_traps :
    (runSteps 2 (indirectCallConfig 6)).result.trapReason? =
      some .undefinedElement := by decide +kernel

theorem call_indirect_uninitialized_traps :
    (runSteps 2 (indirectCallConfig 7)).result.trapReason? =
      some (.uninitializedElement 2) := by decide +kernel

theorem call_indirect_type_mismatch_traps :
    (runSteps 2 (indirectCallConfig 8)).result.trapReason? =
      some .indirectCallTypeMismatch := by decide +kernel

theorem call_ref_null_traps :
    (runSteps 2 (indirectCallConfig 9)).result.trapReason? =
      some .nullFunctionReference := by decide +kernel

theorem indirect_calls_match_big_step :
    (runSteps 5 (indirectCallConfig 2)).result.values? =
        some (runValues 8 indirectCallModule 2
          indirectCallModule.initialStore []) ∧
      (runSteps 4 (indirectCallConfig 3)).result.values? =
        some (runValues 8 indirectCallModule 3
          indirectCallModule.initialStore []) ∧
      (runSteps 5 (indirectCallConfig 4)).result.values? =
        some (runValues 8 indirectCallModule 4
          indirectCallModule.initialStore []) ∧
      (runSteps 4 (indirectCallConfig 5)).result.values? =
        some (runValues 8 indirectCallModule 5
          indirectCallModule.initialStore []) := by decide +kernel

theorem f32_scalar_float_run :
    (runSteps 11 (scalarFloatConfig 0 4)).result.values? =
      some
        [ .i32 1, .f32 0x40000000,
          .f32 0x40600000,
          .f32 0x40400000 ] := by decide +kernel

theorem f64_scalar_float_run :
    (runSteps 12 (scalarFloatConfig 1 4)).result.values? =
      some
        [ .f64 0xC000000000000000, .f64 0x4010000000000000,
          .f64 0x4008000000000000, .f64 0x4010000000000000 ] := by decide +kernel

theorem scalar_float_conversion_run :
    (runSteps 11 (scalarFloatConfig 2 5)).result.values? =
      some
        [ .i32 3, .i64 0x4004000000000000,
          .f32 0x3F800000, .f64 0x4022000000000000,
          .f32 0x40E00000 ] := by decide +kernel

theorem scalar_float_truncation_run :
    (runSteps 3 (scalarFloatConfig 3 1)).result.values? =
      some [.i32 7] := by decide +kernel

theorem scalar_float_nan_traps :
    (match (runSteps 3 (scalarFloatConfig 4 1)).result with
      | .trapped reason _ => some reason
      | _ => none) = some .invalidConversionToInteger := by decide +kernel

theorem scalar_float_overflow_traps :
    (match (runSteps 3 (scalarFloatConfig 5 1)).result with
      | .trapped reason _ => some reason
      | _ => none) = some .integerOverflow := by decide +kernel

theorem scalar_floats_match_big_step :
    (runSteps 11 (scalarFloatConfig 0 4)).result.values? =
        some (runValues 16 scalarFloatModule 0
          scalarFloatModule.initialStore []) ∧
      (runSteps 12 (scalarFloatConfig 1 4)).result.values? =
        some (runValues 16 scalarFloatModule 1
          scalarFloatModule.initialStore []) ∧
      (runSteps 11 (scalarFloatConfig 2 5)).result.values? =
        some (runValues 16 scalarFloatModule 2
          scalarFloatModule.initialStore []) ∧
      (runSteps 3 (scalarFloatConfig 3 1)).result.values? =
        some (runValues 16 scalarFloatModule 3
          scalarFloatModule.initialStore []) := by decide +kernel

theorem float_memory_roundtrip_values :
    (runSteps 11 floatMemoryConfig).result.values? =
      some
        [ .f64 0xC01E000000000000, .f32 0x3FA00000 ] := by decide +kernel

theorem float_memory_roundtrip_run :
    floatMemoryResultMatches (runSteps 11 floatMemoryConfig).result = true := by decide +kernel

theorem float_memory_matches_big_step :
    (runSteps 11 floatMemoryConfig).result.values? =
      some (runValues 32 floatMemoryModule 0
        floatMemoryModule.initialStore []) := by decide +kernel

theorem simd_add_and_extract :
    (runSteps 5 (simdConfig 0)).result.values? = some [.i32 3] := by decide +kernel

theorem simd_replace_and_extract :
    (runSteps 5 (simdConfig 1)).result.values? = some [.i32 42] := by decide +kernel

theorem simd_matches_big_step :
    (runSteps 5 (simdConfig 0)).result.values? =
        some (runValues 16 simdModule 0 simdModule.initialStore []) ∧
      (runSteps 5 (simdConfig 1)).result.values? =
        some (runValues 16 simdModule 1 simdModule.initialStore []) := by decide +kernel

theorem simd_memory_roundtrip :
    (runSteps 6 simdMemoryConfig).result.values? =
      some [.v128 simdMemoryValue] := by decide +kernel

theorem simd_memory_physical_bytes :
    simdMemoryPhysicalResult (runSteps 6 simdMemoryConfig).result = true := by decide +kernel

theorem simd_memory_matches_big_step :
    (runSteps 6 simdMemoryConfig).result.values? =
      some (runValues 16 simdMemoryModule 0
        simdMemoryModule.initialStore []) := by decide +kernel

theorem simd_load_ext_unsigned :
    (runSteps 6 (simdMemoryVariantsConfig 0)).result.values? =
      some [.v128
        (Simd.ofLanes 16
          [0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80])] := by decide +kernel

theorem simd_load_splat :
    (runSteps 6 (simdMemoryVariantsConfig 1)).result.values? =
      some [.v128 (Simd.ofLanes 16 (List.replicate 8 0x1234))] := by decide +kernel

theorem simd_load_zero :
    (runSteps 6 (simdMemoryVariantsConfig 2)).result.values? =
      some [.v128 (BitVec.ofNat 128 0x89ABCDEF)] := by decide +kernel

theorem simd_lane_store_load :
    (runSteps 8 (simdMemoryVariantsConfig 3)).result.values? =
      some [.i32 (UInt32.ofNat (Simd.getLane 16 2 simdMemoryValue))] := by decide +kernel

theorem simd_memory_variants_match_big_step :
    (runSteps 6 (simdMemoryVariantsConfig 0)).result.values? =
        some (runValues 16 simdMemoryVariantsModule 0
          simdMemoryVariantsModule.initialStore []) ∧
      (runSteps 6 (simdMemoryVariantsConfig 1)).result.values? =
        some (runValues 16 simdMemoryVariantsModule 1
          simdMemoryVariantsModule.initialStore []) ∧
      (runSteps 6 (simdMemoryVariantsConfig 2)).result.values? =
        some (runValues 16 simdMemoryVariantsModule 2
          simdMemoryVariantsModule.initialStore []) ∧
      (runSteps 8 (simdMemoryVariantsConfig 3)).result.values? =
        some (runValues 24 simdMemoryVariantsModule 3
          simdMemoryVariantsModule.initialStore []) := by decide +kernel

theorem cross_memory_copy_result :
    (runSteps 7 crossMemoryConfig).result.values? =
      some [.i32 0xC0DEC0DE] := by decide +kernel

theorem cross_memory_copy_preserves_source :
    crossMemoryPhysicalResult (runSteps 7 crossMemoryConfig).result = true := by decide +kernel

theorem cross_memory_copy_matches_big_step :
    (runSteps 7 crossMemoryConfig).result.values? =
      some (runValues 20 crossMemoryModule 0 crossMemoryInitialStore []) := by decide +kernel

theorem indexed_memory_roundtrip_result_matches :
    indexedMemoryResultMatches (runSteps 6 indexedMemoryConfig).result = true := by decide +kernel

theorem indexed_memory_roundtrip_matches_big_step :
    (runSteps 6 indexedMemoryConfig).result.values? =
      some (runValues 20 indexedMemoryModule 0
        indexedMemoryModule.initialStore []) := by decide +kernel

theorem host_call_returns_and_updates_memory :
    smallStepHostPhysicalResult (runSteps 4 smallStepHostConfig).result = true := by decide +kernel

theorem host_call_matches_big_step :
    (runSteps 4 smallStepHostConfig).result.values? =
      some (runValues 16 smallStepHostModule 1
        smallStepHostModule.initialStore [.i32 41] smallStepHostEnv) := by decide +kernel

theorem host_entry_executes :
    (runSteps 2 smallStepHostEntryConfig).result.values? =
      some [.i32 11] := by decide +kernel

theorem host_trap_preserves_committed_effect :
    smallStepHostTrapResult (runSteps 1 smallStepTrapConfig).result = true := by decide +kernel

theorem indirect_host_call_returns_and_updates_memory :
    smallStepHostPhysicalResult
      (runSteps 10 (smallStepHostDispatchConfig 0)).result = true := by decide +kernel

theorem reference_host_call_returns_and_updates_memory :
    smallStepHostPhysicalResult
      (runSteps 10 (smallStepHostDispatchConfig 1)).result = true := by decide +kernel

theorem indirect_and_reference_host_calls_match_big_step :
    (runSteps 10 (smallStepHostDispatchConfig 0)).result.values? =
        some (runValues 16 smallStepHostDispatchModule 1
          smallStepHostDispatchModule.initialStore [.i32 41]
          smallStepHostEnv) ∧
      (runSteps 10 (smallStepHostDispatchConfig 1)).result.values? =
        some (runValues 16 smallStepHostDispatchModule 2
          smallStepHostDispatchModule.initialStore [.i32 41]
          smallStepHostEnv) := by decide +kernel

theorem gc_i31_round_trip :
    (runSteps 6 (smallStepGcConfig 0)).result.values? =
      some [.i32 0x7FFFFFFF] := by decide +kernel

theorem gc_struct_allocation_and_read :
    smallStepGcPhysicalResult
      (runSteps 6 (smallStepGcConfig 1)).result = true := by decide +kernel

theorem gc_null_i31_structured_trap :
    ((runSteps 2 smallStepGcNullI31Config).result.trapReason? ==
      some .nullI31Reference) = true := by decide +kernel

theorem gc_examples_match_big_step :
    (runSteps 6 (smallStepGcConfig 0)).result.values? =
        some (runValues 16 smallStepGcModule 0
          smallStepGcModule.initialStore []) ∧
      (runSteps 6 (smallStepGcConfig 1)).result.values? =
        some (runValues 16 smallStepGcModule 1
          smallStepGcModule.initialStore []) := by decide +kernel

theorem exception_is_caught_with_arguments :
    (runSteps 8 (smallStepExceptionConfig 0)).result.values? =
      some [.i32 42] := by decide +kernel

theorem exception_unwinds_across_call_frame :
    (runSteps 12 (smallStepExceptionConfig 3)).result.values? =
      some [.i32 31] := by decide +kernel

theorem catch_ref_registers_and_rethrows_package :
    smallStepCatchRefPhysicalResult
      (runSteps 12 (smallStepExceptionConfig 4)).result = true := by decide +kernel

theorem caught_exception_matches_big_step :
    (runSteps 8 (smallStepExceptionConfig 0)).result.values? =
      some (runValues 20 smallStepExceptionModule 0
        smallStepExceptionModule.initialStore []) := by decide +kernel

end Wasm.Examples.SmallStep

namespace Wasm

open SmallStep

theorem load64_returns_word :
    (runSteps 8 (i64MemConfig 0)).result.values? = some [.i64 0xFF2233445566FF88] := by decide +kernel

theorem load8UI64_zero_extends :
    (runSteps 8 (i64MemConfig 1)).result.values? = some [.i64 0xFF] := by decide +kernel

theorem load8SI64_sign_extends :
    (runSteps 8 (i64MemConfig 2)).result.values? = some [.i64 0xFFFFFFFFFFFFFFFF] := by decide +kernel

theorem load16UI64_zero_extends :
    (runSteps 8 (i64MemConfig 3)).result.values? = some [.i64 0xFF88] := by decide +kernel

theorem load16SI64_sign_extends :
    (runSteps 8 (i64MemConfig 4)).result.values? = some [.i64 0xFFFFFFFFFFFFFF88] := by decide +kernel

theorem load32UI64_zero_extends :
    (runSteps 8 (i64MemConfig 5)).result.values? = some [.i64 0xFF223344] := by decide +kernel

theorem load32SI64_sign_extends :
    (runSteps 8 (i64MemConfig 6)).result.values? = some [.i64 0xFFFFFFFFFF223344] := by decide +kernel

theorem store8I64_roundtrip :
    (runSteps 8 (i64MemConfig 7)).result.values? = some [.i64 0xCD] := by decide +kernel

theorem store16I64_roundtrip :
    (runSteps 8 (i64MemConfig 8)).result.values? = some [.i64 0xCDEF] := by decide +kernel

theorem store32I64_roundtrip :
    (runSteps 8 (i64MemConfig 9)).result.values? = some [.i64 0xABCDEF01] := by decide +kernel

theorem store64_roundtrip :
    (runSteps 8 (i64MemConfig 10)).result.values? = some [.i64 0x1122334455667788] := by decide +kernel

theorem memory64_above_implementation_limit_not_instantiated :
    ({ funcs := [], memory := some { pagesMin := 65537, is64 := true } } : Module).memoriesWithinLimit
      = false := by decide

theorem memory64_at_implementation_limit_instantiated :
    ({ funcs := [], memory := some { pagesMin := 65536, is64 := true } } : Module).memoriesWithinLimit
      = true := by decide

theorem extra_memory_above_implementation_limit_not_instantiated :
    ({ funcs := [], memory := some { pagesMin := 1 },
       extraMemories := [{ pagesMin := 65537, is64 := true }] } : Module).memoriesWithinLimit
      = false := by decide

theorem f64_arith :
    (runSteps 10 (floatConfig 0)).result.values? =
      some [.f64 0x4034000000000000] := by decide +kernel

theorem f32_arith :
    (runSteps 10 (floatConfig 1)).result.values? =
      some [.f32 0x40400000] := by decide +kernel

theorem f64_compare :
    (runSteps 10 (floatConfig 2)).result.values? = some [.i32 1] := by decide +kernel

theorem f64_sqrt :
    (runSteps 10 (floatConfig 3)).result.values? =
      some [.f64 0x4008000000000000] := by decide +kernel

theorem f64_min :
    (runSteps 10 (floatConfig 4)).result.values? =
      some [.f64 0x4000000000000000] := by decide +kernel

theorem conv_roundtrip :
    (runSteps 10 (floatConfig 5)).result.values? = some [.i32 7] := by decide +kernel

theorem reinterpret_one :
    (runSteps 10 (floatConfig 6)).result.values? =
      some [.f32 0x3F800000] := by decide +kernel

theorem mem_roundtrip :
    (runSteps 10 (floatConfig 7)).result.values? =
      some [.f64 0x400C000000000000] := by decide +kernel

theorem load8U_returns_byte :
    (runSteps 8 (narrowI32Config 0)).result.values? = some [.i32 0x42] := by decide +kernel

theorem load8S_sign_extends :
    (runSteps 8 (narrowI32Config 1)).result.values? = some [.i32 0xFFFFFFFF] := by decide +kernel

theorem load16U_returns_halfword :
    (runSteps 8 (narrowI32Config 2)).result.values? = some [.i32 0xABCD] := by decide +kernel

theorem load16S_sign_extends :
    (runSteps 8 (narrowI32Config 3)).result.values? = some [.i32 0xFFFFFFCD] := by decide +kernel

theorem store8_roundtrip :
    (runSteps 8 (narrowI32Config 4)).result.values? = some [.i32 0xAB] := by decide +kernel

theorem store16_roundtrip :
    (runSteps 8 (narrowI32Config 5)).result.values? = some [.i32 0xABCD] := by decide +kernel

theorem memDataSection_read32_zero :
    (memModule.initialStore (α := Unit)).mem.read32 0 = 0x45444342 := by decide +kernel

theorem replaceModule_init_mem :
    (replaceModule.initialStore (α := Unit)).mem.read32 0 = 42 := by decide +kernel

theorem tickModule_initial_global :
    (tickModule.initialStore (α := Unit)).globals.globals = [.i32 0] := by decide +kernel

end Wasm

namespace Wasm.CallIndirectSubtype

open SmallStep

theorem sub_subtype_super : m.gcTypeSubtype 1 0 = true := by decide +kernel

theorem super_not_subtype_sub : m.gcTypeSubtype 0 1 = false := by decide +kernel

end Wasm.CallIndirectSubtype

namespace Wasm.HostDispatch

open SmallStep

theorem inc_returns_plus_one :
    (runSteps 3 incConfig).result.values? = some [.i32 42] := by decide +kernel

theorem abort_propagates_trap :
    (match (runSteps 1 abortConfig).result with
      | .trapped reason _ => some reason.message
      | _ => none) = some "host abort" := by decide +kernel

theorem memLoad_reads_caller_memory :
    (runSteps 3 memLoadConfig).result.values? = some [.i32 42] := by decide +kernel

private theorem inc_import_exists : 0 < incModule.imports.length := by decide

end Wasm.HostDispatch

namespace Wasm.RefCastFuncType

open Wasm.Examples

open Wasm.SmallStep

theorem twin_equiv : m.gcTypeEquiv 0 1 = true := by decide +kernel

theorem sub_subtype_twin : m.gcTypeSubtype 2 1 = true := by decide +kernel

theorem super_not_subtype_sub : m.gcTypeSubtype 0 2 = false := by decide +kernel

theorem test_same :
    runValues 20 m 2 (m.initialStore (α := Unit)) [] = [.i32 1] := by decide +kernel

theorem test_twin :
    runValues 20 m 3 (m.initialStore (α := Unit)) [] = [.i32 1] := by decide +kernel

theorem test_sub :
    runValues 20 m 4 (m.initialStore (α := Unit)) [] = [.i32 1] := by decide +kernel

theorem test_super :
    runValues 20 m 5 (m.initialStore (α := Unit)) [] = [.i32 0] := by decide +kernel

theorem cast_call :
    runValues 20 m 6 (m.initialStore (α := Unit)) [] = [.i32 6] := by decide +kernel

theorem cast_super_traps :
    runTrapMsg 20 m 7 (m.initialStore (α := Unit)) [] = some "cast failure" := by decide +kernel

theorem test_null_nullable :
    runValues 20 m 8 (m.initialStore (α := Unit)) [] = [.i32 1] := by decide +kernel

theorem test_null_nonnullable :
    runValues 20 m 9 (m.initialStore (α := Unit)) [] = [.i32 0] := by decide +kernel

theorem struct_twin :
    runValues 20 structM 0 (structM.initialStore (α := Unit)) [] = [.i32 1] := by decide +kernel

theorem struct_other :
    runValues 20 structM 1 (structM.initialStore (α := Unit)) [] = [.i32 0] := by decide +kernel

theorem rec_group_not_equiv : structM.gcTypeEquiv 0 3 = false := by decide +kernel

theorem rec_group_members_distinct : structM.gcTypeEquiv 3 4 = false ∧
    structM.gcTypeEquiv 0 1 = true := by decide +kernel

end Wasm.RefCastFuncType
