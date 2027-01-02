/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big
public import Init.Data.SInt.Basic

/-!
# The runtime's big number primitives

A `Nat` larger than `LEAN_MAX_SMALL_NAT` is represented as the `ByteArray` of its `BigNat` (see
`Init.Data.Nat.Big`). A big `Int` uses the `BigNat` of its magnitude, followed by one byte `1` if it
is negative; a non-negative big `Int` is thus also a valid big `Nat` if it is large enough. A
`BigNat` may end in one byte past its last digit, so a negative big `Int` is a valid `BigNat` of its
magnitude as well.

The primitives are implemented by safe glue over a `NumRepr`, a structure of the operations on
objects that the glue needs: the scalar tests, boxing and unboxing, the reinterpretations of big
objects as `BigNat`s and back, and the aborts. Each field is a single runtime primitive; all
decisions on sizes, sign bytes and small ranges are made by the glue. `tests/verif` proves the glue
correct for every lawful `NumRepr`. The only unsafe code is the primitives themselves, `rt`, the
`NumRepr` of the runtime, which is trusted to be lawful, and the exported functions, each of which
applies the glue to `rt`. The glue is inlined into the exported functions, and `NumRepr.ofIntMag`
is specialized to `rt`, so that no `NumRepr` exists at runtime.

The exported functions implement the primitives declared in `lean.h`. Most are exported under the
primitive's name and borrow their `@&` parameters as `lean.h` declares. The others are exported as
`lean_bignum_*` and wrapped in `object.cpp`, which converts their arguments or results, or decides
some comparisons in C. As they are called while `Init.Prelude` is being initialized, they must not
refer to any module-level constants. The module
also implements `String.Slice.toNat?` and the decoding of decimal literals, which are declared
`@[extern]` where they are defined.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime
open Lean.Runtime.Big

/-! ## Representation -/

/--
The runtime representation of `Nat` and `Int` objects: which values are scalars, how scalars are
boxed and unboxed, how big objects are reinterpreted, and how the process is aborted.
-/
public structure NumRepr where
  /-- Whether a `Nat` is a scalar. -/
  isScalar : Nat → Bool
  /-- The value of a scalar `Nat`. -/
  unbox : Nat → USize
  /-- The scalar `Nat` of a value of at most `maxSmallNat`. -/
  box : USize → Nat
  /-- The `BigNat` of a big `Nat` object. -/
  toBig : Nat → BigNat
  /-- The big `Nat` object of a normalized `BigNat` greater than `maxSmallNat`. -/
  ofBig : BigNat → Nat
  /-- Whether an `Int` is a scalar. -/
  isScalarInt : Int → Bool
  /-- The unboxed bits of a scalar `Int`. -/
  unboxInt : Int → USize
  /-- The scalar `Int` of a value in the small `Int` range. -/
  ofSmallInt64 : Int64 → Int
  /-- The `BigNat` of a big `Int` object: its magnitude, followed by a sign byte if negative. -/
  intToBig : Int → BigNat
  /-- The big `Int` object with the given bytes. -/
  ofIntBytes : ByteArray → Int
  /--
  Aborts the process because the exponent of `Nat.shiftLeft` (`op = 0`) or `Nat.pow` (`op = 1`) is
  too big.
  -/
  exponentTooBig : UInt8 → Nat
  /--
  Aborts the process because the string given to `lean_cstr_to_nat` or `lean_cstr_to_int` is not a
  decimal numeral.
  -/
  invalidNumeral : Unit → Nat

@[inline, expose] public def maxSmallNat : USize := ((0 : USize) - 1) >>> 1
/-- `LEAN_MAX_SMALL_INT + 1`; the small `Int`s are `[-smallIntBound, smallIntBound)`. -/
@[inline, expose] public def smallIntBound : UInt64 :=
  if System.Platform.numBits = 64 then 0x80000000 else 0x40000000
@[inline, expose] public def uintMax : USize := 0xFFFFFFFF

/-- The `BigNat` `1`, as a function so that it is not a module-level constant. -/
@[inline, expose] public def one (_ : Unit) : BigNat := ofUInt64 1

/-- Whether the big `Int` with bytes `b` is negative. -/
@[inline, expose] public def isNegBig (b : @& ByteArray) : Bool := b.usize &&& 7 == 1

/-- Whether the bytes of `b` from index `i` on are decimal digits. -/
@[expose] public def digitsFrom (b : @& ByteArray) (i : Nat) : Bool :=
  if h : i < b.size then '0'.toUInt8 ≤ b[i] && b[i] ≤ '9'.toUInt8 && digitsFrom b (i + 1) else true
termination_by b.size - i

/-- Whether the bytes `b[i, stop)` are decimal digits, by `USize` indices. -/
@[expose] public def digitsIn (b : @& ByteArray) (stop : USize) (hstop : stop.toNat ≤ b.size)
    (i : USize) : Bool :=
  if h : i < stop then
    have hi := USize.lt_iff_toNat_lt.mp h
    if b.uget i (by omega) - '0'.toUInt8 < 10 then digitsIn b stop hstop (i + 1) else false
  else true
termination_by stop.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- The byte of `s` at `i`, or `0` past its end. -/
@[inline, expose] public def byteAt (s : @& String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr h) else 0

/-- Whether the bytes `s[i, stop)` are decimal digits, read in place. -/
@[expose] public def digitsInStr (s : @& String) (stop i : Nat) : Bool :=
  if i < stop then
    if byteAt s i - '0'.toUInt8 < 10 then digitsInStr s stop (i + 1) else false
  else true
termination_by stop - i

/-- `acc * 10^k` plus the value of the `k` digits `s[i, i + k)`, as `readDigits` on `s.toUTF8`. -/
@[expose] public def readStr (s : @& String) (i : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => readStr s (i + 1) k (acc * 10 + (byteAt s i - 48).toUInt64)

@[expose] public def gcdUSize (a b : USize) : USize := if _h : b = 0 then a else gcdUSize b (a % b)
termination_by b.toNat
decreasing_by
  rw [USize.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h' => _h (USize.toNat_inj.mp h'))

@[expose] public def log2USize (n : USize) : USize := (n.toUInt64.log2).toUSize

/-- The position of the lowest set bit of `n`, or `0` if `n = 0`. -/
@[inline, expose] public def trailingZerosUSize (n : USize) : USize := log2USize (n &&& (0 - n))

/--
Scans the bytes `s[i, stop)`, which must lie in `s`, as decimal digits and `_`, and returns the
number of digits and their value modulo `2^64`, or `none` if a byte is neither. If `strict`, each
`_` must follow a digit and the last byte must be a digit, as in `String.Slice.isNat`; `prev` says
whether the byte before `i` is a digit.
-/
@[expose] public def scanDigits (s : @& String) (strict : Bool) (stop i : Nat) (prev : Bool)
    (cnt : Nat) (v : UInt64) : Option (Nat × UInt64) :=
  if h : i < stop ∧ i < s.utf8ByteSize then
    let c := s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr h.2)
    if '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8 then
      scanDigits s strict stop (i + 1) true (cnt + 1) (v * 10 + (c - '0'.toUInt8).toUInt64)
    else if c == '_'.toUInt8 && (prev || !strict) then scanDigits s strict stop (i + 1) false cnt v
    else none
  else if prev || !strict then some (cnt, v) else none
termination_by stop - i

/-- Appends the bytes of `s[i, stop)` other than `_` to `acc`. -/
@[expose] public def collectDigits (s : @& String) (stop i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < stop ∧ i < s.utf8ByteSize then
    let c := s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr h.2)
    collectDigits s stop (i + 1) (if c == '_'.toUInt8 then acc else acc.push c)
  else acc
termination_by stop - i

namespace NumRepr

variable (R : NumRepr)

/-! ## Object access -/

/--
The value of a scalar `Int`, as `lean_scalar_to_int64`: the low 32 (64-bit platforms) or 31 (32-bit
platforms) bits of the unboxed value, sign-extended.
-/
@[inline, expose] public def scalarToInt64 (n : Int) : Int64 :=
  let v := (R.unboxInt n).toUInt32
  let v := if System.Platform.numBits == 64 || v &&& 0x40000000 == 0 then v else v ||| 0x80000000
  v.toInt32.toInt64

/-- The `BigNat` of a `Nat`. -/
@[inline, expose] public def toBigNat (n : Nat) : BigNat :=
  if R.isScalar n then ofUInt64 (R.unbox n).toUInt64 else R.toBig n

/-- The `Nat` with the normalized `BigNat` `m`. -/
@[inline, expose] public def ofBigNat (m : BigNat) : Nat :=
  if m.usize ≤ 1 then
    let v := low64 m
    if v ≤ maxSmallNat.toUInt64 then R.box v.toUSize else R.ofBig m
  else R.ofBig m

/-- The `BigInt` of an `Int`; its magnitude is normalized, and not zero if the `Int` is negative. -/
@[inline, expose] public def toBigInt (i : Int) : BigInt :=
  if R.isScalarInt i then
    let v := R.scalarToInt64 i
    if v < 0 then ⟨true, ofUInt64 (0 - v.toUInt64)⟩ else ⟨false, ofUInt64 v.toUInt64⟩
  else
    ⟨isNegBig (R.intToBig i).bytes, R.intToBig i⟩

/-- The `Int` with sign `neg` and the normalized magnitude `m`, which may end in a sign byte. -/
@[specialize R, expose] public def ofIntMag (neg : Bool) (m : BigNat) : Int :=
  let n := m.usize
  let v := low64 m
  if n ≤ 1 && (if neg then v ≤ smallIntBound else v < smallIntBound) then
    R.ofSmallInt64 (if neg then (0 - v).toInt64 else v.toInt64)
  else
    let m := if m.bytes.usize &&& 7 == 0 then m.bytes else m.bytes.shrink (n <<< 3).toNat
    if neg then R.ofIntBytes (m.push 1) else R.ofIntBytes m

@[inline, expose] public def ofBigInt : BigInt → Int
  | ⟨n, m⟩ => R.ofIntMag n m

@[inline, expose] public def isZero (n : Nat) : Bool := R.isScalar n && R.unbox n == 0

/-! ## Construction -/

@[inline, expose] public def usizeToNat (n : USize) : Nat :=
  if n ≤ maxSmallNat then R.box n else R.ofBig (ofUInt64 n.toUInt64)

@[inline, expose] public def uint64ToNat (n : UInt64) : Nat :=
  if n ≤ maxSmallNat.toUInt64 then R.box n.toUSize else R.ofBig (ofUInt64 n)

/--
The `Nat` of the decimal numeral `s`; aborts unless `s` is a non-empty sequence of decimal digits.
-/
@[inline, expose] public def natOfDecimal (s : String) : Nat :=
  let b := s.toUTF8
  if 0 < b.size && digitsFrom b 0 then R.ofBigNat (ofDigitsDC b 0 b.size).get
  else R.invalidNumeral ()

/--
The `Int` of the numeral `s`; aborts unless `s` is a numeral as for `natOfDecimal`, after an
optional `-`.
-/
@[inline, expose] public def intOfDecimal (s : String) : Int :=
  let b := s.toUTF8
  let neg := if h : 0 < b.size then b[0] == '-'.toUInt8 else false
  let start := if neg then 1 else 0
  if start < b.size && digitsFrom b start then
    R.ofIntMag neg (ofDigitsDC b start (b.size - start)).get
  else Int.ofNat (R.invalidNumeral ())

/-- The decimal digits of `n`; by `USize.repr` if `n` fits into a `USize`. -/
@[inline, expose] public def natToDecimal (n : Nat) : String :=
  if R.isScalar n then (R.unbox n).repr
  else
    let m := R.toBig n
    let v := low64 m
    if m.usize ≤ 1 && v.toUSize.toUInt64 == v then v.toUSize.repr else (toDecimal m).get

@[inline, expose] public def usizeToInt (n : USize) : Int := R.ofIntMag false (ofUInt64 n.toUInt64)

@[inline, expose] public def int64ToInt (n : Int64) : Int :=
  if n < 0 then R.ofIntMag true (ofUInt64 (0 - n.toUInt64))
  else R.ofIntMag false (ofUInt64 n.toUInt64)

/-! ## Parsing strings -/

/-- `digitsToNat` by `scanDigits`, and `collectDigits` for more than 19 digits. -/
@[inline, expose] public def digitsToNatSlow (s : @& String) (strict : Bool) (start stop : Nat) :
    Option Nat :=
  match scanDigits s strict stop start false 0 0 with
  | none => none
  | some (cnt, v) =>
    -- up to 19 digits fit in `v`
    if cnt ≤ 19 then some (R.uint64ToNat v)
    else
      let b := collectDigits s stop start (ByteArray.emptyWithCapacity cnt)
      some (R.ofBigNat (ofDigitsDC b 0 b.size).get)

/--
The value of the decimal digits in `s[start, stop)` if `scanDigits` accepts them. One to 37 bytes
that are all digits are read in place into one or two words; more than 37 by `ofDigitsDC` on the
bytes of `s`.
-/
@[inline, expose] public def digitsToNat (s : @& String) (strict : Bool) (start stop : Nat) :
    Option Nat :=
  if 0 < stop - start ∧ stop - start ≤ 37 ∧ stop ≤ s.utf8ByteSize then
    if digitsInStr s stop start then
      let f := stop - start
      if f ≤ 19 then some (R.uint64ToNat (readStr s start f 0))
      else
        -- as `ofDigitsFast` for fewer than 38 digits
        let hi := readStr s start (f - 19) 0
        let lw := readStr s (start + (f - 19)) (f - (f - 19)) 0
        let c0 := hi * ten19 + lw
        let c1 := UInt64.mulHi hi ten19 + (if c0 < lw then 1 else 0)
        some (R.ofBigNat (ofWords2 c0 c1))
    else R.digitsToNatSlow s strict start stop
  -- more than 37 bytes, all digits: parse the bytes of `s` by `ofDigitsDC`
  else if h : 19 < stop - start ∧ stop ≤ s.utf8ByteSize ∧ stop < maxBytes then
    let b := s.toUTF8
    have hb : stop.toUSize.toNat ≤ b.size := by
      have : USize.size = 2 ^ System.Platform.numBits := rfl
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by have := maxBytes_lt; omega)]
      exact h.2.1
    if digitsIn b stop.toUSize hb start.toUSize then
      some (R.ofBigNat (ofDigitsDC b start (stop - start)).get)
    else R.digitsToNatSlow s strict start stop
  else R.digitsToNatSlow s strict start stop

/--
The value of `s` as `String.Slice.toNat?` computes it: `none` unless `s` is a non-empty sequence of
decimal digits and `_`, in which each `_` follows a digit and which ends in a digit.
-/
@[inline, expose] public def sliceToNat (s : String.Slice) : Option Nat :=
  R.digitsToNat s.str true s.startInclusive.offset.byteIdx s.endExclusive.offset.byteIdx

/--
The value of the digits of `s`, which may contain `_` anywhere, or `none` if `s` contains other
characters.
-/
@[inline, expose] public def decodeDecimalLit (s : String) : Option Nat :=
  R.digitsToNat s false 0 s.utf8ByteSize

/-! ## `Nat` arithmetic -/

@[inline, expose] public def natSucc (a : Nat) : Nat :=
  R.ofBigNat (add (R.toBigNat a) (one ())).get

@[inline, expose] public def natAdd (a b : Nat) : Nat :=
  R.ofBigNat (add (R.toBigNat a) (R.toBigNat b)).get

@[inline, expose] public def natSub (a b : Nat) : Nat :=
  R.ofBigNat (sub (R.toBigNat a) (R.toBigNat b))

@[inline, expose] public def natMul (a b : Nat) : Nat :=
  R.ofBigNat (mul (R.toBigNat a) (R.toBigNat b)).get

@[inline, expose] public def natOverflowMul (a b : USize) : Nat :=
  R.ofBigNat (mul (ofUInt64 a.toUInt64) (ofUInt64 b.toUInt64)).get

/--
`a / b`; a dividend of at most two digits by a divisor of one digit is divided by `UInt64.divWide`
without allocating more than the result.
-/
@[inline, expose] public def natDiv (a b : Nat) : Nat :=
  if R.isZero b then R.box 0 else
  let ma := R.toBigNat a
  let mb := R.toBigNat b
  if mb.usize == 1 && ma.usize ≤ 2 then
    let d := low64 mb
    let a1 := getOr0 ma 1
    let q1 := a1 / d
    let q0 := UInt64.divWide (a1 % d) (low64 ma) d
    if q1 == 0 then R.uint64ToNat q0 else R.ofBig (ofWords2 q0 q1)
  else R.ofBigNat (div ma mb).get

@[inline, expose] public def natMod (a b : Nat) : Nat :=
  if R.isZero b then a else R.ofBigNat (divMod (R.toBigNat a) (R.toBigNat b)).get.2

@[inline, expose] public def natEq (a b : Nat) : Bool := cmp (R.toBigNat a) (R.toBigNat b) == .eq

@[inline, expose] public def natLe (a b : Nat) : Bool := cmp (R.toBigNat a) (R.toBigNat b) != .gt

@[inline, expose] public def natLt (a b : Nat) : Bool := cmp (R.toBigNat a) (R.toBigNat b) == .lt

@[inline, expose] public def natLand (a b : Nat) : Nat :=
  R.ofBigNat (land (R.toBigNat a) (R.toBigNat b))

@[inline, expose] public def natLor (a b : Nat) : Nat :=
  R.ofBigNat (lor (R.toBigNat a) (R.toBigNat b))

@[inline, expose] public def natXor (a b : Nat) : Nat :=
  R.ofBigNat (xor (R.toBigNat a) (R.toBigNat b))

@[inline, expose] public def natShiftLeft (a b : Nat) : Nat :=
  if R.isZero a then R.box 0
  else if !R.isScalar b || R.unbox b > uintMax then R.exponentTooBig 0
  else R.ofBigNat (shiftLeft (R.toBigNat a) (R.unbox b)).get

@[inline, expose] public def natShiftRight (a b : Nat) : Nat :=
  -- a shift amount that is not a scalar exceeds the bit length of any `Nat`
  if !R.isScalar b then R.box 0 else R.ofBigNat (shiftRight (R.toBigNat a) (R.unbox b))

@[inline, expose] public def natPow (a b : Nat) : Nat :=
  if !R.isScalar b || R.unbox b > uintMax then
    -- The result would exhaust memory for any base `≥ 2`.
    if R.isScalar a && R.unbox a ≤ 1 then a else R.exponentTooBig 1
  else
    let ma := R.toBigNat a
    let e := R.unbox b
    if ma.usize != 0 && trailingZeros ma == log2 ma then
      -- a power of two: shift instead of repeated squaring
      let k := log2 ma
      if k != 0 && e > ((0 : USize) - 1) / k then R.exponentTooBig 1
      else R.ofBigNat (shiftLeft (one ()) (k * e)).get
    else R.ofBigNat (pow ma e).get

/-- `b ^ e % m`, where `pow` computes `Nat.pow` as `natPow`. -/
@[inline, expose] public def natPowMod (pow : Nat → Nat → Nat) (b e m : Nat) : Nat :=
  if R.isZero m then pow b e
  else if R.isScalar m && R.unbox m == 1 then R.box 0
  else R.ofBigNat (powMod (R.toBigNat b) (R.toBigNat e) (R.toBigNat m)).get

@[inline, expose] public def natGcd (a b : Nat) : Nat :=
  if R.isScalar a && R.isScalar b then R.box (gcdUSize (R.unbox a) (R.unbox b))
  else R.ofBigNat (gcd (R.toBigNat a) (R.toBigNat b)).get

@[inline, expose] public def natLog2 (a : Nat) : Nat :=
  if R.isScalar a then R.box (log2USize (R.unbox a)) else (log2 (R.toBigNat a)).toNat

/-- The size of `a`'s representation in bytes; used for the kernel's size limits. -/
@[inline, expose] public def natSizeInBytes (a : Nat) : USize :=
  if R.isScalar a then (if System.Platform.numBits = 64 then 8 else 4)
  else (R.toBigNat a).bytes.usize

@[inline, expose] public def natTrailingZeros (a : Nat) : Nat :=
  if R.isScalar a then R.box (trailingZerosUSize (R.unbox a))
  else (trailingZeros (R.toBigNat a)).toNat

@[inline, expose] public def intTrailingZeros (a : Int) : Nat :=
  -- the magnitude has the same trailing zeros as the two's complement representation
  if R.isScalarInt a then
    let v := (R.scalarToInt64 a).toUInt64
    R.box (v &&& (0 - v)).log2.toUSize
  else (match R.toBigInt a with | ⟨_, m⟩ => trailingZeros m).toNat

/-! ## `Int` arithmetic -/

/-- The `Nat` of a big non-negative `Int`. -/
@[inline, expose] public def intToNat (a : Int) : Nat := R.ofBigNat (R.intToBig a)

/--
Applies a `BigInt` operation to `Int`s. Destructuring each argument right away keeps the `BigInt`s
from being allocated.
-/
@[inline, expose] public def intBinop (f : BigInt → BigInt → Res BigInt) (a b : Int) : Int :=
  match R.toBigInt a with
  | ⟨na, ma⟩ =>
    match R.toBigInt b with
    | ⟨nb, mb⟩ => R.ofBigInt (f ⟨na, ma⟩ ⟨nb, mb⟩).get

@[inline, expose] public def intNeg (a : Int) : Int :=
  match R.toBigInt a with
  | ⟨n, m⟩ => R.ofIntMag (!n) m

@[inline, expose] public def intCmp (a b : Int) : Ordering :=
  match R.toBigInt a with
  | ⟨na, ma⟩ =>
    match R.toBigInt b with
    | ⟨nb, mb⟩ => BigInt.cmp ⟨na, ma⟩ ⟨nb, mb⟩

@[inline, expose] public def intEq (a b : Int) : Bool := R.intCmp a b == .eq

@[inline, expose] public def intLe (a b : Int) : Bool := R.intCmp a b != .gt

@[inline, expose] public def intLt (a b : Int) : Bool := R.intCmp a b == .lt

@[inline, expose] public def intNonneg (a : Int) : Bool :=
  match R.toBigInt a with
  | ⟨n, _⟩ => !n

/-! ## Conversions to fixed-width integers (modulo the width) -/

@[inline, expose] public def uint8OfNat (a : Nat) : UInt8 := (low64 (R.toBigNat a)).toUInt8

@[inline, expose] public def uint16OfNat (a : Nat) : UInt16 := (low64 (R.toBigNat a)).toUInt16

@[inline, expose] public def uint32OfNat (a : Nat) : UInt32 := (low64 (R.toBigNat a)).toUInt32

@[inline, expose] public def uint64OfNat (a : Nat) : UInt64 := low64 (R.toBigNat a)

@[inline, expose] public def usizeOfNat (a : Nat) : USize := (low64 (R.toBigNat a)).toUSize

/-- The two's complement bits of `a` modulo `2^64`. -/
@[inline, expose] public def low64Int (a : Int) : UInt64 :=
  match R.toBigInt a with
  | ⟨n, m⟩ => BigInt.low64 ⟨n, m⟩

@[inline, expose] public def int8OfInt (a : Int) : Int8 := (R.low64Int a).toUInt8.toInt8

@[inline, expose] public def int16OfInt (a : Int) : Int16 := (R.low64Int a).toUInt16.toInt16

@[inline, expose] public def int32OfInt (a : Int) : Int32 := (R.low64Int a).toUInt32.toInt32

@[inline, expose] public def int64OfInt (a : Int) : Int64 := (R.low64Int a).toInt64

@[inline, expose] public def isizeOfInt (a : Int) : ISize := ISize.ofUSize (R.low64Int a).toUSize

end NumRepr

/-! ## The runtime -/

@[extern "lean_is_scalar"] public unsafe opaque isScalar (n : @& Nat) : Bool
@[extern "lean_unbox"] public unsafe opaque unbox (n : @& Nat) : USize
/-- Must only be applied to values of at most `maxSmallNat`. -/
@[extern "lean_box"] public unsafe opaque box (n : USize) : Nat
@[extern "lean_is_scalar"] public unsafe opaque isScalarInt (n : @& Int) : Bool
@[extern "lean_unbox"] public unsafe opaque unboxInt (n : @& Int) : USize
/-- Must only be applied to values in the small `Int` range. -/
@[extern "lean_int64_to_int_sint"] public unsafe opaque ofSmallInt64 (n : Int64) : Int
@[extern "lean_bignum_panic_exponent_too_big"]
public unsafe opaque exponentTooBig (op : UInt8) : Nat
@[extern "lean_bignum_panic_invalid_numeral"] public unsafe opaque invalidNumeral (u : Unit) : Nat

/--
The `NumRepr` of the runtime. As it is `macro_inline`, no code is generated for it, so the
exports refer to no module-level constant, which they must not since big numbers are computed while
`Init.Prelude` is initialized.
-/
@[macro_inline, expose] public unsafe def rt : NumRepr where
  isScalar := isScalar
  unbox := unbox
  box := box
  toBig n := unsafeCast n
  ofBig m := unsafeCast m
  isScalarInt := isScalarInt
  unboxInt := unboxInt
  ofSmallInt64 := ofSmallInt64
  intToBig i := unsafeCast i
  ofIntBytes b := unsafeCast b
  exponentTooBig := exponentTooBig
  invalidNumeral := invalidNumeral

set_option compiler.exportBorrowAnnotation true

/-! ## Construction -/

@[export lean_big_usize_to_nat]
public unsafe def bigUSizeToNat (n : USize) : Nat := rt.usizeToNat n

@[export lean_big_uint64_to_nat]
public unsafe def bigUInt64ToNat (n : UInt64) : Nat := rt.uint64ToNat n

/-- Used by `lean_cstr_to_nat`. -/
@[export lean_bignum_nat_of_decimal]
public unsafe def natOfDecimal (s : String) : Nat := rt.natOfDecimal s

/-- Used by `lean_cstr_to_int`. -/
@[export lean_bignum_int_of_decimal]
public unsafe def intOfDecimal (s : String) : Int := rt.intOfDecimal s

@[export lean_nat_big_to_decimal]
public unsafe def natToDecimal (n : @& Nat) : String := rt.natToDecimal n

@[export lean_big_size_t_to_int]
public unsafe def bigSizeTToInt (n : USize) : Int := rt.usizeToInt n

@[export lean_bignum_big_int64_to_int]
public unsafe def bigInt64ToInt (n : Int64) : Int := rt.int64ToInt n

@[export lean_bignum_big_int_to_int]
public unsafe def bigIntToInt (n : Int32) : Int := bigInt64ToInt n.toInt64

/-! ## Parsing strings -/

/-- Implements `String.Slice.toNat?`. -/
@[export lean_string_slice_to_nat]
public unsafe def sliceToNat (s : String.Slice) : Option Nat := rt.sliceToNat s

/--
Implements the decimal case of `Lean.Syntax.decodeNatLitVal?`: the value of the digits of `s`,
which may contain `_` anywhere, or `none` if `s` contains other characters.
-/
@[export lean_decode_decimal_lit]
public unsafe def decodeDecimalLit (s : String) : Option Nat := rt.decodeDecimalLit s

/-! ## `Nat` arithmetic -/

@[export lean_nat_big_succ]
public unsafe def natSucc (a : @& Nat) : Nat := rt.natSucc a

@[export lean_nat_big_add]
public unsafe def natAdd (a b : @& Nat) : Nat := rt.natAdd a b

@[export lean_nat_big_sub]
public unsafe def natSub (a b : @& Nat) : Nat := rt.natSub a b

@[export lean_nat_big_mul]
public unsafe def natMul (a b : @& Nat) : Nat := rt.natMul a b

@[export lean_nat_overflow_mul]
public unsafe def natOverflowMul (a b : USize) : Nat := rt.natOverflowMul a b

@[export lean_nat_big_div]
public unsafe def natDiv (a b : @& Nat) : Nat := rt.natDiv a b

@[export lean_nat_big_div_exact]
public unsafe def natDivExact (a b : @& Nat) : Nat := natDiv a b

@[export lean_nat_big_mod]
public unsafe def natMod (a b : @& Nat) : Nat := rt.natMod a b

@[export lean_bignum_nat_big_eq]
public unsafe def natEq (a b : @& Nat) : Bool := rt.natEq a b

@[export lean_bignum_nat_big_le]
public unsafe def natLe (a b : @& Nat) : Bool := rt.natLe a b

@[export lean_bignum_nat_big_lt]
public unsafe def natLt (a b : @& Nat) : Bool := rt.natLt a b

@[export lean_nat_big_land]
public unsafe def natLand (a b : @& Nat) : Nat := rt.natLand a b

@[export lean_nat_big_lor]
public unsafe def natLor (a b : @& Nat) : Nat := rt.natLor a b

@[export lean_nat_big_xor]
public unsafe def natXor (a b : @& Nat) : Nat := rt.natXor a b

@[export lean_nat_big_shiftl]
public unsafe def natShiftLeft (a b : @& Nat) : Nat := rt.natShiftLeft a b

@[export lean_nat_big_shiftr]
public unsafe def natShiftRight (a b : @& Nat) : Nat := rt.natShiftRight a b

@[export lean_nat_pow]
public unsafe def natPow (a b : @& Nat) : Nat := rt.natPow a b

@[export lean_nat_powmod]
public unsafe def natPowMod (b e m : @& Nat) : Nat := rt.natPowMod natPow b e m

@[export lean_nat_gcd]
public unsafe def natGcd (a b : @& Nat) : Nat := rt.natGcd a b

@[export lean_nat_log2]
public unsafe def natLog2 (a : @& Nat) : Nat := rt.natLog2 a

@[export lean_nat_size_in_bytes]
public unsafe def natSizeInBytes (a : @& Nat) : USize := rt.natSizeInBytes a

@[export lean_nat_trailing_zeros]
public unsafe def natTrailingZeros (a : @& Nat) : Nat := rt.natTrailingZeros a

@[export lean_int_trailing_zeros]
public unsafe def intTrailingZeros (a : @& Int) : Nat := rt.intTrailingZeros a

/-! ## `Int` arithmetic -/

@[export lean_big_int_to_nat]
public unsafe def bigIntToNat (a : Int) : Nat := rt.intToNat a

@[export lean_int_big_neg]
public unsafe def intNeg (a : @& Int) : Int := rt.intNeg a

@[export lean_int_big_add]
public unsafe def intAdd (a b : @& Int) : Int := rt.intBinop BigInt.add a b

@[export lean_int_big_sub]
public unsafe def intSub (a b : @& Int) : Int := rt.intBinop BigInt.sub a b

@[export lean_int_big_mul]
public unsafe def intMul (a b : @& Int) : Int := rt.intBinop BigInt.mul a b

/-- Division rounding toward zero. -/
@[export lean_int_big_div]
public unsafe def intDiv (a b : @& Int) : Int := rt.intBinop BigInt.tdiv a b

@[export lean_int_big_div_exact]
public unsafe def intDivExact (a b : @& Int) : Int := intDiv a b

/-- The remainder of `intDiv`, which has the sign of `a`. -/
@[export lean_int_big_mod]
public unsafe def intMod (a b : @& Int) : Int := rt.intBinop BigInt.tmod a b

/-- Euclidean division: the remainder is non-negative. -/
@[export lean_int_big_ediv]
public unsafe def intEDiv (a b : @& Int) : Int := rt.intBinop BigInt.ediv a b

@[export lean_int_big_emod]
public unsafe def intEMod (a b : @& Int) : Int := rt.intBinop BigInt.emod a b

@[export lean_int_big_eq]
public unsafe def intEq (a b : @& Int) : Bool := rt.intEq a b

@[export lean_int_big_le]
public unsafe def intLe (a b : @& Int) : Bool := rt.intLe a b

@[export lean_int_big_lt]
public unsafe def intLt (a b : @& Int) : Bool := rt.intLt a b

@[export lean_int_big_nonneg]
public unsafe def intNonneg (a : @& Int) : Bool := rt.intNonneg a

/-! ## Conversions to fixed-width integers (modulo the width) -/

@[export lean_uint8_of_big_nat]
public unsafe def uint8OfBigNat (a : @& Nat) : UInt8 := rt.uint8OfNat a

@[export lean_uint16_of_big_nat]
public unsafe def uint16OfBigNat (a : @& Nat) : UInt16 := rt.uint16OfNat a

@[export lean_uint32_of_big_nat]
public unsafe def uint32OfBigNat (a : @& Nat) : UInt32 := rt.uint32OfNat a

@[export lean_uint64_of_big_nat]
public unsafe def uint64OfBigNat (a : @& Nat) : UInt64 := rt.uint64OfNat a

@[export lean_usize_of_big_nat]
public unsafe def usizeOfBigNat (a : @& Nat) : USize := rt.usizeOfNat a

@[export lean_bignum_int8_of_big_int]
public unsafe def int8OfBigInt (a : @& Int) : Int8 := rt.int8OfInt a

@[export lean_bignum_int16_of_big_int]
public unsafe def int16OfBigInt (a : @& Int) : Int16 := rt.int16OfInt a

@[export lean_bignum_int32_of_big_int]
public unsafe def int32OfBigInt (a : @& Int) : Int32 := rt.int32OfInt a

@[export lean_bignum_int64_of_big_int]
public unsafe def int64OfBigInt (a : @& Int) : Int64 := rt.int64OfInt a

@[export lean_bignum_isize_of_big_int]
public unsafe def isizeOfBigInt (a : @& Int) : ISize := rt.isizeOfInt a

end Lean.Runtime
