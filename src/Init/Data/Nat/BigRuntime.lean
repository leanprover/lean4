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

The definitions in this module implement the primitives declared in `lean.h`. Those without object
arguments to borrow are exported under the primitive's name; the others are exported as
`lean_bignum_*` and wrapped in `object.cpp`, which borrows their arguments where these functions take
ownership. As they are
called while `Init.Prelude` is being initialized, they must not refer to any module-level
constants. The module also implements `String.Slice.toNat?` and the decoding of decimal literals,
which are declared `@[extern]` where they are defined.
-/

set_option compiler.extract_closed false

namespace Nat.Big.Runtime
open Nat.Big

/-! ## Object access -/

@[extern "lean_is_scalar"] public unsafe opaque isScalar (n : @& Nat) : Bool
@[extern "lean_unbox"] public unsafe opaque unbox (n : @& Nat) : USize
/-- Must only be applied to values of at most `maxSmallNat`. -/
@[extern "lean_box"] public unsafe opaque box (n : USize) : Nat
@[extern "lean_is_scalar"] public unsafe opaque isScalarInt (n : @& Int) : Bool
@[extern "lean_unbox"] public unsafe opaque unboxInt (n : @& Int) : USize
/-- Must only be applied to values in the small `Int` range. -/
@[extern "lean_int64_to_int_sint"] public unsafe opaque ofSmallInt64 (n : Int64) : Int
/--
Aborts the process because the exponent of `Nat.shiftLeft` (`op = 0`) or `Nat.pow` (`op = 1`) is too
big.
-/
@[extern "lean_bignum_panic_exponent_too_big"] public unsafe opaque exponentTooBig (op : UInt8) : Nat
/-- Aborts the process because the string given to `lean_cstr_to_nat` or `lean_cstr_to_int` is not a
decimal numeral. -/
@[extern "lean_bignum_panic_invalid_numeral"] public unsafe opaque invalidNumeral (u : Unit) : Nat

/-- The value of a scalar `Int`, as `lean_scalar_to_int64`: the low 32 (64-bit platforms) or
31 (32-bit platforms) bits of the unboxed value, sign-extended. -/
@[inline] public unsafe def scalarToInt64 (n : @& Int) : Int64 :=
  let v := (unboxInt n).toUInt32
  let v := if System.Platform.numBits == 64 || v &&& 0x40000000 == 0 then v else v ||| 0x80000000
  v.toInt32.toInt64
@[inline] public def maxSmallNat : USize := ((0 : USize) - 1) >>> 1
/-- `LEAN_MAX_SMALL_INT + 1`; the small `Int`s are `[-smallIntBound, smallIntBound)`. -/
@[inline] public def smallIntBound : UInt64 := if System.Platform.numBits = 64 then 0x80000000 else 0x40000000
@[inline] public def uintMax : USize := 0xFFFFFFFF

/-- The `BigNat` `1`, as a function so that it is not a module-level constant. -/
@[inline] public def one (_ : Unit) : BigNat := ofUInt64 1

/-- The `BigNat` of a `Nat`. -/
@[inline] public unsafe def toBigNat (n : @& Nat) : BigNat :=
  if isScalar n then ofUInt64 (unbox n).toUInt64 else unsafeCast n

/-- The `Nat` with the normalized `BigNat` `m`. -/
@[inline] public unsafe def ofBigNat (m : BigNat) : Nat :=
  if m.usize ≤ 1 then
    let v := low64 m
    if v ≤ maxSmallNat.toUInt64 then box v.toUSize else unsafeCast m
  else unsafeCast m

/-- Whether the big `Int` `b` is negative. -/
@[inline] public def isNegBig (b : @& ByteArray) : Bool := b.usize &&& 7 == 1

/-- The `BigInt` of an `Int`; its magnitude is normalized, and not zero if the `Int` is negative. -/
@[inline] public unsafe def toBigInt (i : @& Int) : BigInt :=
  if isScalarInt i then
    let v := scalarToInt64 i
    if v < 0 then ⟨true, ofUInt64 (0 - v.toUInt64)⟩ else ⟨false, ofUInt64 v.toUInt64⟩
  else
    ⟨isNegBig (unsafeCast i), unsafeCast i⟩

/-- The `Int` with sign `neg` and the normalized magnitude `m`, which may end in a sign byte. -/
public unsafe def ofIntMag (neg : Bool) (m : BigNat) : Int :=
  let n := m.usize
  let v := low64 m
  if n ≤ 1 && (if neg then v ≤ smallIntBound else v < smallIntBound) then
    ofSmallInt64 (if neg then (0 - v).toInt64 else v.toInt64)
  else
    let m := if m.bytes.usize &&& 7 == 0 then m.bytes else m.bytes.shrink (n <<< 3).toNat
    if neg then unsafeCast (m.push 1) else unsafeCast m

@[inline] public unsafe def ofBigInt : BigInt → Int
  | ⟨n, m⟩ => ofIntMag n m

/-! ## Construction -/

@[export lean_big_usize_to_nat]
public unsafe def bigUSizeToNat (n : USize) : Nat :=
  if n ≤ maxSmallNat then box n else unsafeCast (ofUInt64 n.toUInt64)

@[export lean_big_uint64_to_nat]
public unsafe def bigUInt64ToNat (n : UInt64) : Nat :=
  if n ≤ maxSmallNat.toUInt64 then box n.toUSize else unsafeCast (ofUInt64 n)

/-- Whether the bytes of `b` from index `i` on are decimal digits. -/
public def digitsFrom (b : @& ByteArray) (i : Nat) : Bool :=
  if h : i < b.size then '0'.toUInt8 ≤ b[i] && b[i] ≤ '9'.toUInt8 && digitsFrom b (i + 1) else true
termination_by b.size - i

/-- Used by `lean_cstr_to_nat`; aborts unless `s` is a non-empty sequence of decimal digits. -/
@[export lean_bignum_nat_of_decimal]
public unsafe def natOfDecimal (s : String) : Nat :=
  let b := s.toUTF8
  if 0 < b.size && digitsFrom b 0 then ofBigNat (ofDigitsDC b 0 b.size).get else invalidNumeral ()

/-- Used by `lean_cstr_to_int`; aborts unless `s` is a numeral as for `natOfDecimal`, after an
optional `-`. -/
@[export lean_bignum_int_of_decimal]
public unsafe def intOfDecimal (s : String) : Int :=
  let b := s.toUTF8
  let neg := if h : 0 < b.size then b[0] == '-'.toUInt8 else false
  let start := if neg then 1 else 0
  if start < b.size && digitsFrom b start then
    ofIntMag neg (ofDigitsDC b start (b.size - start)).get
  else Int.ofNat (invalidNumeral ())

/-! ## Parsing strings -/

/--
Scans the bytes `s[i, stop)`, which must lie in `s`, as decimal digits and `_`, and returns the
number of digits and their value modulo `2^64`, or `none` if a byte is neither. If `strict`, each
`_` must follow a digit and the last byte must be a digit, as in `String.Slice.isNat`; `prev` says
whether the byte before `i` is a digit.
-/
public def scanDigits (s : @& String) (strict : Bool) (stop i : Nat) (prev : Bool) (cnt : Nat)
    (v : UInt64) : Option (Nat × UInt64) :=
  if h : i < stop ∧ i < s.utf8ByteSize then
    let c := s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr h.2)
    if '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8 then
      scanDigits s strict stop (i + 1) true (cnt + 1) (v * 10 + (c - '0'.toUInt8).toUInt64)
    else if c == '_'.toUInt8 && (prev || !strict) then scanDigits s strict stop (i + 1) false cnt v
    else none
  else if prev || !strict then some (cnt, v) else none
termination_by stop - i

/-- Appends the bytes of `s[i, stop)` other than `_` to `acc`. -/
public def collectDigits (s : @& String) (stop i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < stop ∧ i < s.utf8ByteSize then
    let c := s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr h.2)
    collectDigits s stop (i + 1) (if c == '_'.toUInt8 then acc else acc.push c)
  else acc
termination_by stop - i

/-- The value of the decimal digits in `s[start, stop)` if `scanDigits` accepts them. -/
@[inline] public unsafe def digitsToNat (s : @& String) (strict : Bool) (start stop : Nat) :
    Option Nat :=
  match scanDigits s strict stop start false 0 0 with
  | none => none
  | some (cnt, v) =>
    -- up to 19 digits fit in `v`
    if cnt ≤ 19 then some (bigUInt64ToNat v)
    else
      let b := collectDigits s stop start (ByteArray.emptyWithCapacity cnt)
      some (ofBigNat (ofDigitsDC b 0 b.size).get)

/-- Implements `String.Slice.toNat?`. -/
@[export lean_string_slice_to_nat]
public unsafe def sliceToNat (s : String.Slice) : Option Nat :=
  digitsToNat s.str true s.startInclusive.offset.byteIdx s.endExclusive.offset.byteIdx

/--
Implements the decimal case of `Lean.Syntax.decodeNatLitVal?`: the value of the digits of `s`,
which may contain `_` anywhere, or `none` if `s` contains other characters.
-/
@[export lean_decode_decimal_lit]
public unsafe def decodeDecimalLit (s : String) : Option Nat :=
  digitsToNat s false 0 s.utf8ByteSize

@[export lean_bignum_nat_big_to_decimal]
public unsafe def natToDecimal (n : Nat) : String := (toDecimal (toBigNat n)).get

@[export lean_big_size_t_to_int]
public unsafe def bigSizeTToInt (n : USize) : Int := ofIntMag false (ofUInt64 n.toUInt64)

@[export lean_bignum_big_int64_to_int]
public unsafe def bigInt64ToInt (n : Int64) : Int :=
  if n < 0 then ofIntMag true (ofUInt64 (0 - n.toUInt64)) else ofIntMag false (ofUInt64 n.toUInt64)

@[export lean_bignum_big_int_to_int]
public unsafe def bigIntToInt (n : Int32) : Int := bigInt64ToInt n.toInt64

/-! ## `Nat` arithmetic -/

@[export lean_bignum_nat_big_succ]
public unsafe def natSucc (a : Nat) : Nat := ofBigNat (add (toBigNat a) (one ())).get

@[export lean_bignum_nat_big_add]
public unsafe def natAdd (a b : Nat) : Nat := ofBigNat (add (toBigNat a) (toBigNat b)).get

@[export lean_bignum_nat_big_sub]
public unsafe def natSub (a b : Nat) : Nat := ofBigNat (sub (toBigNat a) (toBigNat b))

@[export lean_bignum_nat_big_mul]
public unsafe def natMul (a b : Nat) : Nat := ofBigNat (mul (toBigNat a) (toBigNat b)).get

@[export lean_nat_overflow_mul]
public unsafe def natOverflowMul (a b : USize) : Nat :=
  ofBigNat (mul (ofUInt64 a.toUInt64) (ofUInt64 b.toUInt64)).get

@[inline] public unsafe def isZero (n : @& Nat) : Bool := isScalar n && unbox n == 0

@[export lean_bignum_nat_big_div]
public unsafe def natDiv (a b : Nat) : Nat :=
  if isZero b then box 0 else ofBigNat (divMod (toBigNat a) (toBigNat b)).get.1

@[export lean_bignum_nat_big_div_exact]
public unsafe def natDivExact (a b : Nat) : Nat := natDiv a b

@[export lean_bignum_nat_big_mod]
public unsafe def natMod (a b : Nat) : Nat :=
  if isZero b then a else ofBigNat (divMod (toBigNat a) (toBigNat b)).get.2

@[export lean_bignum_nat_big_eq]
public unsafe def natEq (a b : Nat) : Bool := cmp (toBigNat a) (toBigNat b) == .eq

@[export lean_bignum_nat_big_le]
public unsafe def natLe (a b : Nat) : Bool := cmp (toBigNat a) (toBigNat b) != .gt

@[export lean_bignum_nat_big_lt]
public unsafe def natLt (a b : Nat) : Bool := cmp (toBigNat a) (toBigNat b) == .lt

@[export lean_bignum_nat_big_land]
public unsafe def natLand (a b : Nat) : Nat := ofBigNat (land (toBigNat a) (toBigNat b))

@[export lean_bignum_nat_big_lor]
public unsafe def natLor (a b : Nat) : Nat := ofBigNat (lor (toBigNat a) (toBigNat b))

@[export lean_bignum_nat_big_xor]
public unsafe def natXor (a b : Nat) : Nat := ofBigNat (xor (toBigNat a) (toBigNat b))

@[export lean_bignum_nat_big_shiftl]
public unsafe def natShiftLeft (a b : Nat) : Nat :=
  if isZero a then box 0
  else if !isScalar b || unbox b > uintMax then exponentTooBig 0
  else ofBigNat (shiftLeft (toBigNat a) (unbox b)).get

@[export lean_bignum_nat_big_shiftr]
public unsafe def natShiftRight (a b : Nat) : Nat :=
  -- a shift amount that is not a scalar exceeds the bit length of any `Nat`
  if !isScalar b then box 0 else ofBigNat (shiftRight (toBigNat a) (unbox b))

@[export lean_bignum_nat_pow]
public unsafe def natPow (a b : Nat) : Nat :=
  if !isScalar b || unbox b > uintMax then
    -- The result would exhaust memory for any base `≥ 2`.
    if isScalar a && unbox a ≤ 1 then a else exponentTooBig 1
  else
    let ma := toBigNat a
    let e := unbox b
    if ma.usize != 0 && trailingZeros ma == log2 ma then
      -- a power of two: shift instead of repeated squaring
      let k := log2 ma
      if k != 0 && e > ((0 : USize) - 1) / k then exponentTooBig 1
      else ofBigNat (shiftLeft (one ()) (k * e)).get
    else ofBigNat (pow ma e).get

@[export lean_bignum_nat_powmod]
public unsafe def natPowMod (b e m : Nat) : Nat :=
  if isZero m then natPow b e
  else if isScalar m && unbox m == 1 then box 0
  else ofBigNat (powMod (toBigNat b) (toBigNat e) (toBigNat m)).get

public unsafe def gcdUSize (a b : USize) : USize := if b == 0 then a else gcdUSize b (a % b)

@[export lean_bignum_nat_gcd]
public unsafe def natGcd (a b : Nat) : Nat :=
  if isScalar a && isScalar b then box (gcdUSize (unbox a) (unbox b))
  else ofBigNat (gcd (toBigNat a) (toBigNat b)).get

public def log2USize (n : USize) : USize := (n.toUInt64.log2).toUSize

@[export lean_bignum_nat_log2]
public unsafe def natLog2 (a : Nat) : Nat :=
  if isScalar a then box (log2USize (unbox a)) else (log2 (toBigNat a)).toNat

/-- The size of `a`'s representation in bytes; used for the kernel's size limits. -/
@[export lean_bignum_nat_size_in_bytes]
public unsafe def natSizeInBytes (a : Nat) : USize :=
  if isScalar a then (if System.Platform.numBits = 64 then 8 else 4) else (toBigNat a).bytes.usize

/-- The position of the lowest set bit of `n`, or `0` if `n = 0`. -/
@[inline] public def trailingZerosUSize (n : USize) : USize := log2USize (n &&& (0 - n))

@[export lean_bignum_nat_trailing_zeros]
public unsafe def natTrailingZeros (a : Nat) : Nat :=
  if isScalar a then box (trailingZerosUSize (unbox a)) else (trailingZeros (toBigNat a)).toNat

@[export lean_bignum_int_trailing_zeros]
public unsafe def intTrailingZeros (a : Int) : Nat :=
  -- the magnitude has the same trailing zeros as the two's complement representation
  if isScalarInt a then
    let v := (scalarToInt64 a).toUInt64
    box (v &&& (0 - v)).log2.toUSize
  else (match toBigInt a with | ⟨_, m⟩ => trailingZeros m).toNat

/-! ## `Int` arithmetic -/

@[export lean_big_int_to_nat]
public unsafe def bigIntToNat (a : Int) : Nat := ofBigNat (unsafeCast a)

/-- Applies a `BigInt` operation to `Int`s. Destructuring each argument right away keeps the
`BigInt`s from being allocated. -/
@[inline] public unsafe def intBinop (f : BigInt → BigInt → Res BigInt) (a b : @& Int) : Int :=
  match toBigInt a with
  | ⟨na, ma⟩ =>
    match toBigInt b with
    | ⟨nb, mb⟩ => ofBigInt (f ⟨na, ma⟩ ⟨nb, mb⟩).get

@[export lean_bignum_int_big_neg]
public unsafe def intNeg (a : Int) : Int :=
  match toBigInt a with
  | ⟨n, m⟩ => ofIntMag (!n) m

@[export lean_bignum_int_big_add]
public unsafe def intAdd (a b : Int) : Int := intBinop BigInt.add a b

@[export lean_bignum_int_big_sub]
public unsafe def intSub (a b : Int) : Int := intBinop BigInt.sub a b

@[export lean_bignum_int_big_mul]
public unsafe def intMul (a b : Int) : Int := intBinop BigInt.mul a b

/-- Division rounding toward zero. -/
@[export lean_bignum_int_big_div]
public unsafe def intDiv (a b : Int) : Int := intBinop BigInt.tdiv a b

@[export lean_bignum_int_big_div_exact]
public unsafe def intDivExact (a b : Int) : Int := intDiv a b

/-- The remainder of `intDiv`, which has the sign of `a`. -/
@[export lean_bignum_int_big_mod]
public unsafe def intMod (a b : Int) : Int := intBinop BigInt.tmod a b

/-- Euclidean division: the remainder is non-negative. -/
@[export lean_bignum_int_big_ediv]
public unsafe def intEDiv (a b : Int) : Int := intBinop BigInt.ediv a b

@[export lean_bignum_int_big_emod]
public unsafe def intEMod (a b : Int) : Int := intBinop BigInt.emod a b

@[inline] public unsafe def intCmp (a b : @& Int) : Ordering :=
  match toBigInt a with
  | ⟨na, ma⟩ =>
    match toBigInt b with
    | ⟨nb, mb⟩ => BigInt.cmp ⟨na, ma⟩ ⟨nb, mb⟩

@[export lean_bignum_int_big_eq]
public unsafe def intEq (a b : Int) : Bool := intCmp a b == .eq

@[export lean_bignum_int_big_le]
public unsafe def intLe (a b : Int) : Bool := intCmp a b != .gt

@[export lean_bignum_int_big_lt]
public unsafe def intLt (a b : Int) : Bool := intCmp a b == .lt

@[export lean_bignum_int_big_nonneg]
public unsafe def intNonneg (a : Int) : Bool :=
  match toBigInt a with
  | ⟨n, _⟩ => !n

/-! ## Conversions to fixed-width integers (modulo the width) -/

@[export lean_bignum_uint8_of_big_nat]
public unsafe def uint8OfBigNat (a : Nat) : UInt8 := (low64 (toBigNat a)).toUInt8

@[export lean_bignum_uint16_of_big_nat]
public unsafe def uint16OfBigNat (a : Nat) : UInt16 := (low64 (toBigNat a)).toUInt16

@[export lean_bignum_uint32_of_big_nat]
public unsafe def uint32OfBigNat (a : Nat) : UInt32 := (low64 (toBigNat a)).toUInt32

@[export lean_bignum_uint64_of_big_nat]
public unsafe def uint64OfBigNat (a : Nat) : UInt64 := low64 (toBigNat a)

@[export lean_bignum_usize_of_big_nat]
public unsafe def usizeOfBigNat (a : Nat) : USize := (low64 (toBigNat a)).toUSize

/-- The two's complement bits of `a` modulo `2^64`. -/
@[inline] public unsafe def low64Int (a : @& Int) : UInt64 :=
  match toBigInt a with
  | ⟨n, m⟩ => BigInt.low64 ⟨n, m⟩

@[export lean_bignum_int8_of_big_int]
public unsafe def int8OfBigInt (a : Int) : Int8 := (low64Int a).toUInt8.toInt8

@[export lean_bignum_int16_of_big_int]
public unsafe def int16OfBigInt (a : Int) : Int16 := (low64Int a).toUInt16.toInt16

@[export lean_bignum_int32_of_big_int]
public unsafe def int32OfBigInt (a : Int) : Int32 := (low64Int a).toUInt32.toInt32

@[export lean_bignum_int64_of_big_int]
public unsafe def int64OfBigInt (a : Int) : Int64 := (low64Int a).toInt64

@[export lean_bignum_isize_of_big_int]
public unsafe def isizeOfBigInt (a : Int) : ISize := ISize.ofUSize (low64Int a).toUSize

end Nat.Big.Runtime
