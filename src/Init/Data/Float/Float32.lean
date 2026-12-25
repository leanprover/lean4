/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Julia Himmel
-/
module

prelude
public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float32

@[expose] public section

/--
32-bit floating-point numbers.

`Float32` corresponds to the IEEE 754 *binary32* format (`float` in C or `f32` in Rust).
Floating-point numbers are a finite representation of a subset of the real numbers, extended with
extra “sentinel” values that represent undefined and infinite results as well as separate positive
and negative zeroes. Arithmetic on floating-point numbers approximates the corresponding operations
on the real numbers by rounding the results to numbers that are representable, propagating error and
infinite values.

Floating-point numbers include [subnormal numbers](https://en.wikipedia.org/wiki/Subnormal_number).
Their special values are:
 * `NaN`, which denotes a class of “not a number” values that result from operations such as
   dividing zero by zero, and
 * `Inf` and `-Inf`, which represent positive and infinities that result from dividing non-zero
   values by zero.

Like other low-level types, `Float32` is special-cased by the Lean compiler to correspond to the C
`float` type. From the point of view of Lean's logic, `Float32` is equivalent to `Float32.Model`
(via the functions `Float32.toModel` and `Float32.ofModel`), which is itself a subtype of `UInt32`.
Some of the operations on `Float32` are defined in terms of their `Float32.Model` counterparts,
while others are opaque to Lean's kernel.
-/
structure Float32 where
  /-- Constructs a `Float32` from a `Float32.Model`. -/
  ofModel ::
  /-- Converts a `Float32` into a `Float32.Model`. -/
  toModel : Float32.Model

attribute [extern "lean_float32_to_bits"] Float32.toModel
attribute [extern "lean_float32_of_bits"] Float32.ofModel

deriving instance DecidableEq for Float32

instance : Nonempty Float32 :=
  ⟨⟨default⟩⟩

/--
The special floating-point value `NaN`, short for “not a number”. This value comes up as the result
of erroneous computation like `0 / 0`.

Comparing any value with `NaN` using `==`, `<`, `≤` results in `false`, including `nan == nan`
and `nan ≤ nan`. However, comparing with `NaN` using propositional equality will result in `true`
if and only if the other value is also `NaN`, which means that `nan = nan` is true.

Note: While there are many bit patterns that represent a “not a number” value, they are all equal
in the logical model of `Float32`, that is, all floating-point values `f : Float32` with `f.isNaN`
are propositionally equal to `nan`.
-/
def Float32.nan : Float32 := .ofModel .nan

/--
The special floating-point value `+Inf`, short for positive infinity, used as a result for
overflowing computations like `1 / 0`.
-/
def Float32.inf : Float32 := .ofModel .inf

/--
Adds two 32-bit floating-point numbers according to IEEE 754. Typically used via the `+` operator.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C addition operator.
-/
@[extern "lean_float32_add"] def Float32.add : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel + b.toModel)
/--
Subtracts 32-bit floating-point numbers according to IEEE 754. Typically used via the `-` operator.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C subtraction operator.
-/
@[extern "lean_float32_sub"] def Float32.sub : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel - b.toModel)
/--
Multiplies 32-bit floating-point numbers according to IEEE 754. Typically used via the `*` operator.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C multiplication operator.
-/
@[extern "lean_float32_mul"] def Float32.mul : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel * b.toModel)
/--
Divides 32-bit floating-point numbers according to IEEE 754. Typically used via the `/` operator.

In Lean, division by zero typically yields zero. For `Float32`, it instead yields either `Inf`,
`-Inf`, or `NaN`.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C division operator.
-/
@[extern "lean_float32_div"] def Float32.div : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel / b.toModel)
/--
Negates 32-bit floating-point numbers according to IEEE 754. Typically used via the `-` prefix
operator.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C negation operator.
-/
@[extern "lean_float32_negate"] def Float32.neg : Float32 → Float32 :=
  fun a => .ofModel (-a.toModel)

/--
Strict inequality of floating-point numbers. Typically used via the `<` operator.
-/
@[extern "lean_float32_decLt"] def Float32.lt : Float32 → Float32 → Bool :=
  fun a b => a.toModel < b.toModel

/--
Non-strict inequality of floating-point numbers. Typically used via the `≤` operator.
-/
@[extern "lean_float32_decLe"] def Float32.le : Float32 → Float32 → Bool :=
  fun a b => a.toModel ≤ b.toModel

/--
Bit-for-bit conversion from `UInt32`. Interprets a `UInt32` as a `Float32`, ignoring the numeric
value and treating the `UInt32`'s bit pattern as a `Float32`.

`Float32`s and `UInt32`s have the same endianness on all supported platforms. IEEE 754 very
precisely specifies the bit layout of floats.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_of_bits"] def Float32.ofBits : UInt32 → Float32 :=
  fun a => .ofModel <| .ofBits a

/--
Bit-for-bit conversion to `UInt32`. Interprets a `Float32` as a `UInt32`, ignoring the numeric value
and treating the `Float32`'s bit pattern as a `UInt32`.

`Float32`s and `UInt32`s have the same endianness on all supported platforms. IEEE 754 very
precisely specifies the bit layout of floats.

This function is distinct from `Float.toUInt32`, which attempts to preserve the numeric value rather
than reinterpreting the bit pattern.
-/
@[extern "lean_float32_to_bits"] def Float32.toBits : Float32 → UInt32 :=
  fun a => a.toModel.toBits

instance : Add Float32 := ⟨Float32.add⟩
instance : Sub Float32 := ⟨Float32.sub⟩
instance : Mul Float32 := ⟨Float32.mul⟩
instance : Div Float32 := ⟨Float32.div⟩
instance : Neg Float32 := ⟨Float32.neg⟩
instance : LT Float32  := ⟨fun a b => a.lt b⟩
instance : LE Float32  := ⟨fun a b => a.le b⟩

/--
Checks whether two floating-point numbers are equal according to IEEE 754.

Floating-point equality does not correspond with propositional equality. In particular, it is not
reflexive since `NaN != NaN`, and it is not a congruence because `0.0 == -0.0`, but
`1.0 / 0.0 != 1.0 / -0.0`.

This function does not reduce in the kernel. It is compiled to the C equality operator.
-/
@[extern "lean_float32_beq"] def Float32.beq (a b : Float32) : Bool :=
  a.toModel == b.toModel

instance : BEq Float32 := ⟨Float32.beq⟩

/--
Compares two floating point numbers for strict inequality.

This function does not reduce in the kernel. It is compiled to the C inequality operator.
-/
@[extern "lean_float32_decLt"] instance Float32.decLt (a b : Float32) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.lt b))

/--
Compares two floating point numbers for non-strict inequality.

This function does not reduce in the kernel. It is compiled to the C inequality operator.
-/
@[extern "lean_float32_decLe"] instance Float32.decLe (a b : Float32) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.le b))

/--
Converts a floating-point number to the shortest decimal that reads back to the same number,
such as `0.1`, `1.0` or `1e-09`.

This function does not reduce in the kernel.
-/
@[extern "lean_float32_to_string"] opaque Float32.toString : Float32 → String
/--
Converts a floating-point number to an 8-bit unsigned integer.

If the given `Float32` is non-negative, truncates the value to a positive integer, rounding down and
clamping to the range of `UInt8`. Returns `0` if the `Float32` is negative or `NaN`, and returns the
largest `UInt8` value (i.e. `UInt8.size - 1`) if the float is larger than it.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_to_uint8"] def Float32.toUInt8 : Float32 → UInt8 :=
  fun a => a.toModel.toUInt8
/--
Converts a floating-point number to a 16-bit unsigned integer.

If the given `Float32` is non-negative, truncates the value to a positive integer, rounding down and
clamping to the range of `UInt16`. Returns `0` if the `Float32` is negative or `NaN`, and returns
the largest `UInt16` value (i.e. `UInt16.size - 1`) if the float is larger than it.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_to_uint16"] def Float32.toUInt16 : Float32 → UInt16 :=
  fun a => a.toModel.toUInt16
/--
Converts a floating-point number to a 32-bit unsigned integer.

If the given `Float32` is non-negative, truncates the value to a positive integer, rounding down and
clamping to the range of `UInt32`. Returns `0` if the `Float32` is negative or `NaN`, and returns
the largest `UInt32` value (i.e. `UInt32.size - 1`) if the float is larger than it.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_to_uint32"] def Float32.toUInt32 : Float32 → UInt32 :=
  fun a => a.toModel.toUInt32
/--
Converts a floating-point number to a 64-bit unsigned integer.

If the given `Float32` is non-negative, truncates the value to a positive integer, rounding down and
clamping to the range of `UInt64`. Returns `0` if the `Float32` is negative or `NaN`, and returns
the largest `UInt64` value (i.e. `UInt64.size - 1`) if the float is larger than it.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_to_uint64"] def Float32.toUInt64 : Float32 → UInt64 :=
  fun a => a.toModel.toUInt64
/--
Converts a floating-point number to a word-sized unsigned integer.

If the given `Float32` is non-negative, truncates the value to a positive integer, rounding down and
clamping to the range of `USize`. Returns `0` if the `Float32` is negative or `NaN`, and returns the
largest `USize` value (i.e. `USize.size - 1`) if the float is larger than it.

This function has a logical model in terms of `Float32.Model`.
-/
@[extern "lean_float32_to_usize"] def Float32.toUSize : Float32 → USize :=
  fun a => a.toModel.toUSize

/--
Checks whether a floating point number is a `NaN` ("not a number") value.

`NaN` values result from operations that might otherwise be errors, such as dividing zero by zero.

This function returns `true` if and only if the input is propositionally equal to `Float32.nan`.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C operator `isnan`.
-/
@[extern "lean_float32_isnan"] def Float32.isNaN : Float32 → Bool :=
  fun a => a.toModel.isNaN
/--
Checks whether a floating-point number is finite, that is, whether it is normal, subnormal, or zero,
but not infinite or `NaN`.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C operator `isfinite`.
-/
@[extern "lean_float32_isfinite"] def Float32.isFinite : Float32 → Bool :=
  fun a => a.toModel.isFinite
/--
Checks whether a floating-point number is a positive or negative infinite number, but not a finite
number or `NaN`.

This function has a logical model in terms of `Float32.Model`. It is compiled to the C operator `isinf`.
-/
@[extern "lean_float32_isinf"] def Float32.isInf : Float32 → Bool :=
  fun a => a.toModel.isInf

/--
Returns `true` if the sign bit of `x` is set, including for negative zero and negative infinity.
Returns `false` for `NaN` because `Float32.toBits` uses a canonical representation with a clear sign bit.
-/
@[inline] def Float32.signBit (x : Float32) : Bool :=
  decide (x.toBits ≥ 0x80000000)

/--
Splits the given float `x` into a significand/exponent pair `(s, i)` such that `x = s * 2^i` where
`s ∈ (-1;-0.5] ∪ [0.5; 1)`. Returns an undefined value if `x` is not finite.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`frexp`.
-/
@[extern "lean_float32_frexp"] opaque Float32.frExp : Float32 → Float32 × Int

instance : ToString Float32 where
  toString := Float32.toString

/-- Obtains the `Float32` whose value is the same as the given `UInt8`. -/
@[extern "lean_uint8_to_float32"] def UInt8.toFloat32 (n : UInt8) : Float32 :=
  .ofModel (.ofUInt8 n)
/-- Obtains the `Float32` whose value is the same as the given `UInt16`. -/
@[extern "lean_uint16_to_float32"] def UInt16.toFloat32 (n : UInt16) : Float32 :=
  .ofModel (.ofUInt16 n)
/--
Obtains a `Float32` whose value is near the given `UInt32`.

It will be exactly the value of the given `UInt32` if such a `Float32` exists. If no such `Float32`
exists, the returned value will either be the smallest `Float32` that is larger than the given
value, or the largest `Float32` that is smaller than the given value.

This function has a logical model in terms of `Float32.Model`, but is overridden at runtime with an
efficient implementation.
-/
@[extern "lean_uint32_to_float32"] def UInt32.toFloat32 (n : UInt32) : Float32 :=
  .ofModel (.ofUInt32 n)
/--
Obtains a `Float32` whose value is near the given `UInt64`.

It will be exactly the value of the given `UInt64` if such a `Float32` exists. If no such `Float32`
exists, the returned value will either be the smallest `Float32` that is larger than the given
value, or the largest `Float32` that is smaller than the given value.

This function has a logical model in terms of `Float32.Model`, but is overridden at runtime with an
efficient implementation.
-/
@[extern "lean_uint64_to_float32"] def UInt64.toFloat32 (n : UInt64) : Float32 :=
  .ofModel (.ofUInt64 n)
/-- Obtains a `Float32` whose value is near the given `USize`.

It will be exactly the value of the given `USize` if such a `Float32` exists. If no such `Float32`
exists, the returned value will either be the smallest `Float32` that is larger than the given
value, or the largest `Float32` that is smaller than the given value.

This function has a logical model in terms of `Float32.Model`, but is overridden at runtime with an
efficient implementation.
-/
@[extern "lean_usize_to_float32"] def USize.toFloat32 (n : USize) : Float32 :=
  .ofModel (.ofUSize n)

instance : Inhabited Float32 where
  default := UInt64.toFloat32 0

protected def Float32.repr (n : Float32) (prec : Nat) : Std.Format :=
  if n.toBits >>> 31 == 1 then Repr.addAppParen (toString n) prec else toString n

instance : Repr Float32 where
  reprPrec := Float32.repr

instance : ReprAtom Float32  := ⟨⟩

/--
Computes the sine of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`sinf`.
-/
@[extern "sinf"] opaque Float32.sin : Float32 → Float32
/--
Computes the cosine of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`cosf`.
-/
@[extern "cosf"] opaque Float32.cos : Float32 → Float32
/--
Computes the tangent of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`tanf`.
-/
@[extern "tanf"] opaque Float32.tan : Float32 → Float32
/--
Computes the arc sine (inverse sine) of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`asinf`.
-/
@[extern "asinf"] opaque Float32.asin : Float32 → Float32
/--
Computes the arc cosine (inverse cosine) of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`acosf`.
-/
@[extern "acosf"] opaque Float32.acos : Float32 → Float32
/--
Computes the arc tangent (inverse tangent) of a floating-point number in radians.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`atanf`.
-/
@[extern "atanf"] opaque Float32.atan : Float32 → Float32
/--
Computes the arc tangent (inverse tangent) of `y / x` in radians, in the range `-π`–`π`. The signs
of the arguments determine the quadrant of the result.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`atan2f`.
-/
@[extern "atan2f"] opaque Float32.atan2 : Float32 → Float32 → Float32
/--
Computes the hyperbolic sine of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`sinhf`.
-/
@[extern "sinhf"] opaque Float32.sinh : Float32 → Float32
/--
Computes the hyperbolic cosine of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`coshf`.
-/
@[extern "coshf"] opaque Float32.cosh : Float32 → Float32
/--
Computes the hyperbolic tangent of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`tanhf`.
-/
@[extern "tanhf"] opaque Float32.tanh : Float32 → Float32
/--
Computes the hyperbolic arc sine (inverse sine) of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`asinhf`.
-/
@[extern "asinhf"] opaque Float32.asinh : Float32 → Float32
/--
Computes the hyperbolic arc cosine (inverse cosine) of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`acoshf`.
-/
@[extern "acoshf"] opaque Float32.acosh : Float32 → Float32
/--
Computes the hyperbolic arc tangent (inverse tangent) of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`atanhf`.
-/
@[extern "atanhf"] opaque Float32.atanh : Float32 → Float32
/--
Computes the exponential `e^x` of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`expf`.
-/
@[extern "expf"] opaque Float32.exp : Float32 → Float32
/--
Computes `e^x - 1` for a floating-point number `x`. This is more accurate than `x.exp - 1`
when `x` is close to zero.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`expm1f`.
-/
@[extern "expm1f"] opaque Float32.expm1 : Float32 → Float32
/--
Computes the base-2 exponential `2^x` of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`exp2f`.
-/
@[extern "exp2f"] opaque Float32.exp2 : Float32 → Float32
/--
Computes the natural logarithm `ln x` of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`logf`.
-/
@[extern "logf"] opaque Float32.log : Float32 → Float32
/--
Computes the base-2 logarithm of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`log2f`.
-/
@[extern "log2f"] opaque Float32.log2 : Float32 → Float32
/--
Computes the base-10 logarithm of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`log10f`.
-/
@[extern "log10f"] opaque Float32.log10 : Float32 → Float32
/--
Computes `ln (1 + x)`, the natural logarithm of one plus a floating-point number. This is more
accurate than `(1 + x).log` when `x` is close to zero.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`log1pf`.
-/
@[extern "log1pf"] opaque Float32.log1p : Float32 → Float32
/--
Raises one floating-point number to the power of another. Typically used via the `^` operator.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`powf`.
-/
@[extern "powf"] opaque Float32.pow : Float32 → Float32 → Float32
/--
Computes the square root of a floating-point number.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code by
the C function `sqrtf`.
-/
@[extern "sqrtf"] def Float32.sqrt : Float32 → Float32 :=
  fun a => .ofModel a.toModel.sqrt
/--
Computes the fused multiply-add `x * y + z` of three floating-point numbers. This operation is performed with a single rounding, which can be more accurate than performing the multiplication and addition separately.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code
by the C function `fmaf`.
-/
@[extern "fmaf"] def Float32.fma : Float32 → Float32 → Float32 → Float32 :=
  fun x y z => .ofModel (x.toModel.fma y.toModel z.toModel)
/--
Computes the cube root of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`cbrtf`.
-/
@[extern "cbrtf"] opaque Float32.cbrt : Float32 → Float32
/--
Computes `√(x² + y²)` while avoiding unnecessary overflow or underflow in intermediate results.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`hypotf`.
-/
@[extern "hypotf"] opaque Float32.hypot : Float32 → Float32 → Float32
/--
Computes the error function of a floating-point number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`erff`.
-/
@[extern "erff"] opaque Float32.erf : Float32 → Float32
/--
Computes the complementary error function `1 - erf x`. This is more accurate than subtracting
`x.erf` from `1` when `x.erf` is close to `1`.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`erfcf`.
-/
@[extern "erfcf"] opaque Float32.erfc : Float32 → Float32
/--
Computes the gamma function `Γ(x)`. For positive integers `n`, `Γ(n) = (n - 1)!`.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`tgammaf`.
-/
@[extern "tgammaf"] opaque Float32.gamma : Float32 → Float32
/--
Computes the ceiling of a floating-point number, which is the smallest integer that's no smaller
than the given number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`ceilf`.

Examples:
 * `Float32.ceil 1.5 = 2`
 * `Float32.ceil (-1.5) = (-1)`
-/
@[extern "ceilf"] opaque Float32.ceil : Float32 → Float32
/--
Computes the floor of a floating-point number, which is the largest integer that's no larger
than the given number.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`floorf`.

Examples:
 * `Float32.floor 1.5 = 1`
 * `Float32.floor (-1.5) = (-2)`
-/
@[extern "floorf"] opaque Float32.floor : Float32 → Float32
/--
Rounds to an integer toward zero, preserving the sign of the input.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`truncf`.
-/
@[extern "truncf"] opaque Float32.trunc : Float32 → Float32
/--
Rounds to the nearest integer, rounding away from zero at half-way points.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`roundf`.
-/
@[extern "roundf"] opaque Float32.round : Float32 → Float32
/--
Computes the remainder `x - n * y`, where `n` is the exact quotient `x / y` rounded toward zero.
For example, `Float32.fmod 7 2 = 1`. See also `Float32.remainder`.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`fmodf`.
-/
@[extern "fmodf"] opaque Float32.fmod : Float32 → Float32 → Float32
/--
Computes the remainder `x - n * y`, where `n` is the exact quotient `x / y` rounded to the nearest
integer, breaking ties toward even. For example, `Float32.remainder 7 2 = -1`. See also `Float32.fmod`.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`remainderf`.
-/
@[extern "remainderf"] opaque Float32.remainder : Float32 → Float32 → Float32
/--
Returns the next representable number after `x` in the direction of `y`. If `x == y`, returns `y`,
including its sign when both arguments are zero. If either argument is `NaN`, returns `NaN`.

This function does not reduce in the kernel. It is implemented in compiled code by the C function
`nextafterf`.
-/
@[extern "nextafterf"] opaque Float32.nextAfter : Float32 → Float32 → Float32
/--
Computes the absolute value of a floating-point number.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code by
the C function `fabsf`.
-/
@[extern "fabsf"] def Float32.abs : Float32 → Float32 :=
  fun a => .ofModel a.toModel.abs

/--
Returns the magnitude of `x` with the sign of `y`, including when `y` is negative zero.
If `y` is `NaN`, its canonical representation supplies a positive sign.
-/
@[inline] def Float32.copySign (x y : Float32) : Float32 :=
  if y.signBit then -x.abs else x.abs

instance : HomogeneousPow Float32 := ⟨Float32.pow⟩

/--
Computes the IEEE-754-2019 `minimum` operation of two floats.

This operation returns `NaN` if one of the operands is `NaN`, and
considers `-0` to be smaller than `+0`.

See also `Float32.minimumNumber` for the variant that returns finite numbers
over `NaN`.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code
by a compiler intrinsic if available.
-/
@[extern "lean_float32_minimum"] def Float32.minimum : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel.minimum b.toModel)

/--
Computes the IEEE-754-2019 `minimumNumber` operation of two floats.

If one of the operands is `NaN` and the other is a number, then this
operation will return that number.

See also `Float32.minimum` for the variant that always propagates `NaN`.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code
by a compiler intrinsic if available.
-/
@[extern "lean_float32_minimum_number"] def Float32.minimumNumber : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel.minimumNumber b.toModel)

/--
Computes the IEEE-754-2019 `maximum` operation of two floats.

This operation returns `NaN` if one of the operands is `NaN`, and
considers `-0` to be smaller than `+0`.

See also `Float32.maximumNumber` for the variant that returns finite numbers
over `NaN`.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code
by a compiler intrinsic if available.
-/
@[extern "lean_float32_maximum"] def Float32.maximum : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel.maximum b.toModel)

/--
Computes the IEEE-754-2019 `maximumNumber` operation of two floats.

If one of the operands is `NaN` and the other is a number, then this
operation will return that number.

See also `Float32.maximum` for the variant that always propagates `NaN`.

This function has a logical model in terms of `Float32.Model`. It is implemented in compiled code
by a compiler intrinsic if available.
-/
@[extern "lean_float32_maximum_number"] def Float32.maximumNumber : Float32 → Float32 → Float32 :=
  fun a b => .ofModel (a.toModel.maximumNumber b.toModel)

instance : Min Float32 where
  min := Float32.minimum

instance : Max Float32 where
  max := Float32.maximum

/--
Efficiently computes `x * 2^i`.

This function does not reduce in the kernel.
-/
@[extern "lean_float32_scaleb"]
opaque Float32.scaleB (x : Float32) (i : @& Int) : Float32

/--
Converts a 32-bit floating-point number to a 64-bit floating-point number. This conversion is exact.

This function has a logical model in terms of `Float32.Model`. It is compiled to a C cast.
-/
@[extern "lean_float32_to_float"] def Float32.toFloat : Float32 → Float :=
  fun a => .ofModel a.toModel.toFloat
/--
Converts a 64-bit floating-point number to a 32-bit floating-point number.
This may lose precision. The result is rounded to nearest, with ties to even.

This function has a logical model in terms of `Float.Model`. It is compiled to a C cast.
-/
@[extern "lean_float_to_float32"] def Float.toFloat32 : Float → Float32 :=
  fun a => .ofModel a.toModel.toFloat32
