// Lean compiler output
// Module: Init.Data.Nat.BigRuntime
// Imports: public import Init.Data.Nat.Big public import Init.Data.SInt.Basic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint64_t l_Lean_Runtime_Big_low64(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
uint32_t lean_usize_to_uint32(size_t);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_uint32_land(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint64_t lean_int32_to_int64(uint32_t);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Runtime_Big_cmp(lean_object*, lean_object*);
uint64_t lean_int64_of_nat(lean_object*);
uint8_t lean_int64_dec_lt(uint64_t, uint64_t);
lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint64_t lean_uint8_to_uint64(uint8_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint16_t lean_uint64_to_uint16(uint64_t);
lean_object* l_Lean_Runtime_Big_powMod(lean_object*, lean_object*, lean_object*);
uint32_t lean_uint64_to_uint32(uint64_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Runtime_Big_shiftLeft(lean_object*, size_t);
lean_object* l_Lean_Runtime_Big_pow(lean_object*, size_t);
size_t l_Lean_Runtime_Big_trailingZeros(lean_object*);
size_t l_Lean_Runtime_Big_log2(lean_object*);
size_t lean_usize_div(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_uint64_to_uint8(uint64_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_Lean_Runtime_Big_ofDigitsDC(lean_object*, lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint64_t lean_uint64_log2(uint64_t);
lean_object* l_Lean_Runtime_Big_xor(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_mul(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_add(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_sub(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_divMod(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_gcd(lean_object*, lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* l_Lean_Runtime_Big_toDecimal(lean_object*);
lean_object* l_Lean_Runtime_Big_lor(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_land(lean_object*, lean_object*);
uint64_t lean_uint64_land(uint64_t, uint64_t);
lean_object* l_Lean_Runtime_Big_shiftRight(lean_object*, size_t);
LEAN_EXPORT size_t l_Lean_Runtime_maxSmallNat;
LEAN_EXPORT uint64_t l_Lean_Runtime_smallIntBound;
LEAN_EXPORT size_t l_Lean_Runtime_uintMax;
LEAN_EXPORT lean_object* l_Lean_Runtime_one___redArg();
LEAN_EXPORT lean_object* l_Lean_Runtime_one___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_one(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_isNegBig(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_isNegBig___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_digitsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_digitsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_gcdUSize(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_gcdUSize___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_log2USize(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_log2USize___boxed(lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_trailingZerosUSize(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_trailingZerosUSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_scanDigits(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_scanDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_collectDigits(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_collectDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_scalarToInt64(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_scalarToInt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_toBigNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofBigNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_toBigInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofBigInt(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_isZero(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_isZero___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToNat(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64ToNat(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64ToNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOfDecimal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intOfDecimal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natToDecimal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToInt(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64ToInt(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64ToInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_digitsToNat(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_digitsToNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_sliceToNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_decodeDecimalLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_decodeDecimalLit___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSucc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natAdd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSub(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natMul(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOverflowMul(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOverflowMul___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Runtime_NumRepr_natDiv___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Runtime_NumRepr_natDiv___boxed__const__1 = (const lean_object*)&l_Lean_Runtime_NumRepr_natDiv___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natDiv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natMod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natLe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natXor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natShiftLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natShiftRight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natPow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natPowMod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natGcd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLog2(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_natSizeInBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSizeInBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natTrailingZeros(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intTrailingZeros(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intToNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intBinop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intNeg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intCmp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intCmp___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intLe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intLe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intLt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intNonneg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intNonneg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_uint8OfNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint8OfNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Runtime_NumRepr_uint16OfNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint16OfNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Runtime_NumRepr_uint32OfNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint32OfNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_uint64OfNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64OfNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_usizeOfNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeOfNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_low64Int(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_low64Int___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_int8OfInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int8OfInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Runtime_NumRepr_int16OfInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int16OfInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Runtime_NumRepr_int32OfInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int32OfInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_int64OfInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64OfInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_isizeOfInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_isizeOfInt___boxed(lean_object*, lean_object*);
uint8_t lean_is_scalar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_isScalar___boxed(lean_object*);
size_t lean_unbox(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_unbox___boxed(lean_object*);
lean_object* lean_box(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_box___boxed(lean_object*);
uint8_t lean_is_scalar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_isScalarInt___boxed(lean_object*);
size_t lean_unbox(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_unboxInt___boxed(lean_object*);
lean_object* lean_int64_to_int_sint(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_ofSmallInt64___boxed(lean_object*);
lean_object* lean_bignum_panic_exponent_too_big(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_exponentTooBig___boxed(lean_object*);
lean_object* lean_bignum_panic_invalid_numeral(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_invalidNumeral___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_big_usize_to_nat(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigUSizeToNat___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_big_uint64_to_nat(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigUInt64ToNat___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_of_decimal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_of_decimal(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object*);
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigSizeTToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigInt64ToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigIntToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object*);
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_natOverflowMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object*);
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natSizeInBytes___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intNonneg___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint8OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint16OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint32OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint64OfBigNat___boxed(lean_object*);
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_usizeOfBigNat___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_int8OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_int16OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_int32OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_int64OfBigInt___boxed(lean_object*);
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_isizeOfBigInt___boxed(lean_object*);
static size_t _init_l_Lean_Runtime_maxSmallNat(void){
_start:
{
size_t v___x_1_; size_t v___x_2_; size_t v___x_3_; 
v___x_1_ = ((size_t)1ULL);
v___x_2_ = ((size_t)18446744073709551615ULL);
v___x_3_ = lean_usize_shift_right(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static uint64_t _init_l_Lean_Runtime_smallIntBound(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; uint8_t v___x_6_; 
v___x_4_ = l_System_Platform_numBits;
v___x_5_ = lean_unsigned_to_nat(64u);
v___x_6_ = lean_nat_dec_eq(v___x_4_, v___x_5_);
if (v___x_6_ == 0)
{
uint64_t v___x_7_; 
v___x_7_ = 1073741824ULL;
return v___x_7_;
}
else
{
uint64_t v___x_8_; 
v___x_8_ = 2147483648ULL;
return v___x_8_;
}
}
}
static size_t _init_l_Lean_Runtime_uintMax(void){
_start:
{
size_t v___x_9_; 
v___x_9_ = ((size_t)4294967295ULL);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_one___redArg(){
_start:
{
uint64_t v___x_11_; lean_object* v___x_12_; 
v___x_11_ = 1ULL;
v___x_12_ = l_Lean_Runtime_Big_ofUInt64(v___x_11_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_one___redArg___boxed(lean_object* v___dummy_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_Runtime_one___redArg();
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_one(lean_object* v_x_15_){
_start:
{
uint64_t v___x_16_; lean_object* v___x_17_; 
v___x_16_ = 1ULL;
v___x_17_ = l_Lean_Runtime_Big_ofUInt64(v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_isNegBig(lean_object* v_b_18_){
_start:
{
size_t v___x_19_; size_t v___x_20_; size_t v___x_21_; size_t v___x_22_; uint8_t v___x_23_; 
v___x_19_ = lean_sarray_size(v_b_18_);
v___x_20_ = ((size_t)7ULL);
v___x_21_ = lean_usize_land(v___x_19_, v___x_20_);
v___x_22_ = ((size_t)1ULL);
v___x_23_ = lean_usize_dec_eq(v___x_21_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_isNegBig___boxed(lean_object* v_b_24_){
_start:
{
uint8_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l_Lean_Runtime_isNegBig(v_b_24_);
lean_dec_ref(v_b_24_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_digitsFrom(lean_object* v_b_27_, lean_object* v_i_28_){
_start:
{
lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_29_ = lean_byte_array_size(v_b_27_);
v___x_30_ = lean_nat_dec_lt(v_i_28_, v___x_29_);
if (v___x_30_ == 0)
{
uint8_t v___x_31_; 
lean_dec(v_i_28_);
v___x_31_ = 1;
return v___x_31_;
}
else
{
uint8_t v___x_32_; uint8_t v___x_33_; uint8_t v___x_34_; 
v___x_32_ = 48;
v___x_33_ = lean_byte_array_fget(v_b_27_, v_i_28_);
v___x_34_ = lean_uint8_dec_le(v___x_32_, v___x_33_);
if (v___x_34_ == 0)
{
lean_dec(v_i_28_);
return v___x_34_;
}
else
{
uint8_t v___x_35_; uint8_t v___x_36_; 
v___x_35_ = 57;
v___x_36_ = lean_uint8_dec_le(v___x_33_, v___x_35_);
if (v___x_36_ == 0)
{
lean_dec(v_i_28_);
return v___x_36_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(1u);
v___x_38_ = lean_nat_add(v_i_28_, v___x_37_);
lean_dec(v_i_28_);
v_i_28_ = v___x_38_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_digitsFrom___boxed(lean_object* v_b_40_, lean_object* v_i_41_){
_start:
{
uint8_t v_res_42_; lean_object* v_r_43_; 
v_res_42_ = l_Lean_Runtime_digitsFrom(v_b_40_, v_i_41_);
lean_dec_ref(v_b_40_);
v_r_43_ = lean_box(v_res_42_);
return v_r_43_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_gcdUSize(size_t v_a_44_, size_t v_b_45_){
_start:
{
size_t v___x_46_; uint8_t v___x_47_; 
v___x_46_ = ((size_t)0ULL);
v___x_47_ = lean_usize_dec_eq(v_b_45_, v___x_46_);
if (v___x_47_ == 0)
{
size_t v___x_48_; 
v___x_48_ = lean_usize_mod(v_a_44_, v_b_45_);
v_a_44_ = v_b_45_;
v_b_45_ = v___x_48_;
goto _start;
}
else
{
return v_a_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_gcdUSize___boxed(lean_object* v_a_50_, lean_object* v_b_51_){
_start:
{
size_t v_a_boxed_52_; size_t v_b_boxed_53_; size_t v_res_54_; lean_object* v_r_55_; 
v_a_boxed_52_ = lean_unbox_usize(v_a_50_);
lean_dec(v_a_50_);
v_b_boxed_53_ = lean_unbox_usize(v_b_51_);
lean_dec(v_b_51_);
v_res_54_ = l_Lean_Runtime_gcdUSize(v_a_boxed_52_, v_b_boxed_53_);
v_r_55_ = lean_box_usize(v_res_54_);
return v_r_55_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_log2USize(size_t v_n_56_){
_start:
{
uint64_t v___x_57_; uint64_t v___x_58_; size_t v___x_59_; 
v___x_57_ = lean_usize_to_uint64(v_n_56_);
v___x_58_ = lean_uint64_log2(v___x_57_);
v___x_59_ = lean_uint64_to_usize(v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_log2USize___boxed(lean_object* v_n_60_){
_start:
{
size_t v_n_boxed_61_; size_t v_res_62_; lean_object* v_r_63_; 
v_n_boxed_61_ = lean_unbox_usize(v_n_60_);
lean_dec(v_n_60_);
v_res_62_ = l_Lean_Runtime_log2USize(v_n_boxed_61_);
v_r_63_ = lean_box_usize(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_trailingZerosUSize(size_t v_n_64_){
_start:
{
size_t v___x_65_; size_t v___x_66_; size_t v___x_67_; size_t v___x_68_; 
v___x_65_ = ((size_t)0ULL);
v___x_66_ = lean_usize_sub(v___x_65_, v_n_64_);
v___x_67_ = lean_usize_land(v_n_64_, v___x_66_);
v___x_68_ = l_Lean_Runtime_log2USize(v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_trailingZerosUSize___boxed(lean_object* v_n_69_){
_start:
{
size_t v_n_boxed_70_; size_t v_res_71_; lean_object* v_r_72_; 
v_n_boxed_70_ = lean_unbox_usize(v_n_69_);
lean_dec(v_n_69_);
v_res_71_ = l_Lean_Runtime_trailingZerosUSize(v_n_boxed_70_);
v_r_72_ = lean_box_usize(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_scanDigits(lean_object* v_s_73_, uint8_t v_strict_74_, lean_object* v_stop_75_, lean_object* v_i_76_, uint8_t v_prev_77_, lean_object* v_cnt_78_, uint64_t v_v_79_){
_start:
{
uint8_t v___y_81_; uint8_t v___y_90_; uint8_t v___x_92_; 
v___x_92_ = lean_nat_dec_lt(v_i_76_, v_stop_75_);
if (v___x_92_ == 0)
{
lean_dec(v_i_76_);
v___y_90_ = v___x_92_;
goto v___jp_89_;
}
else
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = lean_string_utf8_byte_size(v_s_73_);
v___x_94_ = lean_nat_dec_lt(v_i_76_, v___x_93_);
if (v___x_94_ == 0)
{
lean_dec(v_i_76_);
v___y_90_ = v___x_94_;
goto v___jp_89_;
}
else
{
uint8_t v_c_95_; uint8_t v___y_97_; uint8_t v___x_102_; uint8_t v___x_103_; 
lean_inc(v_i_76_);
v_c_95_ = lean_string_get_byte_fast(v_s_73_, v_i_76_);
v___x_102_ = 48;
v___x_103_ = lean_uint8_dec_le(v___x_102_, v_c_95_);
if (v___x_103_ == 0)
{
v___y_97_ = v___x_103_;
goto v___jp_96_;
}
else
{
uint8_t v___x_104_; uint8_t v___x_105_; 
v___x_104_ = 57;
v___x_105_ = lean_uint8_dec_le(v_c_95_, v___x_104_);
if (v___x_105_ == 0)
{
v___y_97_ = v___x_105_;
goto v___jp_96_;
}
else
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; uint64_t v___x_109_; uint64_t v___x_110_; uint8_t v___x_111_; uint64_t v___x_112_; uint64_t v___x_113_; 
v___x_106_ = lean_unsigned_to_nat(1u);
v___x_107_ = lean_nat_add(v_i_76_, v___x_106_);
lean_dec(v_i_76_);
v___x_108_ = lean_nat_add(v_cnt_78_, v___x_106_);
lean_dec(v_cnt_78_);
v___x_109_ = 10ULL;
v___x_110_ = lean_uint64_mul(v_v_79_, v___x_109_);
v___x_111_ = lean_uint8_sub(v_c_95_, v___x_102_);
v___x_112_ = lean_uint8_to_uint64(v___x_111_);
v___x_113_ = lean_uint64_add(v___x_110_, v___x_112_);
v_i_76_ = v___x_107_;
v_prev_77_ = v___x_94_;
v_cnt_78_ = v___x_108_;
v_v_79_ = v___x_113_;
goto _start;
}
}
v___jp_96_:
{
uint8_t v___x_98_; uint8_t v___x_99_; 
v___x_98_ = 95;
v___x_99_ = lean_uint8_dec_eq(v_c_95_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
lean_dec(v_cnt_78_);
lean_dec(v_i_76_);
v___x_100_ = lean_box(0);
return v___x_100_;
}
else
{
if (v_prev_77_ == 0)
{
if (v_strict_74_ == 0)
{
v___y_81_ = v___y_97_;
goto v___jp_80_;
}
else
{
if (v___y_97_ == 0)
{
lean_object* v___x_101_; 
lean_dec(v_cnt_78_);
lean_dec(v_i_76_);
v___x_101_ = lean_box(0);
return v___x_101_;
}
else
{
v___y_81_ = v___y_97_;
goto v___jp_80_;
}
}
}
else
{
v___y_81_ = v___y_97_;
goto v___jp_80_;
}
}
}
}
}
v___jp_80_:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_unsigned_to_nat(1u);
v___x_83_ = lean_nat_add(v_i_76_, v___x_82_);
lean_dec(v_i_76_);
v_i_76_ = v___x_83_;
v_prev_77_ = v___y_81_;
goto _start;
}
v___jp_85_:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_box_uint64(v_v_79_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v_cnt_78_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
return v___x_88_;
}
v___jp_89_:
{
if (v_prev_77_ == 0)
{
if (v_strict_74_ == 0)
{
goto v___jp_85_;
}
else
{
if (v___y_90_ == 0)
{
lean_object* v___x_91_; 
lean_dec(v_cnt_78_);
v___x_91_ = lean_box(0);
return v___x_91_;
}
else
{
goto v___jp_85_;
}
}
}
else
{
goto v___jp_85_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_scanDigits___boxed(lean_object* v_s_115_, lean_object* v_strict_116_, lean_object* v_stop_117_, lean_object* v_i_118_, lean_object* v_prev_119_, lean_object* v_cnt_120_, lean_object* v_v_121_){
_start:
{
uint8_t v_strict_boxed_122_; uint8_t v_prev_boxed_123_; uint64_t v_v_boxed_124_; lean_object* v_res_125_; 
v_strict_boxed_122_ = lean_unbox(v_strict_116_);
v_prev_boxed_123_ = lean_unbox(v_prev_119_);
v_v_boxed_124_ = lean_unbox_uint64(v_v_121_);
lean_dec_ref(v_v_121_);
v_res_125_ = l_Lean_Runtime_scanDigits(v_s_115_, v_strict_boxed_122_, v_stop_117_, v_i_118_, v_prev_boxed_123_, v_cnt_120_, v_v_boxed_124_);
lean_dec(v_stop_117_);
lean_dec_ref(v_s_115_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_collectDigits(lean_object* v_s_126_, lean_object* v_stop_127_, lean_object* v_i_128_, lean_object* v_acc_129_){
_start:
{
uint8_t v___x_130_; 
v___x_130_ = lean_nat_dec_lt(v_i_128_, v_stop_127_);
if (v___x_130_ == 0)
{
lean_dec(v_i_128_);
return v_acc_129_;
}
else
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = lean_string_utf8_byte_size(v_s_126_);
v___x_132_ = lean_nat_dec_lt(v_i_128_, v___x_131_);
if (v___x_132_ == 0)
{
lean_dec(v_i_128_);
return v_acc_129_;
}
else
{
uint8_t v_c_133_; lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v___x_136_; uint8_t v___x_137_; 
lean_inc(v_i_128_);
v_c_133_ = lean_string_get_byte_fast(v_s_126_, v_i_128_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = lean_nat_add(v_i_128_, v___x_134_);
lean_dec(v_i_128_);
v___x_136_ = 95;
v___x_137_ = lean_uint8_dec_eq(v_c_133_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
v___x_138_ = lean_byte_array_push(v_acc_129_, v_c_133_);
v_i_128_ = v___x_135_;
v_acc_129_ = v___x_138_;
goto _start;
}
else
{
v_i_128_ = v___x_135_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_collectDigits___boxed(lean_object* v_s_141_, lean_object* v_stop_142_, lean_object* v_i_143_, lean_object* v_acc_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_Runtime_collectDigits(v_s_141_, v_stop_142_, v_i_143_, v_acc_144_);
lean_dec(v_stop_142_);
lean_dec_ref(v_s_141_);
return v_res_145_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_scalarToInt64(lean_object* v_R_146_, lean_object* v_n_147_){
_start:
{
lean_object* v_unboxInt_148_; lean_object* v___x_149_; size_t v___x_150_; uint32_t v_v_151_; lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v_unboxInt_148_ = lean_ctor_get(v_R_146_, 6);
lean_inc_ref(v_unboxInt_148_);
lean_dec_ref(v_R_146_);
v___x_149_ = lean_apply_1(v_unboxInt_148_, v_n_147_);
v___x_150_ = lean_unbox_usize(v___x_149_);
lean_dec(v___x_149_);
v_v_151_ = lean_usize_to_uint32(v___x_150_);
v___x_152_ = l_System_Platform_numBits;
v___x_153_ = lean_unsigned_to_nat(64u);
v___x_154_ = lean_nat_dec_eq(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
uint32_t v___x_155_; uint32_t v___x_156_; uint32_t v___x_157_; uint8_t v___x_158_; 
v___x_155_ = 1073741824;
v___x_156_ = lean_uint32_land(v_v_151_, v___x_155_);
v___x_157_ = 0;
v___x_158_ = lean_uint32_dec_eq(v___x_156_, v___x_157_);
if (v___x_158_ == 0)
{
uint32_t v___x_159_; uint32_t v___x_160_; uint64_t v___x_161_; 
v___x_159_ = 2147483648;
v___x_160_ = lean_uint32_lor(v_v_151_, v___x_159_);
v___x_161_ = lean_int32_to_int64(v___x_160_);
return v___x_161_;
}
else
{
uint64_t v___x_162_; 
v___x_162_ = lean_int32_to_int64(v_v_151_);
return v___x_162_;
}
}
else
{
uint64_t v___x_163_; 
v___x_163_ = lean_int32_to_int64(v_v_151_);
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_scalarToInt64___boxed(lean_object* v_R_164_, lean_object* v_n_165_){
_start:
{
uint64_t v_res_166_; lean_object* v_r_167_; 
v_res_166_ = l_Lean_Runtime_NumRepr_scalarToInt64(v_R_164_, v_n_165_);
v_r_167_ = lean_box_uint64(v_res_166_);
return v_r_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_toBigNat(lean_object* v_R_168_, lean_object* v_n_169_){
_start:
{
lean_object* v_isScalar_170_; lean_object* v_unbox_171_; lean_object* v_toBig_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v_isScalar_170_ = lean_ctor_get(v_R_168_, 0);
lean_inc_ref(v_isScalar_170_);
v_unbox_171_ = lean_ctor_get(v_R_168_, 1);
lean_inc_ref(v_unbox_171_);
v_toBig_172_ = lean_ctor_get(v_R_168_, 3);
lean_inc_ref(v_toBig_172_);
lean_dec_ref(v_R_168_);
lean_inc(v_n_169_);
v___x_173_ = lean_apply_1(v_isScalar_170_, v_n_169_);
v___x_174_ = lean_unbox(v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
lean_dec_ref(v_unbox_171_);
v___x_175_ = lean_apply_1(v_toBig_172_, v_n_169_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; size_t v___x_177_; uint64_t v___x_178_; lean_object* v___x_179_; 
lean_dec_ref(v_toBig_172_);
v___x_176_ = lean_apply_1(v_unbox_171_, v_n_169_);
v___x_177_ = lean_unbox_usize(v___x_176_);
lean_dec(v___x_176_);
v___x_178_ = lean_usize_to_uint64(v___x_177_);
v___x_179_ = l_Lean_Runtime_Big_ofUInt64(v___x_178_);
return v___x_179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofBigNat(lean_object* v_R_180_, lean_object* v_m_181_){
_start:
{
size_t v___x_182_; size_t v___x_183_; size_t v___x_184_; size_t v___x_185_; uint8_t v___x_186_; 
v___x_182_ = lean_sarray_size(v_m_181_);
v___x_183_ = ((size_t)3ULL);
v___x_184_ = lean_usize_shift_right(v___x_182_, v___x_183_);
v___x_185_ = ((size_t)1ULL);
v___x_186_ = lean_usize_dec_le(v___x_184_, v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v_ofBig_187_; lean_object* v___x_188_; 
v_ofBig_187_ = lean_ctor_get(v_R_180_, 4);
lean_inc_ref(v_ofBig_187_);
lean_dec_ref(v_R_180_);
v___x_188_ = lean_apply_1(v_ofBig_187_, v_m_181_);
return v___x_188_;
}
else
{
uint64_t v_v_189_; size_t v___x_190_; size_t v___x_191_; uint64_t v___x_192_; uint8_t v___x_193_; 
v_v_189_ = l_Lean_Runtime_Big_low64(v_m_181_);
v___x_190_ = ((size_t)18446744073709551615ULL);
v___x_191_ = lean_usize_shift_right(v___x_190_, v___x_185_);
v___x_192_ = lean_usize_to_uint64(v___x_191_);
v___x_193_ = lean_uint64_dec_le(v_v_189_, v___x_192_);
if (v___x_193_ == 0)
{
lean_object* v_ofBig_194_; lean_object* v___x_195_; 
v_ofBig_194_ = lean_ctor_get(v_R_180_, 4);
lean_inc_ref(v_ofBig_194_);
lean_dec_ref(v_R_180_);
v___x_195_ = lean_apply_1(v_ofBig_194_, v_m_181_);
return v___x_195_;
}
else
{
lean_object* v_box_196_; size_t v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec_ref(v_m_181_);
v_box_196_ = lean_ctor_get(v_R_180_, 2);
lean_inc_ref(v_box_196_);
lean_dec_ref(v_R_180_);
v___x_197_ = lean_uint64_to_usize(v_v_189_);
v___x_198_ = lean_box_usize(v___x_197_);
v___x_199_ = lean_apply_1(v_box_196_, v___x_198_);
return v___x_199_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_toBigInt(lean_object* v_R_200_, lean_object* v_i_201_){
_start:
{
lean_object* v_isScalarInt_202_; lean_object* v_unboxInt_203_; lean_object* v_intToBig_204_; lean_object* v___x_205_; uint32_t v___y_207_; uint8_t v___x_219_; 
v_isScalarInt_202_ = lean_ctor_get(v_R_200_, 5);
lean_inc_ref(v_isScalarInt_202_);
v_unboxInt_203_ = lean_ctor_get(v_R_200_, 6);
lean_inc_ref(v_unboxInt_203_);
v_intToBig_204_ = lean_ctor_get(v_R_200_, 8);
lean_inc_ref(v_intToBig_204_);
lean_dec_ref(v_R_200_);
lean_inc(v_i_201_);
v___x_205_ = lean_apply_1(v_isScalarInt_202_, v_i_201_);
v___x_219_ = lean_unbox(v___x_205_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; size_t v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; 
lean_dec_ref(v_unboxInt_203_);
v___x_220_ = lean_apply_1(v_intToBig_204_, v_i_201_);
v___x_221_ = lean_sarray_size(v___x_220_);
v___x_222_ = ((size_t)7ULL);
v___x_223_ = lean_usize_land(v___x_221_, v___x_222_);
v___x_224_ = ((size_t)1ULL);
v___x_225_ = lean_usize_dec_eq(v___x_223_, v___x_224_);
v___x_226_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_226_, 0, v___x_220_);
lean_ctor_set_uint8(v___x_226_, sizeof(void*)*1, v___x_225_);
return v___x_226_;
}
else
{
lean_object* v___x_227_; size_t v___x_228_; uint32_t v_v_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
lean_dec_ref(v_intToBig_204_);
v___x_227_ = lean_apply_1(v_unboxInt_203_, v_i_201_);
v___x_228_ = lean_unbox_usize(v___x_227_);
lean_dec(v___x_227_);
v_v_229_ = lean_usize_to_uint32(v___x_228_);
v___x_230_ = l_System_Platform_numBits;
v___x_231_ = lean_unsigned_to_nat(64u);
v___x_232_ = lean_nat_dec_eq(v___x_230_, v___x_231_);
if (v___x_232_ == 0)
{
uint32_t v___x_233_; uint32_t v___x_234_; uint32_t v___x_235_; uint8_t v___x_236_; 
v___x_233_ = 1073741824;
v___x_234_ = lean_uint32_land(v_v_229_, v___x_233_);
v___x_235_ = 0;
v___x_236_ = lean_uint32_dec_eq(v___x_234_, v___x_235_);
if (v___x_236_ == 0)
{
uint32_t v___x_237_; uint32_t v___x_238_; 
v___x_237_ = 2147483648;
v___x_238_ = lean_uint32_lor(v_v_229_, v___x_237_);
v___y_207_ = v___x_238_;
goto v___jp_206_;
}
else
{
v___y_207_ = v_v_229_;
goto v___jp_206_;
}
}
else
{
v___y_207_ = v_v_229_;
goto v___jp_206_;
}
}
v___jp_206_:
{
uint64_t v___x_208_; lean_object* v___x_209_; uint64_t v___x_210_; uint8_t v___x_211_; 
v___x_208_ = lean_int32_to_int64(v___y_207_);
v___x_209_ = lean_unsigned_to_nat(0u);
v___x_210_ = lean_int64_of_nat(v___x_209_);
v___x_211_ = lean_int64_dec_lt(v___x_208_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = l_Lean_Runtime_Big_ofUInt64(v___x_208_);
v___x_213_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set_uint8(v___x_213_, sizeof(void*)*1, v___x_211_);
return v___x_213_;
}
else
{
uint64_t v___x_214_; uint64_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_214_ = 0ULL;
v___x_215_ = lean_uint64_sub(v___x_214_, v___x_208_);
v___x_216_ = l_Lean_Runtime_Big_ofUInt64(v___x_215_);
v___x_217_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_217_, 0, v___x_216_);
v___x_218_ = lean_unbox(v___x_205_);
lean_ctor_set_uint8(v___x_217_, sizeof(void*)*1, v___x_218_);
return v___x_217_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag(lean_object* v_R_239_, uint8_t v_neg_240_, lean_object* v_m_241_){
_start:
{
lean_object* v___y_243_; size_t v___x_250_; size_t v___x_251_; size_t v_n_252_; size_t v___x_261_; uint8_t v___x_262_; 
v___x_250_ = lean_sarray_size(v_m_241_);
v___x_251_ = ((size_t)3ULL);
v_n_252_ = lean_usize_shift_right(v___x_250_, v___x_251_);
v___x_261_ = ((size_t)1ULL);
v___x_262_ = lean_usize_dec_le(v_n_252_, v___x_261_);
if (v___x_262_ == 0)
{
goto v___jp_253_;
}
else
{
uint64_t v_v_263_; uint8_t v___y_265_; uint64_t v___y_275_; uint64_t v___y_278_; 
v_v_263_ = l_Lean_Runtime_Big_low64(v_m_241_);
if (v_neg_240_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_280_ = l_System_Platform_numBits;
v___x_281_ = lean_unsigned_to_nat(64u);
v___x_282_ = lean_nat_dec_eq(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
uint64_t v___x_283_; 
v___x_283_ = 1073741824ULL;
v___y_278_ = v___x_283_;
goto v___jp_277_;
}
else
{
uint64_t v___x_284_; 
v___x_284_ = 2147483648ULL;
v___y_278_ = v___x_284_;
goto v___jp_277_;
}
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = l_System_Platform_numBits;
v___x_286_ = lean_unsigned_to_nat(64u);
v___x_287_ = lean_nat_dec_eq(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
uint64_t v___x_288_; 
v___x_288_ = 1073741824ULL;
v___y_275_ = v___x_288_;
goto v___jp_274_;
}
else
{
uint64_t v___x_289_; 
v___x_289_ = 2147483648ULL;
v___y_275_ = v___x_289_;
goto v___jp_274_;
}
}
v___jp_264_:
{
if (v___y_265_ == 0)
{
goto v___jp_253_;
}
else
{
lean_dec_ref(v_m_241_);
if (v_neg_240_ == 0)
{
lean_object* v_ofSmallInt64_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v_ofSmallInt64_266_ = lean_ctor_get(v_R_239_, 7);
lean_inc_ref(v_ofSmallInt64_266_);
lean_dec_ref(v_R_239_);
v___x_267_ = lean_box_uint64(v_v_263_);
v___x_268_ = lean_apply_1(v_ofSmallInt64_266_, v___x_267_);
return v___x_268_;
}
else
{
lean_object* v_ofSmallInt64_269_; uint64_t v___x_270_; uint64_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v_ofSmallInt64_269_ = lean_ctor_get(v_R_239_, 7);
lean_inc_ref(v_ofSmallInt64_269_);
lean_dec_ref(v_R_239_);
v___x_270_ = 0ULL;
v___x_271_ = lean_uint64_sub(v___x_270_, v_v_263_);
v___x_272_ = lean_box_uint64(v___x_271_);
v___x_273_ = lean_apply_1(v_ofSmallInt64_269_, v___x_272_);
return v___x_273_;
}
}
}
v___jp_274_:
{
uint8_t v___x_276_; 
v___x_276_ = lean_uint64_dec_le(v_v_263_, v___y_275_);
v___y_265_ = v___x_276_;
goto v___jp_264_;
}
v___jp_277_:
{
uint8_t v___x_279_; 
v___x_279_ = lean_uint64_dec_lt(v_v_263_, v___y_278_);
v___y_265_ = v___x_279_;
goto v___jp_264_;
}
}
v___jp_242_:
{
if (v_neg_240_ == 0)
{
lean_object* v_ofIntBytes_244_; lean_object* v___x_245_; 
v_ofIntBytes_244_ = lean_ctor_get(v_R_239_, 9);
lean_inc_ref(v_ofIntBytes_244_);
lean_dec_ref(v_R_239_);
v___x_245_ = lean_apply_1(v_ofIntBytes_244_, v___y_243_);
return v___x_245_;
}
else
{
lean_object* v_ofIntBytes_246_; uint8_t v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v_ofIntBytes_246_ = lean_ctor_get(v_R_239_, 9);
lean_inc_ref(v_ofIntBytes_246_);
lean_dec_ref(v_R_239_);
v___x_247_ = 1;
v___x_248_ = lean_byte_array_push(v___y_243_, v___x_247_);
v___x_249_ = lean_apply_1(v_ofIntBytes_246_, v___x_248_);
return v___x_249_;
}
}
v___jp_253_:
{
size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; uint8_t v___x_257_; 
v___x_254_ = ((size_t)7ULL);
v___x_255_ = lean_usize_land(v___x_250_, v___x_254_);
v___x_256_ = ((size_t)0ULL);
v___x_257_ = lean_usize_dec_eq(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
size_t v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_usize_shift_left(v_n_252_, v___x_251_);
v___x_259_ = lean_usize_to_nat(v___x_258_);
v___x_260_ = lean_byte_array_shrink(v_m_241_, v___x_259_);
lean_dec(v___x_259_);
v___y_243_ = v___x_260_;
goto v___jp_242_;
}
else
{
v___y_243_ = v_m_241_;
goto v___jp_242_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___boxed(lean_object* v_R_290_, lean_object* v_neg_291_, lean_object* v_m_292_){
_start:
{
uint8_t v_neg_boxed_293_; lean_object* v_res_294_; 
v_neg_boxed_293_ = lean_unbox(v_neg_291_);
v_res_294_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_290_, v_neg_boxed_293_, v_m_292_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofBigInt(lean_object* v_R_295_, lean_object* v_x_296_){
_start:
{
uint8_t v_isNeg_297_; lean_object* v_mag_298_; lean_object* v___x_299_; 
v_isNeg_297_ = lean_ctor_get_uint8(v_x_296_, sizeof(void*)*1);
v_mag_298_ = lean_ctor_get(v_x_296_, 0);
lean_inc_ref(v_mag_298_);
lean_dec_ref(v_x_296_);
v___x_299_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_295_, v_isNeg_297_, v_mag_298_);
return v___x_299_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_isZero(lean_object* v_R_300_, lean_object* v_n_301_){
_start:
{
lean_object* v_isScalar_302_; lean_object* v_unbox_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v_isScalar_302_ = lean_ctor_get(v_R_300_, 0);
lean_inc_ref(v_isScalar_302_);
v_unbox_303_ = lean_ctor_get(v_R_300_, 1);
lean_inc_ref(v_unbox_303_);
lean_dec_ref(v_R_300_);
lean_inc(v_n_301_);
v___x_304_ = lean_apply_1(v_isScalar_302_, v_n_301_);
v___x_305_ = lean_unbox(v___x_304_);
if (v___x_305_ == 0)
{
uint8_t v___x_306_; 
lean_dec_ref(v_unbox_303_);
lean_dec(v_n_301_);
v___x_306_ = lean_unbox(v___x_304_);
return v___x_306_;
}
else
{
lean_object* v___x_307_; size_t v___x_308_; size_t v___x_309_; uint8_t v___x_310_; 
v___x_307_ = lean_apply_1(v_unbox_303_, v_n_301_);
v___x_308_ = ((size_t)0ULL);
v___x_309_ = lean_unbox_usize(v___x_307_);
lean_dec(v___x_307_);
v___x_310_ = lean_usize_dec_eq(v___x_309_, v___x_308_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_isZero___boxed(lean_object* v_R_311_, lean_object* v_n_312_){
_start:
{
uint8_t v_res_313_; lean_object* v_r_314_; 
v_res_313_ = l_Lean_Runtime_NumRepr_isZero(v_R_311_, v_n_312_);
v_r_314_ = lean_box(v_res_313_);
return v_r_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToNat(lean_object* v_R_315_, size_t v_n_316_){
_start:
{
size_t v___x_317_; size_t v___x_318_; size_t v___x_319_; uint8_t v___x_320_; 
v___x_317_ = ((size_t)1ULL);
v___x_318_ = ((size_t)18446744073709551615ULL);
v___x_319_ = lean_usize_shift_right(v___x_318_, v___x_317_);
v___x_320_ = lean_usize_dec_le(v_n_316_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v_ofBig_321_; uint64_t v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v_ofBig_321_ = lean_ctor_get(v_R_315_, 4);
lean_inc_ref(v_ofBig_321_);
lean_dec_ref(v_R_315_);
v___x_322_ = lean_usize_to_uint64(v_n_316_);
v___x_323_ = l_Lean_Runtime_Big_ofUInt64(v___x_322_);
v___x_324_ = lean_apply_1(v_ofBig_321_, v___x_323_);
return v___x_324_;
}
else
{
lean_object* v_box_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_box_325_ = lean_ctor_get(v_R_315_, 2);
lean_inc_ref(v_box_325_);
lean_dec_ref(v_R_315_);
v___x_326_ = lean_box_usize(v_n_316_);
v___x_327_ = lean_apply_1(v_box_325_, v___x_326_);
return v___x_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToNat___boxed(lean_object* v_R_328_, lean_object* v_n_329_){
_start:
{
size_t v_n_boxed_330_; lean_object* v_res_331_; 
v_n_boxed_330_ = lean_unbox_usize(v_n_329_);
lean_dec(v_n_329_);
v_res_331_ = l_Lean_Runtime_NumRepr_usizeToNat(v_R_328_, v_n_boxed_330_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64ToNat(lean_object* v_R_332_, uint64_t v_n_333_){
_start:
{
size_t v___x_334_; size_t v___x_335_; size_t v___x_336_; uint64_t v___x_337_; uint8_t v___x_338_; 
v___x_334_ = ((size_t)1ULL);
v___x_335_ = ((size_t)18446744073709551615ULL);
v___x_336_ = lean_usize_shift_right(v___x_335_, v___x_334_);
v___x_337_ = lean_usize_to_uint64(v___x_336_);
v___x_338_ = lean_uint64_dec_le(v_n_333_, v___x_337_);
if (v___x_338_ == 0)
{
lean_object* v_ofBig_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_ofBig_339_ = lean_ctor_get(v_R_332_, 4);
lean_inc_ref(v_ofBig_339_);
lean_dec_ref(v_R_332_);
v___x_340_ = l_Lean_Runtime_Big_ofUInt64(v_n_333_);
v___x_341_ = lean_apply_1(v_ofBig_339_, v___x_340_);
return v___x_341_;
}
else
{
lean_object* v_box_342_; size_t v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v_box_342_ = lean_ctor_get(v_R_332_, 2);
lean_inc_ref(v_box_342_);
lean_dec_ref(v_R_332_);
v___x_343_ = lean_uint64_to_usize(v_n_333_);
v___x_344_ = lean_box_usize(v___x_343_);
v___x_345_ = lean_apply_1(v_box_342_, v___x_344_);
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64ToNat___boxed(lean_object* v_R_346_, lean_object* v_n_347_){
_start:
{
uint64_t v_n_boxed_348_; lean_object* v_res_349_; 
v_n_boxed_348_ = lean_unbox_uint64(v_n_347_);
lean_dec_ref(v_n_347_);
v_res_349_ = l_Lean_Runtime_NumRepr_uint64ToNat(v_R_346_, v_n_boxed_348_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOfDecimal(lean_object* v_R_350_, lean_object* v_s_351_){
_start:
{
lean_object* v_b_356_; lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; 
v_b_356_ = lean_string_to_utf8(v_s_351_);
v___x_357_ = lean_unsigned_to_nat(0u);
v___x_358_ = lean_byte_array_size(v_b_356_);
v___x_359_ = lean_nat_dec_lt(v___x_357_, v___x_358_);
if (v___x_359_ == 0)
{
lean_dec_ref(v_b_356_);
goto v___jp_352_;
}
else
{
uint8_t v___x_360_; 
v___x_360_ = l_Lean_Runtime_digitsFrom(v_b_356_, v___x_357_);
if (v___x_360_ == 0)
{
lean_dec_ref(v_b_356_);
goto v___jp_352_;
}
else
{
lean_object* v___x_361_; size_t v___x_362_; size_t v___x_363_; size_t v___x_364_; size_t v___x_365_; uint8_t v___x_366_; 
v___x_361_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_356_, v___x_357_, v___x_358_);
lean_dec_ref(v_b_356_);
v___x_362_ = lean_sarray_size(v___x_361_);
v___x_363_ = ((size_t)3ULL);
v___x_364_ = lean_usize_shift_right(v___x_362_, v___x_363_);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_dec_le(v___x_364_, v___x_365_);
if (v___x_366_ == 0)
{
lean_object* v_ofBig_367_; lean_object* v___x_368_; 
v_ofBig_367_ = lean_ctor_get(v_R_350_, 4);
lean_inc_ref(v_ofBig_367_);
lean_dec_ref(v_R_350_);
v___x_368_ = lean_apply_1(v_ofBig_367_, v___x_361_);
return v___x_368_;
}
else
{
uint64_t v_v_369_; size_t v___x_370_; size_t v___x_371_; uint64_t v___x_372_; uint8_t v___x_373_; 
v_v_369_ = l_Lean_Runtime_Big_low64(v___x_361_);
v___x_370_ = ((size_t)18446744073709551615ULL);
v___x_371_ = lean_usize_shift_right(v___x_370_, v___x_365_);
v___x_372_ = lean_usize_to_uint64(v___x_371_);
v___x_373_ = lean_uint64_dec_le(v_v_369_, v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v_ofBig_374_; lean_object* v___x_375_; 
v_ofBig_374_ = lean_ctor_get(v_R_350_, 4);
lean_inc_ref(v_ofBig_374_);
lean_dec_ref(v_R_350_);
v___x_375_ = lean_apply_1(v_ofBig_374_, v___x_361_);
return v___x_375_;
}
else
{
lean_object* v_box_376_; size_t v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
lean_dec_ref(v___x_361_);
v_box_376_ = lean_ctor_get(v_R_350_, 2);
lean_inc_ref(v_box_376_);
lean_dec_ref(v_R_350_);
v___x_377_ = lean_uint64_to_usize(v_v_369_);
v___x_378_ = lean_box_usize(v___x_377_);
v___x_379_ = lean_apply_1(v_box_376_, v___x_378_);
return v___x_379_;
}
}
}
}
v___jp_352_:
{
lean_object* v_invalidNumeral_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_invalidNumeral_353_ = lean_ctor_get(v_R_350_, 11);
lean_inc_ref(v_invalidNumeral_353_);
lean_dec_ref(v_R_350_);
v___x_354_ = lean_box(0);
v___x_355_ = lean_apply_1(v_invalidNumeral_353_, v___x_354_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intOfDecimal(lean_object* v_R_380_, lean_object* v_s_381_){
_start:
{
lean_object* v_b_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___y_391_; lean_object* v___y_392_; uint8_t v___x_398_; 
v_b_387_ = lean_string_to_utf8(v_s_381_);
v___x_388_ = lean_unsigned_to_nat(0u);
v___x_389_ = lean_byte_array_size(v_b_387_);
v___x_398_ = lean_nat_dec_lt(v___x_388_, v___x_389_);
if (v___x_398_ == 0)
{
v___y_391_ = v___x_398_;
v___y_392_ = v___x_388_;
goto v___jp_390_;
}
else
{
uint8_t v___x_399_; uint8_t v___x_400_; uint8_t v___x_401_; 
v___x_399_ = lean_byte_array_fget(v_b_387_, v___x_388_);
v___x_400_ = 45;
v___x_401_ = lean_uint8_dec_eq(v___x_399_, v___x_400_);
if (v___x_401_ == 0)
{
v___y_391_ = v___x_401_;
v___y_392_ = v___x_388_;
goto v___jp_390_;
}
else
{
lean_object* v___x_402_; 
v___x_402_ = lean_unsigned_to_nat(1u);
v___y_391_ = v___x_401_;
v___y_392_ = v___x_402_;
goto v___jp_390_;
}
}
v___jp_382_:
{
lean_object* v_invalidNumeral_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
v_invalidNumeral_383_ = lean_ctor_get(v_R_380_, 11);
lean_inc_ref(v_invalidNumeral_383_);
lean_dec_ref(v_R_380_);
v___x_384_ = lean_box(0);
v___x_385_ = lean_apply_1(v_invalidNumeral_383_, v___x_384_);
v___x_386_ = lean_nat_to_int(v___x_385_);
return v___x_386_;
}
v___jp_390_:
{
uint8_t v___x_393_; 
v___x_393_ = lean_nat_dec_lt(v___y_392_, v___x_389_);
if (v___x_393_ == 0)
{
lean_dec(v___y_392_);
lean_dec_ref(v_b_387_);
goto v___jp_382_;
}
else
{
uint8_t v___x_394_; 
lean_inc(v___y_392_);
v___x_394_ = l_Lean_Runtime_digitsFrom(v_b_387_, v___y_392_);
if (v___x_394_ == 0)
{
lean_dec(v___y_392_);
lean_dec_ref(v_b_387_);
goto v___jp_382_;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_395_ = lean_nat_sub(v___x_389_, v___y_392_);
v___x_396_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_387_, v___y_392_, v___x_395_);
lean_dec(v___x_395_);
lean_dec_ref(v_b_387_);
v___x_397_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_380_, v___y_391_, v___x_396_);
return v___x_397_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natToDecimal(lean_object* v_R_403_, lean_object* v_n_404_){
_start:
{
lean_object* v_isScalar_405_; lean_object* v_unbox_406_; lean_object* v_toBig_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v_isScalar_405_ = lean_ctor_get(v_R_403_, 0);
lean_inc_ref(v_isScalar_405_);
v_unbox_406_ = lean_ctor_get(v_R_403_, 1);
lean_inc_ref(v_unbox_406_);
v_toBig_407_ = lean_ctor_get(v_R_403_, 3);
lean_inc_ref(v_toBig_407_);
lean_dec_ref(v_R_403_);
lean_inc(v_n_404_);
v___x_408_ = lean_apply_1(v_isScalar_405_, v_n_404_);
v___x_409_ = lean_unbox(v___x_408_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; 
lean_dec_ref(v_unbox_406_);
v___x_410_ = lean_apply_1(v_toBig_407_, v_n_404_);
v___x_411_ = l_Lean_Runtime_Big_toDecimal(v___x_410_);
return v___x_411_;
}
else
{
lean_object* v___x_412_; size_t v___x_413_; uint64_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
lean_dec_ref(v_toBig_407_);
v___x_412_ = lean_apply_1(v_unbox_406_, v_n_404_);
v___x_413_ = lean_unbox_usize(v___x_412_);
lean_dec(v___x_412_);
v___x_414_ = lean_usize_to_uint64(v___x_413_);
v___x_415_ = l_Lean_Runtime_Big_ofUInt64(v___x_414_);
v___x_416_ = l_Lean_Runtime_Big_toDecimal(v___x_415_);
return v___x_416_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToInt(lean_object* v_R_417_, size_t v_n_418_){
_start:
{
uint8_t v___x_419_; uint64_t v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_419_ = 0;
v___x_420_ = lean_usize_to_uint64(v_n_418_);
v___x_421_ = l_Lean_Runtime_Big_ofUInt64(v___x_420_);
v___x_422_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_417_, v___x_419_, v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeToInt___boxed(lean_object* v_R_423_, lean_object* v_n_424_){
_start:
{
size_t v_n_boxed_425_; lean_object* v_res_426_; 
v_n_boxed_425_ = lean_unbox_usize(v_n_424_);
lean_dec(v_n_424_);
v_res_426_ = l_Lean_Runtime_NumRepr_usizeToInt(v_R_423_, v_n_boxed_425_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64ToInt(lean_object* v_R_427_, uint64_t v_n_428_){
_start:
{
lean_object* v___x_429_; uint64_t v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_int64_of_nat(v___x_429_);
v___x_431_ = lean_int64_dec_lt(v_n_428_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = l_Lean_Runtime_Big_ofUInt64(v_n_428_);
v___x_433_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_427_, v___x_431_, v___x_432_);
return v___x_433_;
}
else
{
uint64_t v___x_434_; uint64_t v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_434_ = 0ULL;
v___x_435_ = lean_uint64_sub(v___x_434_, v_n_428_);
v___x_436_ = l_Lean_Runtime_Big_ofUInt64(v___x_435_);
v___x_437_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_427_, v___x_431_, v___x_436_);
return v___x_437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64ToInt___boxed(lean_object* v_R_438_, lean_object* v_n_439_){
_start:
{
uint64_t v_n_boxed_440_; lean_object* v_res_441_; 
v_n_boxed_440_ = lean_unbox_uint64(v_n_439_);
lean_dec_ref(v_n_439_);
v_res_441_ = l_Lean_Runtime_NumRepr_int64ToInt(v_R_438_, v_n_boxed_440_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_digitsToNat(lean_object* v_R_442_, lean_object* v_s_443_, uint8_t v_strict_444_, lean_object* v_start_445_, lean_object* v_stop_446_){
_start:
{
uint8_t v___x_447_; lean_object* v___x_448_; uint64_t v___x_449_; lean_object* v___x_450_; 
v___x_447_ = 0;
v___x_448_ = lean_unsigned_to_nat(0u);
v___x_449_ = 0ULL;
lean_inc(v_start_445_);
v___x_450_ = l_Lean_Runtime_scanDigits(v_s_443_, v_strict_444_, v_stop_446_, v_start_445_, v___x_447_, v___x_448_, v___x_449_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_object* v___x_451_; 
lean_dec(v_start_445_);
lean_dec_ref(v_R_442_);
v___x_451_ = lean_box(0);
return v___x_451_;
}
else
{
lean_object* v_val_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_512_; 
v_val_452_ = lean_ctor_get(v___x_450_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_512_ == 0)
{
v___x_454_ = v___x_450_;
v_isShared_455_ = v_isSharedCheck_512_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_val_452_);
lean_dec(v___x_450_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_512_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v_fst_456_; lean_object* v_snd_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v_fst_456_ = lean_ctor_get(v_val_452_, 0);
lean_inc(v_fst_456_);
v_snd_457_ = lean_ctor_get(v_val_452_, 1);
lean_inc(v_snd_457_);
lean_dec(v_val_452_);
v___x_458_ = lean_unsigned_to_nat(19u);
v___x_459_ = lean_nat_dec_le(v_fst_456_, v___x_458_);
if (v___x_459_ == 0)
{
lean_object* v___x_460_; lean_object* v_b_461_; lean_object* v___x_462_; lean_object* v___x_463_; size_t v___x_464_; size_t v___x_465_; size_t v___x_466_; size_t v___x_467_; uint8_t v___x_468_; 
lean_dec(v_snd_457_);
v___x_460_ = lean_mk_empty_byte_array(v_fst_456_);
lean_dec(v_fst_456_);
v_b_461_ = l_Lean_Runtime_collectDigits(v_s_443_, v_stop_446_, v_start_445_, v___x_460_);
v___x_462_ = lean_byte_array_size(v_b_461_);
v___x_463_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_461_, v___x_448_, v___x_462_);
lean_dec_ref(v_b_461_);
v___x_464_ = lean_sarray_size(v___x_463_);
v___x_465_ = ((size_t)3ULL);
v___x_466_ = lean_usize_shift_right(v___x_464_, v___x_465_);
v___x_467_ = ((size_t)1ULL);
v___x_468_ = lean_usize_dec_le(v___x_466_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v_ofBig_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
v_ofBig_469_ = lean_ctor_get(v_R_442_, 4);
lean_inc_ref(v_ofBig_469_);
lean_dec_ref(v_R_442_);
v___x_470_ = lean_apply_1(v_ofBig_469_, v___x_463_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_470_);
v___x_472_ = v___x_454_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_470_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
else
{
uint64_t v_v_474_; size_t v___x_475_; size_t v___x_476_; uint64_t v___x_477_; uint8_t v___x_478_; 
v_v_474_ = l_Lean_Runtime_Big_low64(v___x_463_);
v___x_475_ = ((size_t)18446744073709551615ULL);
v___x_476_ = lean_usize_shift_right(v___x_475_, v___x_467_);
v___x_477_ = lean_usize_to_uint64(v___x_476_);
v___x_478_ = lean_uint64_dec_le(v_v_474_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v_ofBig_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
v_ofBig_479_ = lean_ctor_get(v_R_442_, 4);
lean_inc_ref(v_ofBig_479_);
lean_dec_ref(v_R_442_);
v___x_480_ = lean_apply_1(v_ofBig_479_, v___x_463_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_480_);
v___x_482_ = v___x_454_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___x_480_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
else
{
lean_object* v_box_484_; size_t v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
lean_dec_ref(v___x_463_);
v_box_484_ = lean_ctor_get(v_R_442_, 2);
lean_inc_ref(v_box_484_);
lean_dec_ref(v_R_442_);
v___x_485_ = lean_uint64_to_usize(v_v_474_);
v___x_486_ = lean_box_usize(v___x_485_);
v___x_487_ = lean_apply_1(v_box_484_, v___x_486_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_487_);
v___x_489_ = v___x_454_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
else
{
size_t v___x_491_; size_t v___x_492_; size_t v___x_493_; uint64_t v___x_494_; uint64_t v___x_495_; uint8_t v___x_496_; 
lean_dec(v_fst_456_);
lean_dec(v_start_445_);
v___x_491_ = ((size_t)1ULL);
v___x_492_ = ((size_t)18446744073709551615ULL);
v___x_493_ = lean_usize_shift_right(v___x_492_, v___x_491_);
v___x_494_ = lean_usize_to_uint64(v___x_493_);
v___x_495_ = lean_unbox_uint64(v_snd_457_);
v___x_496_ = lean_uint64_dec_le(v___x_495_, v___x_494_);
if (v___x_496_ == 0)
{
lean_object* v_ofBig_497_; uint64_t v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_502_; 
v_ofBig_497_ = lean_ctor_get(v_R_442_, 4);
lean_inc_ref(v_ofBig_497_);
lean_dec_ref(v_R_442_);
v___x_498_ = lean_unbox_uint64(v_snd_457_);
lean_dec(v_snd_457_);
v___x_499_ = l_Lean_Runtime_Big_ofUInt64(v___x_498_);
v___x_500_ = lean_apply_1(v_ofBig_497_, v___x_499_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_500_);
v___x_502_ = v___x_454_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
else
{
lean_object* v_box_504_; uint64_t v___x_505_; size_t v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v_box_504_ = lean_ctor_get(v_R_442_, 2);
lean_inc_ref(v_box_504_);
lean_dec_ref(v_R_442_);
v___x_505_ = lean_unbox_uint64(v_snd_457_);
lean_dec(v_snd_457_);
v___x_506_ = lean_uint64_to_usize(v___x_505_);
v___x_507_ = lean_box_usize(v___x_506_);
v___x_508_ = lean_apply_1(v_box_504_, v___x_507_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_508_);
v___x_510_ = v___x_454_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_508_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_digitsToNat___boxed(lean_object* v_R_513_, lean_object* v_s_514_, lean_object* v_strict_515_, lean_object* v_start_516_, lean_object* v_stop_517_){
_start:
{
uint8_t v_strict_boxed_518_; lean_object* v_res_519_; 
v_strict_boxed_518_ = lean_unbox(v_strict_515_);
v_res_519_ = l_Lean_Runtime_NumRepr_digitsToNat(v_R_513_, v_s_514_, v_strict_boxed_518_, v_start_516_, v_stop_517_);
lean_dec(v_stop_517_);
lean_dec_ref(v_s_514_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_sliceToNat(lean_object* v_R_520_, lean_object* v_s_521_){
_start:
{
lean_object* v_str_522_; lean_object* v_startInclusive_523_; lean_object* v_endExclusive_524_; uint8_t v___x_525_; uint8_t v___x_526_; lean_object* v___x_527_; uint64_t v___x_528_; lean_object* v___x_529_; 
v_str_522_ = lean_ctor_get(v_s_521_, 0);
lean_inc_ref(v_str_522_);
v_startInclusive_523_ = lean_ctor_get(v_s_521_, 1);
lean_inc_n(v_startInclusive_523_, 2);
v_endExclusive_524_ = lean_ctor_get(v_s_521_, 2);
lean_inc(v_endExclusive_524_);
lean_dec_ref(v_s_521_);
v___x_525_ = 1;
v___x_526_ = 0;
v___x_527_ = lean_unsigned_to_nat(0u);
v___x_528_ = 0ULL;
v___x_529_ = l_Lean_Runtime_scanDigits(v_str_522_, v___x_525_, v_endExclusive_524_, v_startInclusive_523_, v___x_526_, v___x_527_, v___x_528_);
if (lean_obj_tag(v___x_529_) == 0)
{
lean_object* v___x_530_; 
lean_dec(v_endExclusive_524_);
lean_dec(v_startInclusive_523_);
lean_dec_ref(v_str_522_);
lean_dec_ref(v_R_520_);
v___x_530_ = lean_box(0);
return v___x_530_;
}
else
{
lean_object* v_val_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_591_; 
v_val_531_ = lean_ctor_get(v___x_529_, 0);
v_isSharedCheck_591_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_591_ == 0)
{
v___x_533_ = v___x_529_;
v_isShared_534_ = v_isSharedCheck_591_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_val_531_);
lean_dec(v___x_529_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_591_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v_fst_535_; lean_object* v_snd_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v_fst_535_ = lean_ctor_get(v_val_531_, 0);
lean_inc(v_fst_535_);
v_snd_536_ = lean_ctor_get(v_val_531_, 1);
lean_inc(v_snd_536_);
lean_dec(v_val_531_);
v___x_537_ = lean_unsigned_to_nat(19u);
v___x_538_ = lean_nat_dec_le(v_fst_535_, v___x_537_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; lean_object* v_b_540_; lean_object* v___x_541_; lean_object* v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; size_t v___x_546_; uint8_t v___x_547_; 
lean_dec(v_snd_536_);
v___x_539_ = lean_mk_empty_byte_array(v_fst_535_);
lean_dec(v_fst_535_);
v_b_540_ = l_Lean_Runtime_collectDigits(v_str_522_, v_endExclusive_524_, v_startInclusive_523_, v___x_539_);
lean_dec(v_endExclusive_524_);
lean_dec_ref(v_str_522_);
v___x_541_ = lean_byte_array_size(v_b_540_);
v___x_542_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_540_, v___x_527_, v___x_541_);
lean_dec_ref(v_b_540_);
v___x_543_ = lean_sarray_size(v___x_542_);
v___x_544_ = ((size_t)3ULL);
v___x_545_ = lean_usize_shift_right(v___x_543_, v___x_544_);
v___x_546_ = ((size_t)1ULL);
v___x_547_ = lean_usize_dec_le(v___x_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_object* v_ofBig_548_; lean_object* v___x_549_; lean_object* v___x_551_; 
v_ofBig_548_ = lean_ctor_get(v_R_520_, 4);
lean_inc_ref(v_ofBig_548_);
lean_dec_ref(v_R_520_);
v___x_549_ = lean_apply_1(v_ofBig_548_, v___x_542_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_549_);
v___x_551_ = v___x_533_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
else
{
uint64_t v_v_553_; size_t v___x_554_; size_t v___x_555_; uint64_t v___x_556_; uint8_t v___x_557_; 
v_v_553_ = l_Lean_Runtime_Big_low64(v___x_542_);
v___x_554_ = ((size_t)18446744073709551615ULL);
v___x_555_ = lean_usize_shift_right(v___x_554_, v___x_546_);
v___x_556_ = lean_usize_to_uint64(v___x_555_);
v___x_557_ = lean_uint64_dec_le(v_v_553_, v___x_556_);
if (v___x_557_ == 0)
{
lean_object* v_ofBig_558_; lean_object* v___x_559_; lean_object* v___x_561_; 
v_ofBig_558_ = lean_ctor_get(v_R_520_, 4);
lean_inc_ref(v_ofBig_558_);
lean_dec_ref(v_R_520_);
v___x_559_ = lean_apply_1(v_ofBig_558_, v___x_542_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_559_);
v___x_561_ = v___x_533_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
else
{
lean_object* v_box_563_; size_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_568_; 
lean_dec_ref(v___x_542_);
v_box_563_ = lean_ctor_get(v_R_520_, 2);
lean_inc_ref(v_box_563_);
lean_dec_ref(v_R_520_);
v___x_564_ = lean_uint64_to_usize(v_v_553_);
v___x_565_ = lean_box_usize(v___x_564_);
v___x_566_ = lean_apply_1(v_box_563_, v___x_565_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_566_);
v___x_568_ = v___x_533_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
else
{
size_t v___x_570_; size_t v___x_571_; size_t v___x_572_; uint64_t v___x_573_; uint64_t v___x_574_; uint8_t v___x_575_; 
lean_dec(v_fst_535_);
lean_dec(v_endExclusive_524_);
lean_dec(v_startInclusive_523_);
lean_dec_ref(v_str_522_);
v___x_570_ = ((size_t)1ULL);
v___x_571_ = ((size_t)18446744073709551615ULL);
v___x_572_ = lean_usize_shift_right(v___x_571_, v___x_570_);
v___x_573_ = lean_usize_to_uint64(v___x_572_);
v___x_574_ = lean_unbox_uint64(v_snd_536_);
v___x_575_ = lean_uint64_dec_le(v___x_574_, v___x_573_);
if (v___x_575_ == 0)
{
lean_object* v_ofBig_576_; uint64_t v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v_ofBig_576_ = lean_ctor_get(v_R_520_, 4);
lean_inc_ref(v_ofBig_576_);
lean_dec_ref(v_R_520_);
v___x_577_ = lean_unbox_uint64(v_snd_536_);
lean_dec(v_snd_536_);
v___x_578_ = l_Lean_Runtime_Big_ofUInt64(v___x_577_);
v___x_579_ = lean_apply_1(v_ofBig_576_, v___x_578_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_579_);
v___x_581_ = v___x_533_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
else
{
lean_object* v_box_583_; uint64_t v___x_584_; size_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v_box_583_ = lean_ctor_get(v_R_520_, 2);
lean_inc_ref(v_box_583_);
lean_dec_ref(v_R_520_);
v___x_584_ = lean_unbox_uint64(v_snd_536_);
lean_dec(v_snd_536_);
v___x_585_ = lean_uint64_to_usize(v___x_584_);
v___x_586_ = lean_box_usize(v___x_585_);
v___x_587_ = lean_apply_1(v_box_583_, v___x_586_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_587_);
v___x_589_ = v___x_533_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_decodeDecimalLit(lean_object* v_R_592_, lean_object* v_s_593_){
_start:
{
uint8_t v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; uint64_t v___x_597_; lean_object* v___x_598_; 
v___x_594_ = 0;
v___x_595_ = lean_unsigned_to_nat(0u);
v___x_596_ = lean_string_utf8_byte_size(v_s_593_);
v___x_597_ = 0ULL;
v___x_598_ = l_Lean_Runtime_scanDigits(v_s_593_, v___x_594_, v___x_596_, v___x_595_, v___x_594_, v___x_595_, v___x_597_);
if (lean_obj_tag(v___x_598_) == 0)
{
lean_object* v___x_599_; 
lean_dec_ref(v_R_592_);
v___x_599_ = lean_box(0);
return v___x_599_;
}
else
{
lean_object* v_val_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_660_; 
v_val_600_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_660_ == 0)
{
v___x_602_ = v___x_598_;
v_isShared_603_ = v_isSharedCheck_660_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_val_600_);
lean_dec(v___x_598_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_660_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v_fst_604_; lean_object* v_snd_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v_fst_604_ = lean_ctor_get(v_val_600_, 0);
lean_inc(v_fst_604_);
v_snd_605_ = lean_ctor_get(v_val_600_, 1);
lean_inc(v_snd_605_);
lean_dec(v_val_600_);
v___x_606_ = lean_unsigned_to_nat(19u);
v___x_607_ = lean_nat_dec_le(v_fst_604_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v_b_609_; lean_object* v___x_610_; lean_object* v___x_611_; size_t v___x_612_; size_t v___x_613_; size_t v___x_614_; size_t v___x_615_; uint8_t v___x_616_; 
lean_dec(v_snd_605_);
v___x_608_ = lean_mk_empty_byte_array(v_fst_604_);
lean_dec(v_fst_604_);
v_b_609_ = l_Lean_Runtime_collectDigits(v_s_593_, v___x_596_, v___x_595_, v___x_608_);
v___x_610_ = lean_byte_array_size(v_b_609_);
v___x_611_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_609_, v___x_595_, v___x_610_);
lean_dec_ref(v_b_609_);
v___x_612_ = lean_sarray_size(v___x_611_);
v___x_613_ = ((size_t)3ULL);
v___x_614_ = lean_usize_shift_right(v___x_612_, v___x_613_);
v___x_615_ = ((size_t)1ULL);
v___x_616_ = lean_usize_dec_le(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v_ofBig_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
v_ofBig_617_ = lean_ctor_get(v_R_592_, 4);
lean_inc_ref(v_ofBig_617_);
lean_dec_ref(v_R_592_);
v___x_618_ = lean_apply_1(v_ofBig_617_, v___x_611_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v___x_618_);
v___x_620_ = v___x_602_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_618_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
else
{
uint64_t v_v_622_; size_t v___x_623_; size_t v___x_624_; uint64_t v___x_625_; uint8_t v___x_626_; 
v_v_622_ = l_Lean_Runtime_Big_low64(v___x_611_);
v___x_623_ = ((size_t)18446744073709551615ULL);
v___x_624_ = lean_usize_shift_right(v___x_623_, v___x_615_);
v___x_625_ = lean_usize_to_uint64(v___x_624_);
v___x_626_ = lean_uint64_dec_le(v_v_622_, v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v_ofBig_627_; lean_object* v___x_628_; lean_object* v___x_630_; 
v_ofBig_627_ = lean_ctor_get(v_R_592_, 4);
lean_inc_ref(v_ofBig_627_);
lean_dec_ref(v_R_592_);
v___x_628_ = lean_apply_1(v_ofBig_627_, v___x_611_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v___x_628_);
v___x_630_ = v___x_602_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
else
{
lean_object* v_box_632_; size_t v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_dec_ref(v___x_611_);
v_box_632_ = lean_ctor_get(v_R_592_, 2);
lean_inc_ref(v_box_632_);
lean_dec_ref(v_R_592_);
v___x_633_ = lean_uint64_to_usize(v_v_622_);
v___x_634_ = lean_box_usize(v___x_633_);
v___x_635_ = lean_apply_1(v_box_632_, v___x_634_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v___x_635_);
v___x_637_ = v___x_602_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
else
{
size_t v___x_639_; size_t v___x_640_; size_t v___x_641_; uint64_t v___x_642_; uint64_t v___x_643_; uint8_t v___x_644_; 
lean_dec(v_fst_604_);
v___x_639_ = ((size_t)1ULL);
v___x_640_ = ((size_t)18446744073709551615ULL);
v___x_641_ = lean_usize_shift_right(v___x_640_, v___x_639_);
v___x_642_ = lean_usize_to_uint64(v___x_641_);
v___x_643_ = lean_unbox_uint64(v_snd_605_);
v___x_644_ = lean_uint64_dec_le(v___x_643_, v___x_642_);
if (v___x_644_ == 0)
{
lean_object* v_ofBig_645_; uint64_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
v_ofBig_645_ = lean_ctor_get(v_R_592_, 4);
lean_inc_ref(v_ofBig_645_);
lean_dec_ref(v_R_592_);
v___x_646_ = lean_unbox_uint64(v_snd_605_);
lean_dec(v_snd_605_);
v___x_647_ = l_Lean_Runtime_Big_ofUInt64(v___x_646_);
v___x_648_ = lean_apply_1(v_ofBig_645_, v___x_647_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v___x_648_);
v___x_650_ = v___x_602_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
else
{
lean_object* v_box_652_; uint64_t v___x_653_; size_t v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_658_; 
v_box_652_ = lean_ctor_get(v_R_592_, 2);
lean_inc_ref(v_box_652_);
lean_dec_ref(v_R_592_);
v___x_653_ = lean_unbox_uint64(v_snd_605_);
lean_dec(v_snd_605_);
v___x_654_ = lean_uint64_to_usize(v___x_653_);
v___x_655_ = lean_box_usize(v___x_654_);
v___x_656_ = lean_apply_1(v_box_652_, v___x_655_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v___x_656_);
v___x_658_ = v___x_602_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_656_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_decodeDecimalLit___boxed(lean_object* v_R_661_, lean_object* v_s_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_Runtime_NumRepr_decodeDecimalLit(v_R_661_, v_s_662_);
lean_dec_ref(v_s_662_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSucc(lean_object* v_R_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_isScalar_666_; lean_object* v_unbox_667_; lean_object* v_box_668_; lean_object* v_toBig_669_; lean_object* v_ofBig_670_; lean_object* v___y_672_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_isScalar_666_ = lean_ctor_get(v_R_664_, 0);
lean_inc_ref(v_isScalar_666_);
v_unbox_667_ = lean_ctor_get(v_R_664_, 1);
lean_inc_ref(v_unbox_667_);
v_box_668_ = lean_ctor_get(v_R_664_, 2);
lean_inc_ref(v_box_668_);
v_toBig_669_ = lean_ctor_get(v_R_664_, 3);
lean_inc_ref(v_toBig_669_);
v_ofBig_670_ = lean_ctor_get(v_R_664_, 4);
lean_inc_ref(v_ofBig_670_);
lean_dec_ref(v_R_664_);
lean_inc(v_a_665_);
v___x_691_ = lean_apply_1(v_isScalar_666_, v_a_665_);
v___x_692_ = lean_unbox(v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; 
lean_dec_ref(v_unbox_667_);
v___x_693_ = lean_apply_1(v_toBig_669_, v_a_665_);
v___y_672_ = v___x_693_;
goto v___jp_671_;
}
else
{
lean_object* v___x_694_; size_t v___x_695_; uint64_t v___x_696_; lean_object* v___x_697_; 
lean_dec_ref(v_toBig_669_);
v___x_694_ = lean_apply_1(v_unbox_667_, v_a_665_);
v___x_695_ = lean_unbox_usize(v___x_694_);
lean_dec(v___x_694_);
v___x_696_ = lean_usize_to_uint64(v___x_695_);
v___x_697_ = l_Lean_Runtime_Big_ofUInt64(v___x_696_);
v___y_672_ = v___x_697_;
goto v___jp_671_;
}
v___jp_671_:
{
uint64_t v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; uint8_t v___x_680_; 
v___x_673_ = 1ULL;
v___x_674_ = l_Lean_Runtime_Big_ofUInt64(v___x_673_);
v___x_675_ = l_Lean_Runtime_Big_add(v___y_672_, v___x_674_);
lean_dec_ref(v___x_674_);
lean_dec_ref(v___y_672_);
v___x_676_ = lean_sarray_size(v___x_675_);
v___x_677_ = ((size_t)3ULL);
v___x_678_ = lean_usize_shift_right(v___x_676_, v___x_677_);
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_dec_le(v___x_678_, v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; 
lean_dec_ref(v_box_668_);
v___x_681_ = lean_apply_1(v_ofBig_670_, v___x_675_);
return v___x_681_;
}
else
{
uint64_t v_v_682_; size_t v___x_683_; size_t v___x_684_; uint64_t v___x_685_; uint8_t v___x_686_; 
v_v_682_ = l_Lean_Runtime_Big_low64(v___x_675_);
v___x_683_ = ((size_t)18446744073709551615ULL);
v___x_684_ = lean_usize_shift_right(v___x_683_, v___x_679_);
v___x_685_ = lean_usize_to_uint64(v___x_684_);
v___x_686_ = lean_uint64_dec_le(v_v_682_, v___x_685_);
if (v___x_686_ == 0)
{
lean_object* v___x_687_; 
lean_dec_ref(v_box_668_);
v___x_687_ = lean_apply_1(v_ofBig_670_, v___x_675_);
return v___x_687_;
}
else
{
size_t v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
lean_dec_ref(v___x_675_);
lean_dec_ref(v_ofBig_670_);
v___x_688_ = lean_uint64_to_usize(v_v_682_);
v___x_689_ = lean_box_usize(v___x_688_);
v___x_690_ = lean_apply_1(v_box_668_, v___x_689_);
return v___x_690_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natAdd(lean_object* v_R_698_, lean_object* v_a_699_, lean_object* v_b_700_){
_start:
{
lean_object* v_isScalar_701_; lean_object* v_unbox_702_; lean_object* v_box_703_; lean_object* v_toBig_704_; lean_object* v_ofBig_705_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_726_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_isScalar_701_ = lean_ctor_get(v_R_698_, 0);
lean_inc_ref_n(v_isScalar_701_, 2);
v_unbox_702_ = lean_ctor_get(v_R_698_, 1);
lean_inc_ref(v_unbox_702_);
v_box_703_ = lean_ctor_get(v_R_698_, 2);
lean_inc_ref(v_box_703_);
v_toBig_704_ = lean_ctor_get(v_R_698_, 3);
lean_inc_ref(v_toBig_704_);
v_ofBig_705_ = lean_ctor_get(v_R_698_, 4);
lean_inc_ref(v_ofBig_705_);
lean_dec_ref(v_R_698_);
lean_inc(v_a_699_);
v___x_734_ = lean_apply_1(v_isScalar_701_, v_a_699_);
v___x_735_ = lean_unbox(v___x_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; 
lean_inc_ref(v_toBig_704_);
v___x_736_ = lean_apply_1(v_toBig_704_, v_a_699_);
v___y_726_ = v___x_736_;
goto v___jp_725_;
}
else
{
lean_object* v___x_737_; size_t v___x_738_; uint64_t v___x_739_; lean_object* v___x_740_; 
lean_inc_ref(v_unbox_702_);
v___x_737_ = lean_apply_1(v_unbox_702_, v_a_699_);
v___x_738_ = lean_unbox_usize(v___x_737_);
lean_dec(v___x_737_);
v___x_739_ = lean_usize_to_uint64(v___x_738_);
v___x_740_ = l_Lean_Runtime_Big_ofUInt64(v___x_739_);
v___y_726_ = v___x_740_;
goto v___jp_725_;
}
v___jp_706_:
{
lean_object* v___x_709_; size_t v___x_710_; size_t v___x_711_; size_t v___x_712_; size_t v___x_713_; uint8_t v___x_714_; 
v___x_709_ = l_Lean_Runtime_Big_add(v___y_707_, v___y_708_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v___y_707_);
v___x_710_ = lean_sarray_size(v___x_709_);
v___x_711_ = ((size_t)3ULL);
v___x_712_ = lean_usize_shift_right(v___x_710_, v___x_711_);
v___x_713_ = ((size_t)1ULL);
v___x_714_ = lean_usize_dec_le(v___x_712_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; 
lean_dec_ref(v_box_703_);
v___x_715_ = lean_apply_1(v_ofBig_705_, v___x_709_);
return v___x_715_;
}
else
{
uint64_t v_v_716_; size_t v___x_717_; size_t v___x_718_; uint64_t v___x_719_; uint8_t v___x_720_; 
v_v_716_ = l_Lean_Runtime_Big_low64(v___x_709_);
v___x_717_ = ((size_t)18446744073709551615ULL);
v___x_718_ = lean_usize_shift_right(v___x_717_, v___x_713_);
v___x_719_ = lean_usize_to_uint64(v___x_718_);
v___x_720_ = lean_uint64_dec_le(v_v_716_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; 
lean_dec_ref(v_box_703_);
v___x_721_ = lean_apply_1(v_ofBig_705_, v___x_709_);
return v___x_721_;
}
else
{
size_t v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
lean_dec_ref(v___x_709_);
lean_dec_ref(v_ofBig_705_);
v___x_722_ = lean_uint64_to_usize(v_v_716_);
v___x_723_ = lean_box_usize(v___x_722_);
v___x_724_ = lean_apply_1(v_box_703_, v___x_723_);
return v___x_724_;
}
}
}
v___jp_725_:
{
lean_object* v___x_727_; uint8_t v___x_728_; 
lean_inc(v_b_700_);
v___x_727_ = lean_apply_1(v_isScalar_701_, v_b_700_);
v___x_728_ = lean_unbox(v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; 
lean_dec_ref(v_unbox_702_);
v___x_729_ = lean_apply_1(v_toBig_704_, v_b_700_);
v___y_707_ = v___y_726_;
v___y_708_ = v___x_729_;
goto v___jp_706_;
}
else
{
lean_object* v___x_730_; size_t v___x_731_; uint64_t v___x_732_; lean_object* v___x_733_; 
lean_dec_ref(v_toBig_704_);
v___x_730_ = lean_apply_1(v_unbox_702_, v_b_700_);
v___x_731_ = lean_unbox_usize(v___x_730_);
lean_dec(v___x_730_);
v___x_732_ = lean_usize_to_uint64(v___x_731_);
v___x_733_ = l_Lean_Runtime_Big_ofUInt64(v___x_732_);
v___y_707_ = v___y_726_;
v___y_708_ = v___x_733_;
goto v___jp_706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSub(lean_object* v_R_741_, lean_object* v_a_742_, lean_object* v_b_743_){
_start:
{
lean_object* v_isScalar_744_; lean_object* v_unbox_745_; lean_object* v_box_746_; lean_object* v_toBig_747_; lean_object* v_ofBig_748_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_769_; lean_object* v___x_777_; uint8_t v___x_778_; 
v_isScalar_744_ = lean_ctor_get(v_R_741_, 0);
lean_inc_ref_n(v_isScalar_744_, 2);
v_unbox_745_ = lean_ctor_get(v_R_741_, 1);
lean_inc_ref(v_unbox_745_);
v_box_746_ = lean_ctor_get(v_R_741_, 2);
lean_inc_ref(v_box_746_);
v_toBig_747_ = lean_ctor_get(v_R_741_, 3);
lean_inc_ref(v_toBig_747_);
v_ofBig_748_ = lean_ctor_get(v_R_741_, 4);
lean_inc_ref(v_ofBig_748_);
lean_dec_ref(v_R_741_);
lean_inc(v_a_742_);
v___x_777_ = lean_apply_1(v_isScalar_744_, v_a_742_);
v___x_778_ = lean_unbox(v___x_777_);
if (v___x_778_ == 0)
{
lean_object* v___x_779_; 
lean_inc_ref(v_toBig_747_);
v___x_779_ = lean_apply_1(v_toBig_747_, v_a_742_);
v___y_769_ = v___x_779_;
goto v___jp_768_;
}
else
{
lean_object* v___x_780_; size_t v___x_781_; uint64_t v___x_782_; lean_object* v___x_783_; 
lean_inc_ref(v_unbox_745_);
v___x_780_ = lean_apply_1(v_unbox_745_, v_a_742_);
v___x_781_ = lean_unbox_usize(v___x_780_);
lean_dec(v___x_780_);
v___x_782_ = lean_usize_to_uint64(v___x_781_);
v___x_783_ = l_Lean_Runtime_Big_ofUInt64(v___x_782_);
v___y_769_ = v___x_783_;
goto v___jp_768_;
}
v___jp_749_:
{
lean_object* v___x_752_; size_t v___x_753_; size_t v___x_754_; size_t v___x_755_; size_t v___x_756_; uint8_t v___x_757_; 
v___x_752_ = l_Lean_Runtime_Big_sub(v___y_750_, v___y_751_);
lean_dec_ref(v___y_751_);
lean_dec_ref(v___y_750_);
v___x_753_ = lean_sarray_size(v___x_752_);
v___x_754_ = ((size_t)3ULL);
v___x_755_ = lean_usize_shift_right(v___x_753_, v___x_754_);
v___x_756_ = ((size_t)1ULL);
v___x_757_ = lean_usize_dec_le(v___x_755_, v___x_756_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; 
lean_dec_ref(v_box_746_);
v___x_758_ = lean_apply_1(v_ofBig_748_, v___x_752_);
return v___x_758_;
}
else
{
uint64_t v_v_759_; size_t v___x_760_; size_t v___x_761_; uint64_t v___x_762_; uint8_t v___x_763_; 
v_v_759_ = l_Lean_Runtime_Big_low64(v___x_752_);
v___x_760_ = ((size_t)18446744073709551615ULL);
v___x_761_ = lean_usize_shift_right(v___x_760_, v___x_756_);
v___x_762_ = lean_usize_to_uint64(v___x_761_);
v___x_763_ = lean_uint64_dec_le(v_v_759_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; 
lean_dec_ref(v_box_746_);
v___x_764_ = lean_apply_1(v_ofBig_748_, v___x_752_);
return v___x_764_;
}
else
{
size_t v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
lean_dec_ref(v___x_752_);
lean_dec_ref(v_ofBig_748_);
v___x_765_ = lean_uint64_to_usize(v_v_759_);
v___x_766_ = lean_box_usize(v___x_765_);
v___x_767_ = lean_apply_1(v_box_746_, v___x_766_);
return v___x_767_;
}
}
}
v___jp_768_:
{
lean_object* v___x_770_; uint8_t v___x_771_; 
lean_inc(v_b_743_);
v___x_770_ = lean_apply_1(v_isScalar_744_, v_b_743_);
v___x_771_ = lean_unbox(v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; 
lean_dec_ref(v_unbox_745_);
v___x_772_ = lean_apply_1(v_toBig_747_, v_b_743_);
v___y_750_ = v___y_769_;
v___y_751_ = v___x_772_;
goto v___jp_749_;
}
else
{
lean_object* v___x_773_; size_t v___x_774_; uint64_t v___x_775_; lean_object* v___x_776_; 
lean_dec_ref(v_toBig_747_);
v___x_773_ = lean_apply_1(v_unbox_745_, v_b_743_);
v___x_774_ = lean_unbox_usize(v___x_773_);
lean_dec(v___x_773_);
v___x_775_ = lean_usize_to_uint64(v___x_774_);
v___x_776_ = l_Lean_Runtime_Big_ofUInt64(v___x_775_);
v___y_750_ = v___y_769_;
v___y_751_ = v___x_776_;
goto v___jp_749_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natMul(lean_object* v_R_784_, lean_object* v_a_785_, lean_object* v_b_786_){
_start:
{
lean_object* v_isScalar_787_; lean_object* v_unbox_788_; lean_object* v_box_789_; lean_object* v_toBig_790_; lean_object* v_ofBig_791_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_812_; lean_object* v___x_820_; uint8_t v___x_821_; 
v_isScalar_787_ = lean_ctor_get(v_R_784_, 0);
lean_inc_ref_n(v_isScalar_787_, 2);
v_unbox_788_ = lean_ctor_get(v_R_784_, 1);
lean_inc_ref(v_unbox_788_);
v_box_789_ = lean_ctor_get(v_R_784_, 2);
lean_inc_ref(v_box_789_);
v_toBig_790_ = lean_ctor_get(v_R_784_, 3);
lean_inc_ref(v_toBig_790_);
v_ofBig_791_ = lean_ctor_get(v_R_784_, 4);
lean_inc_ref(v_ofBig_791_);
lean_dec_ref(v_R_784_);
lean_inc(v_a_785_);
v___x_820_ = lean_apply_1(v_isScalar_787_, v_a_785_);
v___x_821_ = lean_unbox(v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; 
lean_inc_ref(v_toBig_790_);
v___x_822_ = lean_apply_1(v_toBig_790_, v_a_785_);
v___y_812_ = v___x_822_;
goto v___jp_811_;
}
else
{
lean_object* v___x_823_; size_t v___x_824_; uint64_t v___x_825_; lean_object* v___x_826_; 
lean_inc_ref(v_unbox_788_);
v___x_823_ = lean_apply_1(v_unbox_788_, v_a_785_);
v___x_824_ = lean_unbox_usize(v___x_823_);
lean_dec(v___x_823_);
v___x_825_ = lean_usize_to_uint64(v___x_824_);
v___x_826_ = l_Lean_Runtime_Big_ofUInt64(v___x_825_);
v___y_812_ = v___x_826_;
goto v___jp_811_;
}
v___jp_792_:
{
lean_object* v___x_795_; size_t v___x_796_; size_t v___x_797_; size_t v___x_798_; size_t v___x_799_; uint8_t v___x_800_; 
v___x_795_ = l_Lean_Runtime_Big_mul(v___y_793_, v___y_794_);
lean_dec_ref(v___y_794_);
lean_dec_ref(v___y_793_);
v___x_796_ = lean_sarray_size(v___x_795_);
v___x_797_ = ((size_t)3ULL);
v___x_798_ = lean_usize_shift_right(v___x_796_, v___x_797_);
v___x_799_ = ((size_t)1ULL);
v___x_800_ = lean_usize_dec_le(v___x_798_, v___x_799_);
if (v___x_800_ == 0)
{
lean_object* v___x_801_; 
lean_dec_ref(v_box_789_);
v___x_801_ = lean_apply_1(v_ofBig_791_, v___x_795_);
return v___x_801_;
}
else
{
uint64_t v_v_802_; size_t v___x_803_; size_t v___x_804_; uint64_t v___x_805_; uint8_t v___x_806_; 
v_v_802_ = l_Lean_Runtime_Big_low64(v___x_795_);
v___x_803_ = ((size_t)18446744073709551615ULL);
v___x_804_ = lean_usize_shift_right(v___x_803_, v___x_799_);
v___x_805_ = lean_usize_to_uint64(v___x_804_);
v___x_806_ = lean_uint64_dec_le(v_v_802_, v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; 
lean_dec_ref(v_box_789_);
v___x_807_ = lean_apply_1(v_ofBig_791_, v___x_795_);
return v___x_807_;
}
else
{
size_t v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
lean_dec_ref(v___x_795_);
lean_dec_ref(v_ofBig_791_);
v___x_808_ = lean_uint64_to_usize(v_v_802_);
v___x_809_ = lean_box_usize(v___x_808_);
v___x_810_ = lean_apply_1(v_box_789_, v___x_809_);
return v___x_810_;
}
}
}
v___jp_811_:
{
lean_object* v___x_813_; uint8_t v___x_814_; 
lean_inc(v_b_786_);
v___x_813_ = lean_apply_1(v_isScalar_787_, v_b_786_);
v___x_814_ = lean_unbox(v___x_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; 
lean_dec_ref(v_unbox_788_);
v___x_815_ = lean_apply_1(v_toBig_790_, v_b_786_);
v___y_793_ = v___y_812_;
v___y_794_ = v___x_815_;
goto v___jp_792_;
}
else
{
lean_object* v___x_816_; size_t v___x_817_; uint64_t v___x_818_; lean_object* v___x_819_; 
lean_dec_ref(v_toBig_790_);
v___x_816_ = lean_apply_1(v_unbox_788_, v_b_786_);
v___x_817_ = lean_unbox_usize(v___x_816_);
lean_dec(v___x_816_);
v___x_818_ = lean_usize_to_uint64(v___x_817_);
v___x_819_ = l_Lean_Runtime_Big_ofUInt64(v___x_818_);
v___y_793_ = v___y_812_;
v___y_794_ = v___x_819_;
goto v___jp_792_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOverflowMul(lean_object* v_R_827_, size_t v_a_828_, size_t v_b_829_){
_start:
{
uint64_t v___x_830_; lean_object* v___x_831_; uint64_t v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; size_t v___x_835_; size_t v___x_836_; size_t v___x_837_; size_t v___x_838_; uint8_t v___x_839_; 
v___x_830_ = lean_usize_to_uint64(v_a_828_);
v___x_831_ = l_Lean_Runtime_Big_ofUInt64(v___x_830_);
v___x_832_ = lean_usize_to_uint64(v_b_829_);
v___x_833_ = l_Lean_Runtime_Big_ofUInt64(v___x_832_);
v___x_834_ = l_Lean_Runtime_Big_mul(v___x_831_, v___x_833_);
lean_dec_ref(v___x_833_);
lean_dec_ref(v___x_831_);
v___x_835_ = lean_sarray_size(v___x_834_);
v___x_836_ = ((size_t)3ULL);
v___x_837_ = lean_usize_shift_right(v___x_835_, v___x_836_);
v___x_838_ = ((size_t)1ULL);
v___x_839_ = lean_usize_dec_le(v___x_837_, v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v_ofBig_840_; lean_object* v___x_841_; 
v_ofBig_840_ = lean_ctor_get(v_R_827_, 4);
lean_inc_ref(v_ofBig_840_);
lean_dec_ref(v_R_827_);
v___x_841_ = lean_apply_1(v_ofBig_840_, v___x_834_);
return v___x_841_;
}
else
{
uint64_t v_v_842_; size_t v___x_843_; size_t v___x_844_; uint64_t v___x_845_; uint8_t v___x_846_; 
v_v_842_ = l_Lean_Runtime_Big_low64(v___x_834_);
v___x_843_ = ((size_t)18446744073709551615ULL);
v___x_844_ = lean_usize_shift_right(v___x_843_, v___x_838_);
v___x_845_ = lean_usize_to_uint64(v___x_844_);
v___x_846_ = lean_uint64_dec_le(v_v_842_, v___x_845_);
if (v___x_846_ == 0)
{
lean_object* v_ofBig_847_; lean_object* v___x_848_; 
v_ofBig_847_ = lean_ctor_get(v_R_827_, 4);
lean_inc_ref(v_ofBig_847_);
lean_dec_ref(v_R_827_);
v___x_848_ = lean_apply_1(v_ofBig_847_, v___x_834_);
return v___x_848_;
}
else
{
lean_object* v_box_849_; size_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
lean_dec_ref(v___x_834_);
v_box_849_ = lean_ctor_get(v_R_827_, 2);
lean_inc_ref(v_box_849_);
lean_dec_ref(v_R_827_);
v___x_850_ = lean_uint64_to_usize(v_v_842_);
v___x_851_ = lean_box_usize(v___x_850_);
v___x_852_ = lean_apply_1(v_box_849_, v___x_851_);
return v___x_852_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natOverflowMul___boxed(lean_object* v_R_853_, lean_object* v_a_854_, lean_object* v_b_855_){
_start:
{
size_t v_a_boxed_856_; size_t v_b_boxed_857_; lean_object* v_res_858_; 
v_a_boxed_856_ = lean_unbox_usize(v_a_854_);
lean_dec(v_a_854_);
v_b_boxed_857_ = lean_unbox_usize(v_b_855_);
lean_dec(v_b_855_);
v_res_858_ = l_Lean_Runtime_NumRepr_natOverflowMul(v_R_853_, v_a_boxed_856_, v_b_boxed_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natDiv(lean_object* v_R_861_, lean_object* v_a_862_, lean_object* v_b_863_){
_start:
{
lean_object* v_isScalar_864_; lean_object* v_unbox_865_; lean_object* v_box_866_; lean_object* v_toBig_867_; lean_object* v_ofBig_868_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_890_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_isScalar_864_ = lean_ctor_get(v_R_861_, 0);
lean_inc_ref_n(v_isScalar_864_, 2);
v_unbox_865_ = lean_ctor_get(v_R_861_, 1);
lean_inc_ref(v_unbox_865_);
v_box_866_ = lean_ctor_get(v_R_861_, 2);
lean_inc_ref(v_box_866_);
v_toBig_867_ = lean_ctor_get(v_R_861_, 3);
lean_inc_ref(v_toBig_867_);
v_ofBig_868_ = lean_ctor_get(v_R_861_, 4);
lean_inc_ref(v_ofBig_868_);
lean_dec_ref(v_R_861_);
lean_inc(v_b_863_);
v___x_906_ = lean_apply_1(v_isScalar_864_, v_b_863_);
v___x_907_ = lean_unbox(v___x_906_);
if (v___x_907_ == 0)
{
goto v___jp_898_;
}
else
{
lean_object* v___x_908_; size_t v___x_909_; size_t v___x_910_; uint8_t v___x_911_; 
lean_inc_ref(v_unbox_865_);
lean_inc(v_b_863_);
v___x_908_ = lean_apply_1(v_unbox_865_, v_b_863_);
v___x_909_ = ((size_t)0ULL);
v___x_910_ = lean_unbox_usize(v___x_908_);
lean_dec(v___x_908_);
v___x_911_ = lean_usize_dec_eq(v___x_910_, v___x_909_);
if (v___x_911_ == 0)
{
goto v___jp_898_;
}
else
{
lean_object* v___x_912_; lean_object* v___x_913_; 
lean_dec_ref(v_ofBig_868_);
lean_dec_ref(v_toBig_867_);
lean_dec_ref(v_unbox_865_);
lean_dec_ref(v_isScalar_864_);
lean_dec(v_b_863_);
lean_dec(v_a_862_);
v___x_912_ = ((lean_object*)(l_Lean_Runtime_NumRepr_natDiv___boxed__const__1));
v___x_913_ = lean_apply_1(v_box_866_, v___x_912_);
return v___x_913_;
}
}
v___jp_869_:
{
lean_object* v___x_872_; lean_object* v_fst_873_; size_t v___x_874_; size_t v___x_875_; size_t v___x_876_; size_t v___x_877_; uint8_t v___x_878_; 
v___x_872_ = l_Lean_Runtime_Big_divMod(v___y_870_, v___y_871_);
v_fst_873_ = lean_ctor_get(v___x_872_, 0);
lean_inc(v_fst_873_);
lean_dec_ref(v___x_872_);
v___x_874_ = lean_sarray_size(v_fst_873_);
v___x_875_ = ((size_t)3ULL);
v___x_876_ = lean_usize_shift_right(v___x_874_, v___x_875_);
v___x_877_ = ((size_t)1ULL);
v___x_878_ = lean_usize_dec_le(v___x_876_, v___x_877_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; 
lean_dec_ref(v_box_866_);
v___x_879_ = lean_apply_1(v_ofBig_868_, v_fst_873_);
return v___x_879_;
}
else
{
uint64_t v_v_880_; size_t v___x_881_; size_t v___x_882_; uint64_t v___x_883_; uint8_t v___x_884_; 
v_v_880_ = l_Lean_Runtime_Big_low64(v_fst_873_);
v___x_881_ = ((size_t)18446744073709551615ULL);
v___x_882_ = lean_usize_shift_right(v___x_881_, v___x_877_);
v___x_883_ = lean_usize_to_uint64(v___x_882_);
v___x_884_ = lean_uint64_dec_le(v_v_880_, v___x_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; 
lean_dec_ref(v_box_866_);
v___x_885_ = lean_apply_1(v_ofBig_868_, v_fst_873_);
return v___x_885_;
}
else
{
size_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
lean_dec(v_fst_873_);
lean_dec_ref(v_ofBig_868_);
v___x_886_ = lean_uint64_to_usize(v_v_880_);
v___x_887_ = lean_box_usize(v___x_886_);
v___x_888_ = lean_apply_1(v_box_866_, v___x_887_);
return v___x_888_;
}
}
}
v___jp_889_:
{
lean_object* v___x_891_; uint8_t v___x_892_; 
lean_inc(v_b_863_);
v___x_891_ = lean_apply_1(v_isScalar_864_, v_b_863_);
v___x_892_ = lean_unbox(v___x_891_);
if (v___x_892_ == 0)
{
lean_object* v___x_893_; 
lean_dec_ref(v_unbox_865_);
v___x_893_ = lean_apply_1(v_toBig_867_, v_b_863_);
v___y_870_ = v___y_890_;
v___y_871_ = v___x_893_;
goto v___jp_869_;
}
else
{
lean_object* v___x_894_; size_t v___x_895_; uint64_t v___x_896_; lean_object* v___x_897_; 
lean_dec_ref(v_toBig_867_);
v___x_894_ = lean_apply_1(v_unbox_865_, v_b_863_);
v___x_895_ = lean_unbox_usize(v___x_894_);
lean_dec(v___x_894_);
v___x_896_ = lean_usize_to_uint64(v___x_895_);
v___x_897_ = l_Lean_Runtime_Big_ofUInt64(v___x_896_);
v___y_870_ = v___y_890_;
v___y_871_ = v___x_897_;
goto v___jp_869_;
}
}
v___jp_898_:
{
lean_object* v___x_899_; uint8_t v___x_900_; 
lean_inc_ref(v_isScalar_864_);
lean_inc(v_a_862_);
v___x_899_ = lean_apply_1(v_isScalar_864_, v_a_862_);
v___x_900_ = lean_unbox(v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
lean_inc_ref(v_toBig_867_);
v___x_901_ = lean_apply_1(v_toBig_867_, v_a_862_);
v___y_890_ = v___x_901_;
goto v___jp_889_;
}
else
{
lean_object* v___x_902_; size_t v___x_903_; uint64_t v___x_904_; lean_object* v___x_905_; 
lean_inc_ref(v_unbox_865_);
v___x_902_ = lean_apply_1(v_unbox_865_, v_a_862_);
v___x_903_ = lean_unbox_usize(v___x_902_);
lean_dec(v___x_902_);
v___x_904_ = lean_usize_to_uint64(v___x_903_);
v___x_905_ = l_Lean_Runtime_Big_ofUInt64(v___x_904_);
v___y_890_ = v___x_905_;
goto v___jp_889_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natMod(lean_object* v_R_914_, lean_object* v_a_915_, lean_object* v_b_916_){
_start:
{
lean_object* v_isScalar_917_; lean_object* v_unbox_918_; lean_object* v_box_919_; lean_object* v_toBig_920_; lean_object* v_ofBig_921_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_943_; lean_object* v___x_959_; uint8_t v___x_960_; 
v_isScalar_917_ = lean_ctor_get(v_R_914_, 0);
lean_inc_ref_n(v_isScalar_917_, 2);
v_unbox_918_ = lean_ctor_get(v_R_914_, 1);
lean_inc_ref(v_unbox_918_);
v_box_919_ = lean_ctor_get(v_R_914_, 2);
lean_inc_ref(v_box_919_);
v_toBig_920_ = lean_ctor_get(v_R_914_, 3);
lean_inc_ref(v_toBig_920_);
v_ofBig_921_ = lean_ctor_get(v_R_914_, 4);
lean_inc_ref(v_ofBig_921_);
lean_dec_ref(v_R_914_);
lean_inc(v_b_916_);
v___x_959_ = lean_apply_1(v_isScalar_917_, v_b_916_);
v___x_960_ = lean_unbox(v___x_959_);
if (v___x_960_ == 0)
{
goto v___jp_951_;
}
else
{
lean_object* v___x_961_; size_t v___x_962_; size_t v___x_963_; uint8_t v___x_964_; 
lean_inc_ref(v_unbox_918_);
lean_inc(v_b_916_);
v___x_961_ = lean_apply_1(v_unbox_918_, v_b_916_);
v___x_962_ = ((size_t)0ULL);
v___x_963_ = lean_unbox_usize(v___x_961_);
lean_dec(v___x_961_);
v___x_964_ = lean_usize_dec_eq(v___x_963_, v___x_962_);
if (v___x_964_ == 0)
{
goto v___jp_951_;
}
else
{
lean_dec_ref(v_ofBig_921_);
lean_dec_ref(v_toBig_920_);
lean_dec_ref(v_box_919_);
lean_dec_ref(v_unbox_918_);
lean_dec_ref(v_isScalar_917_);
lean_dec(v_b_916_);
return v_a_915_;
}
}
v___jp_922_:
{
lean_object* v___x_925_; lean_object* v_snd_926_; size_t v___x_927_; size_t v___x_928_; size_t v___x_929_; size_t v___x_930_; uint8_t v___x_931_; 
v___x_925_ = l_Lean_Runtime_Big_divMod(v___y_923_, v___y_924_);
v_snd_926_ = lean_ctor_get(v___x_925_, 1);
lean_inc(v_snd_926_);
lean_dec_ref(v___x_925_);
v___x_927_ = lean_sarray_size(v_snd_926_);
v___x_928_ = ((size_t)3ULL);
v___x_929_ = lean_usize_shift_right(v___x_927_, v___x_928_);
v___x_930_ = ((size_t)1ULL);
v___x_931_ = lean_usize_dec_le(v___x_929_, v___x_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; 
lean_dec_ref(v_box_919_);
v___x_932_ = lean_apply_1(v_ofBig_921_, v_snd_926_);
return v___x_932_;
}
else
{
uint64_t v_v_933_; size_t v___x_934_; size_t v___x_935_; uint64_t v___x_936_; uint8_t v___x_937_; 
v_v_933_ = l_Lean_Runtime_Big_low64(v_snd_926_);
v___x_934_ = ((size_t)18446744073709551615ULL);
v___x_935_ = lean_usize_shift_right(v___x_934_, v___x_930_);
v___x_936_ = lean_usize_to_uint64(v___x_935_);
v___x_937_ = lean_uint64_dec_le(v_v_933_, v___x_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; 
lean_dec_ref(v_box_919_);
v___x_938_ = lean_apply_1(v_ofBig_921_, v_snd_926_);
return v___x_938_;
}
else
{
size_t v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; 
lean_dec(v_snd_926_);
lean_dec_ref(v_ofBig_921_);
v___x_939_ = lean_uint64_to_usize(v_v_933_);
v___x_940_ = lean_box_usize(v___x_939_);
v___x_941_ = lean_apply_1(v_box_919_, v___x_940_);
return v___x_941_;
}
}
}
v___jp_942_:
{
lean_object* v___x_944_; uint8_t v___x_945_; 
lean_inc(v_b_916_);
v___x_944_ = lean_apply_1(v_isScalar_917_, v_b_916_);
v___x_945_ = lean_unbox(v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; 
lean_dec_ref(v_unbox_918_);
v___x_946_ = lean_apply_1(v_toBig_920_, v_b_916_);
v___y_923_ = v___y_943_;
v___y_924_ = v___x_946_;
goto v___jp_922_;
}
else
{
lean_object* v___x_947_; size_t v___x_948_; uint64_t v___x_949_; lean_object* v___x_950_; 
lean_dec_ref(v_toBig_920_);
v___x_947_ = lean_apply_1(v_unbox_918_, v_b_916_);
v___x_948_ = lean_unbox_usize(v___x_947_);
lean_dec(v___x_947_);
v___x_949_ = lean_usize_to_uint64(v___x_948_);
v___x_950_ = l_Lean_Runtime_Big_ofUInt64(v___x_949_);
v___y_923_ = v___y_943_;
v___y_924_ = v___x_950_;
goto v___jp_922_;
}
}
v___jp_951_:
{
lean_object* v___x_952_; uint8_t v___x_953_; 
lean_inc_ref(v_isScalar_917_);
lean_inc(v_a_915_);
v___x_952_ = lean_apply_1(v_isScalar_917_, v_a_915_);
v___x_953_ = lean_unbox(v___x_952_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; 
lean_inc_ref(v_toBig_920_);
v___x_954_ = lean_apply_1(v_toBig_920_, v_a_915_);
v___y_943_ = v___x_954_;
goto v___jp_942_;
}
else
{
lean_object* v___x_955_; size_t v___x_956_; uint64_t v___x_957_; lean_object* v___x_958_; 
lean_inc_ref(v_unbox_918_);
v___x_955_ = lean_apply_1(v_unbox_918_, v_a_915_);
v___x_956_ = lean_unbox_usize(v___x_955_);
lean_dec(v___x_955_);
v___x_957_ = lean_usize_to_uint64(v___x_956_);
v___x_958_ = l_Lean_Runtime_Big_ofUInt64(v___x_957_);
v___y_943_ = v___x_958_;
goto v___jp_942_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natEq(lean_object* v_R_965_, lean_object* v_a_966_, lean_object* v_b_967_){
_start:
{
lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v_isScalar_976_; lean_object* v_unbox_977_; lean_object* v_toBig_978_; lean_object* v___y_980_; lean_object* v___x_988_; uint8_t v___x_989_; 
v_isScalar_976_ = lean_ctor_get(v_R_965_, 0);
lean_inc_ref_n(v_isScalar_976_, 2);
v_unbox_977_ = lean_ctor_get(v_R_965_, 1);
lean_inc_ref(v_unbox_977_);
v_toBig_978_ = lean_ctor_get(v_R_965_, 3);
lean_inc_ref(v_toBig_978_);
lean_dec_ref(v_R_965_);
lean_inc(v_a_966_);
v___x_988_ = lean_apply_1(v_isScalar_976_, v_a_966_);
v___x_989_ = lean_unbox(v___x_988_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; 
lean_inc_ref(v_toBig_978_);
v___x_990_ = lean_apply_1(v_toBig_978_, v_a_966_);
v___y_980_ = v___x_990_;
goto v___jp_979_;
}
else
{
lean_object* v___x_991_; size_t v___x_992_; uint64_t v___x_993_; lean_object* v___x_994_; 
lean_inc_ref(v_unbox_977_);
v___x_991_ = lean_apply_1(v_unbox_977_, v_a_966_);
v___x_992_ = lean_unbox_usize(v___x_991_);
lean_dec(v___x_991_);
v___x_993_ = lean_usize_to_uint64(v___x_992_);
v___x_994_ = l_Lean_Runtime_Big_ofUInt64(v___x_993_);
v___y_980_ = v___x_994_;
goto v___jp_979_;
}
v___jp_968_:
{
uint8_t v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_971_ = l_Lean_Runtime_Big_cmp(v___y_969_, v___y_970_);
lean_dec_ref(v___y_970_);
lean_dec_ref(v___y_969_);
v___x_972_ = lean_box(v___x_971_);
v___x_973_ = lean_obj_tag_nat(v___x_972_);
lean_dec(v___x_972_);
v___x_974_ = lean_unsigned_to_nat(1u);
v___x_975_ = lean_nat_dec_eq(v___x_973_, v___x_974_);
return v___x_975_;
}
v___jp_979_:
{
lean_object* v___x_981_; uint8_t v___x_982_; 
lean_inc(v_b_967_);
v___x_981_ = lean_apply_1(v_isScalar_976_, v_b_967_);
v___x_982_ = lean_unbox(v___x_981_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; 
lean_dec_ref(v_unbox_977_);
v___x_983_ = lean_apply_1(v_toBig_978_, v_b_967_);
v___y_969_ = v___y_980_;
v___y_970_ = v___x_983_;
goto v___jp_968_;
}
else
{
lean_object* v___x_984_; size_t v___x_985_; uint64_t v___x_986_; lean_object* v___x_987_; 
lean_dec_ref(v_toBig_978_);
v___x_984_ = lean_apply_1(v_unbox_977_, v_b_967_);
v___x_985_ = lean_unbox_usize(v___x_984_);
lean_dec(v___x_984_);
v___x_986_ = lean_usize_to_uint64(v___x_985_);
v___x_987_ = l_Lean_Runtime_Big_ofUInt64(v___x_986_);
v___y_969_ = v___y_980_;
v___y_970_ = v___x_987_;
goto v___jp_968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natEq___boxed(lean_object* v_R_995_, lean_object* v_a_996_, lean_object* v_b_997_){
_start:
{
uint8_t v_res_998_; lean_object* v_r_999_; 
v_res_998_ = l_Lean_Runtime_NumRepr_natEq(v_R_995_, v_a_996_, v_b_997_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natLe(lean_object* v_R_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_){
_start:
{
lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v_isScalar_1013_; lean_object* v_unbox_1014_; lean_object* v_toBig_1015_; lean_object* v___y_1017_; lean_object* v___x_1025_; uint8_t v___x_1026_; 
v_isScalar_1013_ = lean_ctor_get(v_R_1000_, 0);
lean_inc_ref_n(v_isScalar_1013_, 2);
v_unbox_1014_ = lean_ctor_get(v_R_1000_, 1);
lean_inc_ref(v_unbox_1014_);
v_toBig_1015_ = lean_ctor_get(v_R_1000_, 3);
lean_inc_ref(v_toBig_1015_);
lean_dec_ref(v_R_1000_);
lean_inc(v_a_1001_);
v___x_1025_ = lean_apply_1(v_isScalar_1013_, v_a_1001_);
v___x_1026_ = lean_unbox(v___x_1025_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; 
lean_inc_ref(v_toBig_1015_);
v___x_1027_ = lean_apply_1(v_toBig_1015_, v_a_1001_);
v___y_1017_ = v___x_1027_;
goto v___jp_1016_;
}
else
{
lean_object* v___x_1028_; size_t v___x_1029_; uint64_t v___x_1030_; lean_object* v___x_1031_; 
lean_inc_ref(v_unbox_1014_);
v___x_1028_ = lean_apply_1(v_unbox_1014_, v_a_1001_);
v___x_1029_ = lean_unbox_usize(v___x_1028_);
lean_dec(v___x_1028_);
v___x_1030_ = lean_usize_to_uint64(v___x_1029_);
v___x_1031_ = l_Lean_Runtime_Big_ofUInt64(v___x_1030_);
v___y_1017_ = v___x_1031_;
goto v___jp_1016_;
}
v___jp_1003_:
{
uint8_t v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1006_ = l_Lean_Runtime_Big_cmp(v___y_1004_, v___y_1005_);
lean_dec_ref(v___y_1005_);
lean_dec_ref(v___y_1004_);
v___x_1007_ = lean_box(v___x_1006_);
v___x_1008_ = lean_obj_tag_nat(v___x_1007_);
lean_dec(v___x_1007_);
v___x_1009_ = lean_unsigned_to_nat(2u);
v___x_1010_ = lean_nat_dec_eq(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
uint8_t v___x_1011_; 
v___x_1011_ = 1;
return v___x_1011_;
}
else
{
uint8_t v___x_1012_; 
v___x_1012_ = 0;
return v___x_1012_;
}
}
v___jp_1016_:
{
lean_object* v___x_1018_; uint8_t v___x_1019_; 
lean_inc(v_b_1002_);
v___x_1018_ = lean_apply_1(v_isScalar_1013_, v_b_1002_);
v___x_1019_ = lean_unbox(v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
lean_dec_ref(v_unbox_1014_);
v___x_1020_ = lean_apply_1(v_toBig_1015_, v_b_1002_);
v___y_1004_ = v___y_1017_;
v___y_1005_ = v___x_1020_;
goto v___jp_1003_;
}
else
{
lean_object* v___x_1021_; size_t v___x_1022_; uint64_t v___x_1023_; lean_object* v___x_1024_; 
lean_dec_ref(v_toBig_1015_);
v___x_1021_ = lean_apply_1(v_unbox_1014_, v_b_1002_);
v___x_1022_ = lean_unbox_usize(v___x_1021_);
lean_dec(v___x_1021_);
v___x_1023_ = lean_usize_to_uint64(v___x_1022_);
v___x_1024_ = l_Lean_Runtime_Big_ofUInt64(v___x_1023_);
v___y_1004_ = v___y_1017_;
v___y_1005_ = v___x_1024_;
goto v___jp_1003_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLe___boxed(lean_object* v_R_1032_, lean_object* v_a_1033_, lean_object* v_b_1034_){
_start:
{
uint8_t v_res_1035_; lean_object* v_r_1036_; 
v_res_1035_ = l_Lean_Runtime_NumRepr_natLe(v_R_1032_, v_a_1033_, v_b_1034_);
v_r_1036_ = lean_box(v_res_1035_);
return v_r_1036_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_natLt(lean_object* v_R_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_){
_start:
{
lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v_isScalar_1048_; lean_object* v_unbox_1049_; lean_object* v_toBig_1050_; lean_object* v___y_1052_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v_isScalar_1048_ = lean_ctor_get(v_R_1037_, 0);
lean_inc_ref_n(v_isScalar_1048_, 2);
v_unbox_1049_ = lean_ctor_get(v_R_1037_, 1);
lean_inc_ref(v_unbox_1049_);
v_toBig_1050_ = lean_ctor_get(v_R_1037_, 3);
lean_inc_ref(v_toBig_1050_);
lean_dec_ref(v_R_1037_);
lean_inc(v_a_1038_);
v___x_1060_ = lean_apply_1(v_isScalar_1048_, v_a_1038_);
v___x_1061_ = lean_unbox(v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; 
lean_inc_ref(v_toBig_1050_);
v___x_1062_ = lean_apply_1(v_toBig_1050_, v_a_1038_);
v___y_1052_ = v___x_1062_;
goto v___jp_1051_;
}
else
{
lean_object* v___x_1063_; size_t v___x_1064_; uint64_t v___x_1065_; lean_object* v___x_1066_; 
lean_inc_ref(v_unbox_1049_);
v___x_1063_ = lean_apply_1(v_unbox_1049_, v_a_1038_);
v___x_1064_ = lean_unbox_usize(v___x_1063_);
lean_dec(v___x_1063_);
v___x_1065_ = lean_usize_to_uint64(v___x_1064_);
v___x_1066_ = l_Lean_Runtime_Big_ofUInt64(v___x_1065_);
v___y_1052_ = v___x_1066_;
goto v___jp_1051_;
}
v___jp_1040_:
{
uint8_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1043_ = l_Lean_Runtime_Big_cmp(v___y_1041_, v___y_1042_);
lean_dec_ref(v___y_1042_);
lean_dec_ref(v___y_1041_);
v___x_1044_ = lean_box(v___x_1043_);
v___x_1045_ = lean_obj_tag_nat(v___x_1044_);
lean_dec(v___x_1044_);
v___x_1046_ = lean_unsigned_to_nat(0u);
v___x_1047_ = lean_nat_dec_eq(v___x_1045_, v___x_1046_);
return v___x_1047_;
}
v___jp_1051_:
{
lean_object* v___x_1053_; uint8_t v___x_1054_; 
lean_inc(v_b_1039_);
v___x_1053_ = lean_apply_1(v_isScalar_1048_, v_b_1039_);
v___x_1054_ = lean_unbox(v___x_1053_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1055_; 
lean_dec_ref(v_unbox_1049_);
v___x_1055_ = lean_apply_1(v_toBig_1050_, v_b_1039_);
v___y_1041_ = v___y_1052_;
v___y_1042_ = v___x_1055_;
goto v___jp_1040_;
}
else
{
lean_object* v___x_1056_; size_t v___x_1057_; uint64_t v___x_1058_; lean_object* v___x_1059_; 
lean_dec_ref(v_toBig_1050_);
v___x_1056_ = lean_apply_1(v_unbox_1049_, v_b_1039_);
v___x_1057_ = lean_unbox_usize(v___x_1056_);
lean_dec(v___x_1056_);
v___x_1058_ = lean_usize_to_uint64(v___x_1057_);
v___x_1059_ = l_Lean_Runtime_Big_ofUInt64(v___x_1058_);
v___y_1041_ = v___y_1052_;
v___y_1042_ = v___x_1059_;
goto v___jp_1040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLt___boxed(lean_object* v_R_1067_, lean_object* v_a_1068_, lean_object* v_b_1069_){
_start:
{
uint8_t v_res_1070_; lean_object* v_r_1071_; 
v_res_1070_ = l_Lean_Runtime_NumRepr_natLt(v_R_1067_, v_a_1068_, v_b_1069_);
v_r_1071_ = lean_box(v_res_1070_);
return v_r_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLand(lean_object* v_R_1072_, lean_object* v_a_1073_, lean_object* v_b_1074_){
_start:
{
lean_object* v_isScalar_1075_; lean_object* v_unbox_1076_; lean_object* v_box_1077_; lean_object* v_toBig_1078_; lean_object* v_ofBig_1079_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1100_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v_isScalar_1075_ = lean_ctor_get(v_R_1072_, 0);
lean_inc_ref_n(v_isScalar_1075_, 2);
v_unbox_1076_ = lean_ctor_get(v_R_1072_, 1);
lean_inc_ref(v_unbox_1076_);
v_box_1077_ = lean_ctor_get(v_R_1072_, 2);
lean_inc_ref(v_box_1077_);
v_toBig_1078_ = lean_ctor_get(v_R_1072_, 3);
lean_inc_ref(v_toBig_1078_);
v_ofBig_1079_ = lean_ctor_get(v_R_1072_, 4);
lean_inc_ref(v_ofBig_1079_);
lean_dec_ref(v_R_1072_);
lean_inc(v_a_1073_);
v___x_1108_ = lean_apply_1(v_isScalar_1075_, v_a_1073_);
v___x_1109_ = lean_unbox(v___x_1108_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; 
lean_inc_ref(v_toBig_1078_);
v___x_1110_ = lean_apply_1(v_toBig_1078_, v_a_1073_);
v___y_1100_ = v___x_1110_;
goto v___jp_1099_;
}
else
{
lean_object* v___x_1111_; size_t v___x_1112_; uint64_t v___x_1113_; lean_object* v___x_1114_; 
lean_inc_ref(v_unbox_1076_);
v___x_1111_ = lean_apply_1(v_unbox_1076_, v_a_1073_);
v___x_1112_ = lean_unbox_usize(v___x_1111_);
lean_dec(v___x_1111_);
v___x_1113_ = lean_usize_to_uint64(v___x_1112_);
v___x_1114_ = l_Lean_Runtime_Big_ofUInt64(v___x_1113_);
v___y_1100_ = v___x_1114_;
goto v___jp_1099_;
}
v___jp_1080_:
{
lean_object* v___x_1083_; size_t v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; size_t v___x_1087_; uint8_t v___x_1088_; 
v___x_1083_ = l_Lean_Runtime_Big_land(v___y_1081_, v___y_1082_);
lean_dec_ref(v___y_1082_);
lean_dec_ref(v___y_1081_);
v___x_1084_ = lean_sarray_size(v___x_1083_);
v___x_1085_ = ((size_t)3ULL);
v___x_1086_ = lean_usize_shift_right(v___x_1084_, v___x_1085_);
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_dec_le(v___x_1086_, v___x_1087_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; 
lean_dec_ref(v_box_1077_);
v___x_1089_ = lean_apply_1(v_ofBig_1079_, v___x_1083_);
return v___x_1089_;
}
else
{
uint64_t v_v_1090_; size_t v___x_1091_; size_t v___x_1092_; uint64_t v___x_1093_; uint8_t v___x_1094_; 
v_v_1090_ = l_Lean_Runtime_Big_low64(v___x_1083_);
v___x_1091_ = ((size_t)18446744073709551615ULL);
v___x_1092_ = lean_usize_shift_right(v___x_1091_, v___x_1087_);
v___x_1093_ = lean_usize_to_uint64(v___x_1092_);
v___x_1094_ = lean_uint64_dec_le(v_v_1090_, v___x_1093_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; 
lean_dec_ref(v_box_1077_);
v___x_1095_ = lean_apply_1(v_ofBig_1079_, v___x_1083_);
return v___x_1095_;
}
else
{
size_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec_ref(v___x_1083_);
lean_dec_ref(v_ofBig_1079_);
v___x_1096_ = lean_uint64_to_usize(v_v_1090_);
v___x_1097_ = lean_box_usize(v___x_1096_);
v___x_1098_ = lean_apply_1(v_box_1077_, v___x_1097_);
return v___x_1098_;
}
}
}
v___jp_1099_:
{
lean_object* v___x_1101_; uint8_t v___x_1102_; 
lean_inc(v_b_1074_);
v___x_1101_ = lean_apply_1(v_isScalar_1075_, v_b_1074_);
v___x_1102_ = lean_unbox(v___x_1101_);
if (v___x_1102_ == 0)
{
lean_object* v___x_1103_; 
lean_dec_ref(v_unbox_1076_);
v___x_1103_ = lean_apply_1(v_toBig_1078_, v_b_1074_);
v___y_1081_ = v___y_1100_;
v___y_1082_ = v___x_1103_;
goto v___jp_1080_;
}
else
{
lean_object* v___x_1104_; size_t v___x_1105_; uint64_t v___x_1106_; lean_object* v___x_1107_; 
lean_dec_ref(v_toBig_1078_);
v___x_1104_ = lean_apply_1(v_unbox_1076_, v_b_1074_);
v___x_1105_ = lean_unbox_usize(v___x_1104_);
lean_dec(v___x_1104_);
v___x_1106_ = lean_usize_to_uint64(v___x_1105_);
v___x_1107_ = l_Lean_Runtime_Big_ofUInt64(v___x_1106_);
v___y_1081_ = v___y_1100_;
v___y_1082_ = v___x_1107_;
goto v___jp_1080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLor(lean_object* v_R_1115_, lean_object* v_a_1116_, lean_object* v_b_1117_){
_start:
{
lean_object* v_isScalar_1118_; lean_object* v_unbox_1119_; lean_object* v_box_1120_; lean_object* v_toBig_1121_; lean_object* v_ofBig_1122_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1143_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v_isScalar_1118_ = lean_ctor_get(v_R_1115_, 0);
lean_inc_ref_n(v_isScalar_1118_, 2);
v_unbox_1119_ = lean_ctor_get(v_R_1115_, 1);
lean_inc_ref(v_unbox_1119_);
v_box_1120_ = lean_ctor_get(v_R_1115_, 2);
lean_inc_ref(v_box_1120_);
v_toBig_1121_ = lean_ctor_get(v_R_1115_, 3);
lean_inc_ref(v_toBig_1121_);
v_ofBig_1122_ = lean_ctor_get(v_R_1115_, 4);
lean_inc_ref(v_ofBig_1122_);
lean_dec_ref(v_R_1115_);
lean_inc(v_a_1116_);
v___x_1151_ = lean_apply_1(v_isScalar_1118_, v_a_1116_);
v___x_1152_ = lean_unbox(v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_inc_ref(v_toBig_1121_);
v___x_1153_ = lean_apply_1(v_toBig_1121_, v_a_1116_);
v___y_1143_ = v___x_1153_;
goto v___jp_1142_;
}
else
{
lean_object* v___x_1154_; size_t v___x_1155_; uint64_t v___x_1156_; lean_object* v___x_1157_; 
lean_inc_ref(v_unbox_1119_);
v___x_1154_ = lean_apply_1(v_unbox_1119_, v_a_1116_);
v___x_1155_ = lean_unbox_usize(v___x_1154_);
lean_dec(v___x_1154_);
v___x_1156_ = lean_usize_to_uint64(v___x_1155_);
v___x_1157_ = l_Lean_Runtime_Big_ofUInt64(v___x_1156_);
v___y_1143_ = v___x_1157_;
goto v___jp_1142_;
}
v___jp_1123_:
{
lean_object* v___x_1126_; size_t v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; size_t v___x_1130_; uint8_t v___x_1131_; 
v___x_1126_ = l_Lean_Runtime_Big_lor(v___y_1124_, v___y_1125_);
lean_dec_ref(v___y_1125_);
lean_dec_ref(v___y_1124_);
v___x_1127_ = lean_sarray_size(v___x_1126_);
v___x_1128_ = ((size_t)3ULL);
v___x_1129_ = lean_usize_shift_right(v___x_1127_, v___x_1128_);
v___x_1130_ = ((size_t)1ULL);
v___x_1131_ = lean_usize_dec_le(v___x_1129_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
lean_dec_ref(v_box_1120_);
v___x_1132_ = lean_apply_1(v_ofBig_1122_, v___x_1126_);
return v___x_1132_;
}
else
{
uint64_t v_v_1133_; size_t v___x_1134_; size_t v___x_1135_; uint64_t v___x_1136_; uint8_t v___x_1137_; 
v_v_1133_ = l_Lean_Runtime_Big_low64(v___x_1126_);
v___x_1134_ = ((size_t)18446744073709551615ULL);
v___x_1135_ = lean_usize_shift_right(v___x_1134_, v___x_1130_);
v___x_1136_ = lean_usize_to_uint64(v___x_1135_);
v___x_1137_ = lean_uint64_dec_le(v_v_1133_, v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; 
lean_dec_ref(v_box_1120_);
v___x_1138_ = lean_apply_1(v_ofBig_1122_, v___x_1126_);
return v___x_1138_;
}
else
{
size_t v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
lean_dec_ref(v___x_1126_);
lean_dec_ref(v_ofBig_1122_);
v___x_1139_ = lean_uint64_to_usize(v_v_1133_);
v___x_1140_ = lean_box_usize(v___x_1139_);
v___x_1141_ = lean_apply_1(v_box_1120_, v___x_1140_);
return v___x_1141_;
}
}
}
v___jp_1142_:
{
lean_object* v___x_1144_; uint8_t v___x_1145_; 
lean_inc(v_b_1117_);
v___x_1144_ = lean_apply_1(v_isScalar_1118_, v_b_1117_);
v___x_1145_ = lean_unbox(v___x_1144_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; 
lean_dec_ref(v_unbox_1119_);
v___x_1146_ = lean_apply_1(v_toBig_1121_, v_b_1117_);
v___y_1124_ = v___y_1143_;
v___y_1125_ = v___x_1146_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1147_; size_t v___x_1148_; uint64_t v___x_1149_; lean_object* v___x_1150_; 
lean_dec_ref(v_toBig_1121_);
v___x_1147_ = lean_apply_1(v_unbox_1119_, v_b_1117_);
v___x_1148_ = lean_unbox_usize(v___x_1147_);
lean_dec(v___x_1147_);
v___x_1149_ = lean_usize_to_uint64(v___x_1148_);
v___x_1150_ = l_Lean_Runtime_Big_ofUInt64(v___x_1149_);
v___y_1124_ = v___y_1143_;
v___y_1125_ = v___x_1150_;
goto v___jp_1123_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natXor(lean_object* v_R_1158_, lean_object* v_a_1159_, lean_object* v_b_1160_){
_start:
{
lean_object* v_isScalar_1161_; lean_object* v_unbox_1162_; lean_object* v_box_1163_; lean_object* v_toBig_1164_; lean_object* v_ofBig_1165_; lean_object* v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1186_; lean_object* v___x_1194_; uint8_t v___x_1195_; 
v_isScalar_1161_ = lean_ctor_get(v_R_1158_, 0);
lean_inc_ref_n(v_isScalar_1161_, 2);
v_unbox_1162_ = lean_ctor_get(v_R_1158_, 1);
lean_inc_ref(v_unbox_1162_);
v_box_1163_ = lean_ctor_get(v_R_1158_, 2);
lean_inc_ref(v_box_1163_);
v_toBig_1164_ = lean_ctor_get(v_R_1158_, 3);
lean_inc_ref(v_toBig_1164_);
v_ofBig_1165_ = lean_ctor_get(v_R_1158_, 4);
lean_inc_ref(v_ofBig_1165_);
lean_dec_ref(v_R_1158_);
lean_inc(v_a_1159_);
v___x_1194_ = lean_apply_1(v_isScalar_1161_, v_a_1159_);
v___x_1195_ = lean_unbox(v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; 
lean_inc_ref(v_toBig_1164_);
v___x_1196_ = lean_apply_1(v_toBig_1164_, v_a_1159_);
v___y_1186_ = v___x_1196_;
goto v___jp_1185_;
}
else
{
lean_object* v___x_1197_; size_t v___x_1198_; uint64_t v___x_1199_; lean_object* v___x_1200_; 
lean_inc_ref(v_unbox_1162_);
v___x_1197_ = lean_apply_1(v_unbox_1162_, v_a_1159_);
v___x_1198_ = lean_unbox_usize(v___x_1197_);
lean_dec(v___x_1197_);
v___x_1199_ = lean_usize_to_uint64(v___x_1198_);
v___x_1200_ = l_Lean_Runtime_Big_ofUInt64(v___x_1199_);
v___y_1186_ = v___x_1200_;
goto v___jp_1185_;
}
v___jp_1166_:
{
lean_object* v___x_1169_; size_t v___x_1170_; size_t v___x_1171_; size_t v___x_1172_; size_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1169_ = l_Lean_Runtime_Big_xor(v___y_1167_, v___y_1168_);
lean_dec_ref(v___y_1168_);
lean_dec_ref(v___y_1167_);
v___x_1170_ = lean_sarray_size(v___x_1169_);
v___x_1171_ = ((size_t)3ULL);
v___x_1172_ = lean_usize_shift_right(v___x_1170_, v___x_1171_);
v___x_1173_ = ((size_t)1ULL);
v___x_1174_ = lean_usize_dec_le(v___x_1172_, v___x_1173_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; 
lean_dec_ref(v_box_1163_);
v___x_1175_ = lean_apply_1(v_ofBig_1165_, v___x_1169_);
return v___x_1175_;
}
else
{
uint64_t v_v_1176_; size_t v___x_1177_; size_t v___x_1178_; uint64_t v___x_1179_; uint8_t v___x_1180_; 
v_v_1176_ = l_Lean_Runtime_Big_low64(v___x_1169_);
v___x_1177_ = ((size_t)18446744073709551615ULL);
v___x_1178_ = lean_usize_shift_right(v___x_1177_, v___x_1173_);
v___x_1179_ = lean_usize_to_uint64(v___x_1178_);
v___x_1180_ = lean_uint64_dec_le(v_v_1176_, v___x_1179_);
if (v___x_1180_ == 0)
{
lean_object* v___x_1181_; 
lean_dec_ref(v_box_1163_);
v___x_1181_ = lean_apply_1(v_ofBig_1165_, v___x_1169_);
return v___x_1181_;
}
else
{
size_t v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
lean_dec_ref(v___x_1169_);
lean_dec_ref(v_ofBig_1165_);
v___x_1182_ = lean_uint64_to_usize(v_v_1176_);
v___x_1183_ = lean_box_usize(v___x_1182_);
v___x_1184_ = lean_apply_1(v_box_1163_, v___x_1183_);
return v___x_1184_;
}
}
}
v___jp_1185_:
{
lean_object* v___x_1187_; uint8_t v___x_1188_; 
lean_inc(v_b_1160_);
v___x_1187_ = lean_apply_1(v_isScalar_1161_, v_b_1160_);
v___x_1188_ = lean_unbox(v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; 
lean_dec_ref(v_unbox_1162_);
v___x_1189_ = lean_apply_1(v_toBig_1164_, v_b_1160_);
v___y_1167_ = v___y_1186_;
v___y_1168_ = v___x_1189_;
goto v___jp_1166_;
}
else
{
lean_object* v___x_1190_; size_t v___x_1191_; uint64_t v___x_1192_; lean_object* v___x_1193_; 
lean_dec_ref(v_toBig_1164_);
v___x_1190_ = lean_apply_1(v_unbox_1162_, v_b_1160_);
v___x_1191_ = lean_unbox_usize(v___x_1190_);
lean_dec(v___x_1190_);
v___x_1192_ = lean_usize_to_uint64(v___x_1191_);
v___x_1193_ = l_Lean_Runtime_Big_ofUInt64(v___x_1192_);
v___y_1167_ = v___y_1186_;
v___y_1168_ = v___x_1193_;
goto v___jp_1166_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natShiftLeft(lean_object* v_R_1201_, lean_object* v_a_1202_, lean_object* v_b_1203_){
_start:
{
lean_object* v_isScalar_1204_; lean_object* v_unbox_1205_; lean_object* v_box_1206_; lean_object* v_toBig_1207_; lean_object* v_ofBig_1208_; lean_object* v_exponentTooBig_1209_; lean_object* v___y_1215_; uint8_t v___y_1235_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v_isScalar_1204_ = lean_ctor_get(v_R_1201_, 0);
lean_inc_ref_n(v_isScalar_1204_, 2);
v_unbox_1205_ = lean_ctor_get(v_R_1201_, 1);
lean_inc_ref(v_unbox_1205_);
v_box_1206_ = lean_ctor_get(v_R_1201_, 2);
lean_inc_ref(v_box_1206_);
v_toBig_1207_ = lean_ctor_get(v_R_1201_, 3);
lean_inc_ref(v_toBig_1207_);
v_ofBig_1208_ = lean_ctor_get(v_R_1201_, 4);
lean_inc_ref(v_ofBig_1208_);
v_exponentTooBig_1209_ = lean_ctor_get(v_R_1201_, 10);
lean_inc_ref(v_exponentTooBig_1209_);
lean_dec_ref(v_R_1201_);
lean_inc(v_a_1202_);
v___x_1249_ = lean_apply_1(v_isScalar_1204_, v_a_1202_);
v___x_1250_ = lean_unbox(v___x_1249_);
if (v___x_1250_ == 0)
{
uint8_t v___x_1251_; 
v___x_1251_ = lean_unbox(v___x_1249_);
v___y_1235_ = v___x_1251_;
goto v___jp_1234_;
}
else
{
lean_object* v___x_1252_; size_t v___x_1253_; size_t v___x_1254_; uint8_t v___x_1255_; 
lean_inc_ref(v_unbox_1205_);
lean_inc(v_a_1202_);
v___x_1252_ = lean_apply_1(v_unbox_1205_, v_a_1202_);
v___x_1253_ = ((size_t)0ULL);
v___x_1254_ = lean_unbox_usize(v___x_1252_);
lean_dec(v___x_1252_);
v___x_1255_ = lean_usize_dec_eq(v___x_1254_, v___x_1253_);
if (v___x_1255_ == 0)
{
v___y_1235_ = v___x_1255_;
goto v___jp_1234_;
}
else
{
lean_object* v___x_1256_; lean_object* v___x_1257_; 
lean_dec_ref(v_exponentTooBig_1209_);
lean_dec_ref(v_ofBig_1208_);
lean_dec_ref(v_toBig_1207_);
lean_dec_ref(v_unbox_1205_);
lean_dec_ref(v_isScalar_1204_);
lean_dec(v_b_1203_);
lean_dec(v_a_1202_);
v___x_1256_ = ((lean_object*)(l_Lean_Runtime_NumRepr_natDiv___boxed__const__1));
v___x_1257_ = lean_apply_1(v_box_1206_, v___x_1256_);
return v___x_1257_;
}
}
v___jp_1210_:
{
uint8_t v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1211_ = 0;
v___x_1212_ = lean_box(v___x_1211_);
v___x_1213_ = lean_apply_1(v_exponentTooBig_1209_, v___x_1212_);
return v___x_1213_;
}
v___jp_1214_:
{
lean_object* v___x_1216_; size_t v___x_1217_; lean_object* v___x_1218_; size_t v___x_1219_; size_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; uint8_t v___x_1223_; 
v___x_1216_ = lean_apply_1(v_unbox_1205_, v_b_1203_);
v___x_1217_ = lean_unbox_usize(v___x_1216_);
lean_dec(v___x_1216_);
v___x_1218_ = l_Lean_Runtime_Big_shiftLeft(v___y_1215_, v___x_1217_);
lean_dec_ref(v___y_1215_);
v___x_1219_ = lean_sarray_size(v___x_1218_);
v___x_1220_ = ((size_t)3ULL);
v___x_1221_ = lean_usize_shift_right(v___x_1219_, v___x_1220_);
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_dec_le(v___x_1221_, v___x_1222_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; 
lean_dec_ref(v_box_1206_);
v___x_1224_ = lean_apply_1(v_ofBig_1208_, v___x_1218_);
return v___x_1224_;
}
else
{
uint64_t v_v_1225_; size_t v___x_1226_; size_t v___x_1227_; uint64_t v___x_1228_; uint8_t v___x_1229_; 
v_v_1225_ = l_Lean_Runtime_Big_low64(v___x_1218_);
v___x_1226_ = ((size_t)18446744073709551615ULL);
v___x_1227_ = lean_usize_shift_right(v___x_1226_, v___x_1222_);
v___x_1228_ = lean_usize_to_uint64(v___x_1227_);
v___x_1229_ = lean_uint64_dec_le(v_v_1225_, v___x_1228_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; 
lean_dec_ref(v_box_1206_);
v___x_1230_ = lean_apply_1(v_ofBig_1208_, v___x_1218_);
return v___x_1230_;
}
else
{
size_t v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_dec_ref(v___x_1218_);
lean_dec_ref(v_ofBig_1208_);
v___x_1231_ = lean_uint64_to_usize(v_v_1225_);
v___x_1232_ = lean_box_usize(v___x_1231_);
v___x_1233_ = lean_apply_1(v_box_1206_, v___x_1232_);
return v___x_1233_;
}
}
}
v___jp_1234_:
{
lean_object* v___x_1236_; uint8_t v___x_1237_; 
lean_inc_ref(v_isScalar_1204_);
lean_inc(v_b_1203_);
v___x_1236_ = lean_apply_1(v_isScalar_1204_, v_b_1203_);
v___x_1237_ = lean_unbox(v___x_1236_);
if (v___x_1237_ == 0)
{
lean_dec_ref(v_ofBig_1208_);
lean_dec_ref(v_toBig_1207_);
lean_dec_ref(v_box_1206_);
lean_dec_ref(v_unbox_1205_);
lean_dec_ref(v_isScalar_1204_);
lean_dec(v_b_1203_);
lean_dec(v_a_1202_);
goto v___jp_1210_;
}
else
{
if (v___y_1235_ == 0)
{
size_t v___x_1238_; lean_object* v___x_1239_; size_t v___x_1240_; uint8_t v___x_1241_; 
v___x_1238_ = ((size_t)4294967295ULL);
lean_inc_ref(v_unbox_1205_);
lean_inc(v_b_1203_);
v___x_1239_ = lean_apply_1(v_unbox_1205_, v_b_1203_);
v___x_1240_ = lean_unbox_usize(v___x_1239_);
lean_dec(v___x_1239_);
v___x_1241_ = lean_usize_dec_lt(v___x_1238_, v___x_1240_);
if (v___x_1241_ == 0)
{
lean_object* v___x_1242_; uint8_t v___x_1243_; 
lean_dec_ref(v_exponentTooBig_1209_);
lean_inc(v_a_1202_);
v___x_1242_ = lean_apply_1(v_isScalar_1204_, v_a_1202_);
v___x_1243_ = lean_unbox(v___x_1242_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_apply_1(v_toBig_1207_, v_a_1202_);
v___y_1215_ = v___x_1244_;
goto v___jp_1214_;
}
else
{
lean_object* v___x_1245_; size_t v___x_1246_; uint64_t v___x_1247_; lean_object* v___x_1248_; 
lean_dec_ref(v_toBig_1207_);
lean_inc_ref(v_unbox_1205_);
v___x_1245_ = lean_apply_1(v_unbox_1205_, v_a_1202_);
v___x_1246_ = lean_unbox_usize(v___x_1245_);
lean_dec(v___x_1245_);
v___x_1247_ = lean_usize_to_uint64(v___x_1246_);
v___x_1248_ = l_Lean_Runtime_Big_ofUInt64(v___x_1247_);
v___y_1215_ = v___x_1248_;
goto v___jp_1214_;
}
}
else
{
lean_dec_ref(v_ofBig_1208_);
lean_dec_ref(v_toBig_1207_);
lean_dec_ref(v_box_1206_);
lean_dec_ref(v_unbox_1205_);
lean_dec_ref(v_isScalar_1204_);
lean_dec(v_b_1203_);
lean_dec(v_a_1202_);
goto v___jp_1210_;
}
}
else
{
lean_dec_ref(v_ofBig_1208_);
lean_dec_ref(v_toBig_1207_);
lean_dec_ref(v_box_1206_);
lean_dec_ref(v_unbox_1205_);
lean_dec_ref(v_isScalar_1204_);
lean_dec(v_b_1203_);
lean_dec(v_a_1202_);
goto v___jp_1210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natShiftRight(lean_object* v_R_1258_, lean_object* v_a_1259_, lean_object* v_b_1260_){
_start:
{
lean_object* v_isScalar_1261_; lean_object* v_unbox_1262_; lean_object* v_box_1263_; lean_object* v_toBig_1264_; lean_object* v_ofBig_1265_; lean_object* v___y_1267_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v_isScalar_1261_ = lean_ctor_get(v_R_1258_, 0);
lean_inc_ref_n(v_isScalar_1261_, 2);
v_unbox_1262_ = lean_ctor_get(v_R_1258_, 1);
lean_inc_ref(v_unbox_1262_);
v_box_1263_ = lean_ctor_get(v_R_1258_, 2);
lean_inc_ref(v_box_1263_);
v_toBig_1264_ = lean_ctor_get(v_R_1258_, 3);
lean_inc_ref(v_toBig_1264_);
v_ofBig_1265_ = lean_ctor_get(v_R_1258_, 4);
lean_inc_ref(v_ofBig_1265_);
lean_dec_ref(v_R_1258_);
lean_inc(v_b_1260_);
v___x_1286_ = lean_apply_1(v_isScalar_1261_, v_b_1260_);
v___x_1287_ = lean_unbox(v___x_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
lean_dec_ref(v_ofBig_1265_);
lean_dec_ref(v_toBig_1264_);
lean_dec_ref(v_unbox_1262_);
lean_dec_ref(v_isScalar_1261_);
lean_dec(v_b_1260_);
lean_dec(v_a_1259_);
v___x_1288_ = ((lean_object*)(l_Lean_Runtime_NumRepr_natDiv___boxed__const__1));
v___x_1289_ = lean_apply_1(v_box_1263_, v___x_1288_);
return v___x_1289_;
}
else
{
lean_object* v___x_1290_; uint8_t v___x_1291_; 
lean_inc(v_a_1259_);
v___x_1290_ = lean_apply_1(v_isScalar_1261_, v_a_1259_);
v___x_1291_ = lean_unbox(v___x_1290_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_apply_1(v_toBig_1264_, v_a_1259_);
v___y_1267_ = v___x_1292_;
goto v___jp_1266_;
}
else
{
lean_object* v___x_1293_; size_t v___x_1294_; uint64_t v___x_1295_; lean_object* v___x_1296_; 
lean_dec_ref(v_toBig_1264_);
lean_inc_ref(v_unbox_1262_);
v___x_1293_ = lean_apply_1(v_unbox_1262_, v_a_1259_);
v___x_1294_ = lean_unbox_usize(v___x_1293_);
lean_dec(v___x_1293_);
v___x_1295_ = lean_usize_to_uint64(v___x_1294_);
v___x_1296_ = l_Lean_Runtime_Big_ofUInt64(v___x_1295_);
v___y_1267_ = v___x_1296_;
goto v___jp_1266_;
}
}
v___jp_1266_:
{
lean_object* v___x_1268_; size_t v___x_1269_; lean_object* v___x_1270_; size_t v___x_1271_; size_t v___x_1272_; size_t v___x_1273_; size_t v___x_1274_; uint8_t v___x_1275_; 
v___x_1268_ = lean_apply_1(v_unbox_1262_, v_b_1260_);
v___x_1269_ = lean_unbox_usize(v___x_1268_);
lean_dec(v___x_1268_);
v___x_1270_ = l_Lean_Runtime_Big_shiftRight(v___y_1267_, v___x_1269_);
lean_dec_ref(v___y_1267_);
v___x_1271_ = lean_sarray_size(v___x_1270_);
v___x_1272_ = ((size_t)3ULL);
v___x_1273_ = lean_usize_shift_right(v___x_1271_, v___x_1272_);
v___x_1274_ = ((size_t)1ULL);
v___x_1275_ = lean_usize_dec_le(v___x_1273_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; 
lean_dec_ref(v_box_1263_);
v___x_1276_ = lean_apply_1(v_ofBig_1265_, v___x_1270_);
return v___x_1276_;
}
else
{
uint64_t v_v_1277_; size_t v___x_1278_; size_t v___x_1279_; uint64_t v___x_1280_; uint8_t v___x_1281_; 
v_v_1277_ = l_Lean_Runtime_Big_low64(v___x_1270_);
v___x_1278_ = ((size_t)18446744073709551615ULL);
v___x_1279_ = lean_usize_shift_right(v___x_1278_, v___x_1274_);
v___x_1280_ = lean_usize_to_uint64(v___x_1279_);
v___x_1281_ = lean_uint64_dec_le(v_v_1277_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; 
lean_dec_ref(v_box_1263_);
v___x_1282_ = lean_apply_1(v_ofBig_1265_, v___x_1270_);
return v___x_1282_;
}
else
{
size_t v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
lean_dec_ref(v___x_1270_);
lean_dec_ref(v_ofBig_1265_);
v___x_1283_ = lean_uint64_to_usize(v_v_1277_);
v___x_1284_ = lean_box_usize(v___x_1283_);
v___x_1285_ = lean_apply_1(v_box_1263_, v___x_1284_);
return v___x_1285_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natPow(lean_object* v_R_1297_, lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
lean_object* v_isScalar_1300_; lean_object* v_unbox_1301_; lean_object* v_box_1302_; lean_object* v_toBig_1303_; lean_object* v_ofBig_1304_; lean_object* v_exponentTooBig_1305_; lean_object* v___x_1317_; uint8_t v___x_1318_; 
v_isScalar_1300_ = lean_ctor_get(v_R_1297_, 0);
lean_inc_ref_n(v_isScalar_1300_, 2);
v_unbox_1301_ = lean_ctor_get(v_R_1297_, 1);
lean_inc_ref(v_unbox_1301_);
v_box_1302_ = lean_ctor_get(v_R_1297_, 2);
lean_inc_ref(v_box_1302_);
v_toBig_1303_ = lean_ctor_get(v_R_1297_, 3);
lean_inc_ref(v_toBig_1303_);
v_ofBig_1304_ = lean_ctor_get(v_R_1297_, 4);
lean_inc_ref(v_ofBig_1304_);
v_exponentTooBig_1305_ = lean_ctor_get(v_R_1297_, 10);
lean_inc_ref(v_exponentTooBig_1305_);
lean_dec_ref(v_R_1297_);
lean_inc(v_b_1299_);
v___x_1317_ = lean_apply_1(v_isScalar_1300_, v_b_1299_);
v___x_1318_ = lean_unbox(v___x_1317_);
if (v___x_1318_ == 0)
{
lean_dec_ref(v_ofBig_1304_);
lean_dec_ref(v_toBig_1303_);
lean_dec_ref(v_box_1302_);
lean_dec(v_b_1299_);
goto v___jp_1310_;
}
else
{
size_t v___x_1319_; lean_object* v___x_1320_; size_t v___y_1322_; size_t v___y_1323_; lean_object* v___y_1344_; lean_object* v___y_1363_; size_t v___x_1380_; uint8_t v___x_1381_; 
v___x_1319_ = ((size_t)4294967295ULL);
lean_inc_ref(v_unbox_1301_);
v___x_1320_ = lean_apply_1(v_unbox_1301_, v_b_1299_);
v___x_1380_ = lean_unbox_usize(v___x_1320_);
v___x_1381_ = lean_usize_dec_lt(v___x_1319_, v___x_1380_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; uint8_t v___x_1383_; 
lean_inc(v_a_1298_);
v___x_1382_ = lean_apply_1(v_isScalar_1300_, v_a_1298_);
v___x_1383_ = lean_unbox(v___x_1382_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1384_; 
lean_dec_ref(v_unbox_1301_);
v___x_1384_ = lean_apply_1(v_toBig_1303_, v_a_1298_);
v___y_1363_ = v___x_1384_;
goto v___jp_1362_;
}
else
{
lean_object* v___x_1385_; size_t v___x_1386_; uint64_t v___x_1387_; lean_object* v___x_1388_; 
lean_dec_ref(v_toBig_1303_);
v___x_1385_ = lean_apply_1(v_unbox_1301_, v_a_1298_);
v___x_1386_ = lean_unbox_usize(v___x_1385_);
lean_dec(v___x_1385_);
v___x_1387_ = lean_usize_to_uint64(v___x_1386_);
v___x_1388_ = l_Lean_Runtime_Big_ofUInt64(v___x_1387_);
v___y_1363_ = v___x_1388_;
goto v___jp_1362_;
}
}
else
{
lean_dec(v___x_1320_);
lean_dec_ref(v_ofBig_1304_);
lean_dec_ref(v_toBig_1303_);
lean_dec_ref(v_box_1302_);
goto v___jp_1310_;
}
v___jp_1321_:
{
uint64_t v___x_1324_; lean_object* v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; lean_object* v___x_1328_; size_t v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; uint8_t v___x_1332_; 
v___x_1324_ = 1ULL;
v___x_1325_ = l_Lean_Runtime_Big_ofUInt64(v___x_1324_);
v___x_1326_ = lean_unbox_usize(v___x_1320_);
lean_dec(v___x_1320_);
v___x_1327_ = lean_usize_mul(v___y_1322_, v___x_1326_);
v___x_1328_ = l_Lean_Runtime_Big_shiftLeft(v___x_1325_, v___x_1327_);
lean_dec_ref(v___x_1325_);
v___x_1329_ = lean_sarray_size(v___x_1328_);
v___x_1330_ = lean_usize_shift_right(v___x_1329_, v___y_1323_);
v___x_1331_ = ((size_t)1ULL);
v___x_1332_ = lean_usize_dec_le(v___x_1330_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
lean_dec_ref(v_box_1302_);
v___x_1333_ = lean_apply_1(v_ofBig_1304_, v___x_1328_);
return v___x_1333_;
}
else
{
uint64_t v_v_1334_; size_t v___x_1335_; size_t v___x_1336_; uint64_t v___x_1337_; uint8_t v___x_1338_; 
v_v_1334_ = l_Lean_Runtime_Big_low64(v___x_1328_);
v___x_1335_ = ((size_t)18446744073709551615ULL);
v___x_1336_ = lean_usize_shift_right(v___x_1335_, v___x_1331_);
v___x_1337_ = lean_usize_to_uint64(v___x_1336_);
v___x_1338_ = lean_uint64_dec_le(v_v_1334_, v___x_1337_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; 
lean_dec_ref(v_box_1302_);
v___x_1339_ = lean_apply_1(v_ofBig_1304_, v___x_1328_);
return v___x_1339_;
}
else
{
size_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
lean_dec_ref(v___x_1328_);
lean_dec_ref(v_ofBig_1304_);
v___x_1340_ = lean_uint64_to_usize(v_v_1334_);
v___x_1341_ = lean_box_usize(v___x_1340_);
v___x_1342_ = lean_apply_1(v_box_1302_, v___x_1341_);
return v___x_1342_;
}
}
}
v___jp_1343_:
{
size_t v___x_1345_; lean_object* v___x_1346_; size_t v___x_1347_; size_t v___x_1348_; size_t v___x_1349_; size_t v___x_1350_; uint8_t v___x_1351_; 
v___x_1345_ = lean_unbox_usize(v___x_1320_);
lean_dec(v___x_1320_);
v___x_1346_ = l_Lean_Runtime_Big_pow(v___y_1344_, v___x_1345_);
v___x_1347_ = lean_sarray_size(v___x_1346_);
v___x_1348_ = ((size_t)3ULL);
v___x_1349_ = lean_usize_shift_right(v___x_1347_, v___x_1348_);
v___x_1350_ = ((size_t)1ULL);
v___x_1351_ = lean_usize_dec_le(v___x_1349_, v___x_1350_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; 
lean_dec_ref(v_box_1302_);
v___x_1352_ = lean_apply_1(v_ofBig_1304_, v___x_1346_);
return v___x_1352_;
}
else
{
uint64_t v_v_1353_; size_t v___x_1354_; size_t v___x_1355_; uint64_t v___x_1356_; uint8_t v___x_1357_; 
v_v_1353_ = l_Lean_Runtime_Big_low64(v___x_1346_);
v___x_1354_ = ((size_t)18446744073709551615ULL);
v___x_1355_ = lean_usize_shift_right(v___x_1354_, v___x_1350_);
v___x_1356_ = lean_usize_to_uint64(v___x_1355_);
v___x_1357_ = lean_uint64_dec_le(v_v_1353_, v___x_1356_);
if (v___x_1357_ == 0)
{
lean_object* v___x_1358_; 
lean_dec_ref(v_box_1302_);
v___x_1358_ = lean_apply_1(v_ofBig_1304_, v___x_1346_);
return v___x_1358_;
}
else
{
size_t v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
lean_dec_ref(v___x_1346_);
lean_dec_ref(v_ofBig_1304_);
v___x_1359_ = lean_uint64_to_usize(v_v_1353_);
v___x_1360_ = lean_box_usize(v___x_1359_);
v___x_1361_ = lean_apply_1(v_box_1302_, v___x_1360_);
return v___x_1361_;
}
}
}
v___jp_1362_:
{
size_t v___x_1364_; size_t v___x_1365_; size_t v___x_1366_; size_t v___x_1367_; uint8_t v___x_1368_; 
v___x_1364_ = lean_sarray_size(v___y_1363_);
v___x_1365_ = ((size_t)3ULL);
v___x_1366_ = lean_usize_shift_right(v___x_1364_, v___x_1365_);
v___x_1367_ = ((size_t)0ULL);
v___x_1368_ = lean_usize_dec_eq(v___x_1366_, v___x_1367_);
if (v___x_1368_ == 0)
{
size_t v___x_1369_; size_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1369_ = l_Lean_Runtime_Big_trailingZeros(v___y_1363_);
v___x_1370_ = l_Lean_Runtime_Big_log2(v___y_1363_);
v___x_1371_ = lean_usize_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_dec_ref(v_exponentTooBig_1305_);
v___y_1344_ = v___y_1363_;
goto v___jp_1343_;
}
else
{
uint8_t v___x_1372_; 
lean_dec_ref(v___y_1363_);
v___x_1372_ = lean_usize_dec_eq(v___x_1370_, v___x_1367_);
if (v___x_1372_ == 0)
{
size_t v___x_1373_; size_t v___x_1374_; size_t v___x_1375_; uint8_t v___x_1376_; 
v___x_1373_ = ((size_t)18446744073709551615ULL);
v___x_1374_ = lean_usize_div(v___x_1373_, v___x_1370_);
v___x_1375_ = lean_unbox_usize(v___x_1320_);
v___x_1376_ = lean_usize_dec_lt(v___x_1374_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_dec_ref(v_exponentTooBig_1305_);
v___y_1322_ = v___x_1370_;
v___y_1323_ = v___x_1365_;
goto v___jp_1321_;
}
else
{
uint8_t v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
lean_dec(v___x_1320_);
lean_dec_ref(v_ofBig_1304_);
lean_dec_ref(v_box_1302_);
v___x_1377_ = 1;
v___x_1378_ = lean_box(v___x_1377_);
v___x_1379_ = lean_apply_1(v_exponentTooBig_1305_, v___x_1378_);
return v___x_1379_;
}
}
else
{
lean_dec_ref(v_exponentTooBig_1305_);
v___y_1322_ = v___x_1370_;
v___y_1323_ = v___x_1365_;
goto v___jp_1321_;
}
}
}
else
{
lean_dec_ref(v_exponentTooBig_1305_);
v___y_1344_ = v___y_1363_;
goto v___jp_1343_;
}
}
}
v___jp_1306_:
{
uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1307_ = 1;
v___x_1308_ = lean_box(v___x_1307_);
v___x_1309_ = lean_apply_1(v_exponentTooBig_1305_, v___x_1308_);
return v___x_1309_;
}
v___jp_1310_:
{
lean_object* v___x_1311_; uint8_t v___x_1312_; 
lean_inc(v_a_1298_);
v___x_1311_ = lean_apply_1(v_isScalar_1300_, v_a_1298_);
v___x_1312_ = lean_unbox(v___x_1311_);
if (v___x_1312_ == 0)
{
lean_dec_ref(v_unbox_1301_);
lean_dec(v_a_1298_);
goto v___jp_1306_;
}
else
{
lean_object* v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; uint8_t v___x_1316_; 
lean_inc(v_a_1298_);
v___x_1313_ = lean_apply_1(v_unbox_1301_, v_a_1298_);
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_unbox_usize(v___x_1313_);
lean_dec(v___x_1313_);
v___x_1316_ = lean_usize_dec_le(v___x_1315_, v___x_1314_);
if (v___x_1316_ == 0)
{
lean_dec(v_a_1298_);
goto v___jp_1306_;
}
else
{
lean_dec_ref(v_exponentTooBig_1305_);
return v_a_1298_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natPowMod(lean_object* v_R_1389_, lean_object* v_pow_1390_, lean_object* v_b_1391_, lean_object* v_e_1392_, lean_object* v_m_1393_){
_start:
{
lean_object* v_isScalar_1394_; lean_object* v_unbox_1395_; lean_object* v_box_1396_; lean_object* v_toBig_1397_; lean_object* v_ofBig_1398_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1430_; lean_object* v___x_1455_; uint8_t v___x_1456_; 
v_isScalar_1394_ = lean_ctor_get(v_R_1389_, 0);
lean_inc_ref_n(v_isScalar_1394_, 2);
v_unbox_1395_ = lean_ctor_get(v_R_1389_, 1);
lean_inc_ref(v_unbox_1395_);
v_box_1396_ = lean_ctor_get(v_R_1389_, 2);
lean_inc_ref(v_box_1396_);
v_toBig_1397_ = lean_ctor_get(v_R_1389_, 3);
lean_inc_ref(v_toBig_1397_);
v_ofBig_1398_ = lean_ctor_get(v_R_1389_, 4);
lean_inc_ref(v_ofBig_1398_);
lean_dec_ref(v_R_1389_);
lean_inc(v_m_1393_);
v___x_1455_ = lean_apply_1(v_isScalar_1394_, v_m_1393_);
v___x_1456_ = lean_unbox(v___x_1455_);
if (v___x_1456_ == 0)
{
lean_dec_ref(v_pow_1390_);
goto v___jp_1446_;
}
else
{
lean_object* v___x_1457_; size_t v___x_1458_; size_t v___x_1459_; uint8_t v___x_1460_; 
lean_inc_ref(v_unbox_1395_);
lean_inc(v_m_1393_);
v___x_1457_ = lean_apply_1(v_unbox_1395_, v_m_1393_);
v___x_1458_ = ((size_t)0ULL);
v___x_1459_ = lean_unbox_usize(v___x_1457_);
lean_dec(v___x_1457_);
v___x_1460_ = lean_usize_dec_eq(v___x_1459_, v___x_1458_);
if (v___x_1460_ == 0)
{
lean_dec_ref(v_pow_1390_);
goto v___jp_1446_;
}
else
{
lean_object* v___x_1461_; 
lean_dec_ref(v_ofBig_1398_);
lean_dec_ref(v_toBig_1397_);
lean_dec_ref(v_box_1396_);
lean_dec_ref(v_unbox_1395_);
lean_dec_ref(v_isScalar_1394_);
lean_dec(v_m_1393_);
v___x_1461_ = lean_apply_2(v_pow_1390_, v_b_1391_, v_e_1392_);
return v___x_1461_;
}
}
v___jp_1399_:
{
lean_object* v___x_1403_; size_t v___x_1404_; size_t v___x_1405_; size_t v___x_1406_; size_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1403_ = l_Lean_Runtime_Big_powMod(v___y_1401_, v___y_1400_, v___y_1402_);
lean_dec_ref(v___y_1400_);
v___x_1404_ = lean_sarray_size(v___x_1403_);
v___x_1405_ = ((size_t)3ULL);
v___x_1406_ = lean_usize_shift_right(v___x_1404_, v___x_1405_);
v___x_1407_ = ((size_t)1ULL);
v___x_1408_ = lean_usize_dec_le(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; 
lean_dec_ref(v_box_1396_);
v___x_1409_ = lean_apply_1(v_ofBig_1398_, v___x_1403_);
return v___x_1409_;
}
else
{
uint64_t v_v_1410_; size_t v___x_1411_; size_t v___x_1412_; uint64_t v___x_1413_; uint8_t v___x_1414_; 
v_v_1410_ = l_Lean_Runtime_Big_low64(v___x_1403_);
v___x_1411_ = ((size_t)18446744073709551615ULL);
v___x_1412_ = lean_usize_shift_right(v___x_1411_, v___x_1407_);
v___x_1413_ = lean_usize_to_uint64(v___x_1412_);
v___x_1414_ = lean_uint64_dec_le(v_v_1410_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; 
lean_dec_ref(v_box_1396_);
v___x_1415_ = lean_apply_1(v_ofBig_1398_, v___x_1403_);
return v___x_1415_;
}
else
{
size_t v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_dec_ref(v___x_1403_);
lean_dec_ref(v_ofBig_1398_);
v___x_1416_ = lean_uint64_to_usize(v_v_1410_);
v___x_1417_ = lean_box_usize(v___x_1416_);
v___x_1418_ = lean_apply_1(v_box_1396_, v___x_1417_);
return v___x_1418_;
}
}
}
v___jp_1419_:
{
lean_object* v___x_1422_; uint8_t v___x_1423_; 
lean_inc(v_m_1393_);
v___x_1422_ = lean_apply_1(v_isScalar_1394_, v_m_1393_);
v___x_1423_ = lean_unbox(v___x_1422_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; 
lean_dec_ref(v_unbox_1395_);
v___x_1424_ = lean_apply_1(v_toBig_1397_, v_m_1393_);
v___y_1400_ = v___y_1421_;
v___y_1401_ = v___y_1420_;
v___y_1402_ = v___x_1424_;
goto v___jp_1399_;
}
else
{
lean_object* v___x_1425_; size_t v___x_1426_; uint64_t v___x_1427_; lean_object* v___x_1428_; 
lean_dec_ref(v_toBig_1397_);
v___x_1425_ = lean_apply_1(v_unbox_1395_, v_m_1393_);
v___x_1426_ = lean_unbox_usize(v___x_1425_);
lean_dec(v___x_1425_);
v___x_1427_ = lean_usize_to_uint64(v___x_1426_);
v___x_1428_ = l_Lean_Runtime_Big_ofUInt64(v___x_1427_);
v___y_1400_ = v___y_1421_;
v___y_1401_ = v___y_1420_;
v___y_1402_ = v___x_1428_;
goto v___jp_1399_;
}
}
v___jp_1429_:
{
lean_object* v___x_1431_; uint8_t v___x_1432_; 
lean_inc_ref(v_isScalar_1394_);
lean_inc(v_e_1392_);
v___x_1431_ = lean_apply_1(v_isScalar_1394_, v_e_1392_);
v___x_1432_ = lean_unbox(v___x_1431_);
if (v___x_1432_ == 0)
{
lean_object* v___x_1433_; 
lean_inc_ref(v_toBig_1397_);
v___x_1433_ = lean_apply_1(v_toBig_1397_, v_e_1392_);
v___y_1420_ = v___y_1430_;
v___y_1421_ = v___x_1433_;
goto v___jp_1419_;
}
else
{
lean_object* v___x_1434_; size_t v___x_1435_; uint64_t v___x_1436_; lean_object* v___x_1437_; 
lean_inc_ref(v_unbox_1395_);
v___x_1434_ = lean_apply_1(v_unbox_1395_, v_e_1392_);
v___x_1435_ = lean_unbox_usize(v___x_1434_);
lean_dec(v___x_1434_);
v___x_1436_ = lean_usize_to_uint64(v___x_1435_);
v___x_1437_ = l_Lean_Runtime_Big_ofUInt64(v___x_1436_);
v___y_1420_ = v___y_1430_;
v___y_1421_ = v___x_1437_;
goto v___jp_1419_;
}
}
v___jp_1438_:
{
lean_object* v___x_1439_; uint8_t v___x_1440_; 
lean_inc_ref(v_isScalar_1394_);
lean_inc(v_b_1391_);
v___x_1439_ = lean_apply_1(v_isScalar_1394_, v_b_1391_);
v___x_1440_ = lean_unbox(v___x_1439_);
if (v___x_1440_ == 0)
{
lean_object* v___x_1441_; 
lean_inc_ref(v_toBig_1397_);
v___x_1441_ = lean_apply_1(v_toBig_1397_, v_b_1391_);
v___y_1430_ = v___x_1441_;
goto v___jp_1429_;
}
else
{
lean_object* v___x_1442_; size_t v___x_1443_; uint64_t v___x_1444_; lean_object* v___x_1445_; 
lean_inc_ref(v_unbox_1395_);
v___x_1442_ = lean_apply_1(v_unbox_1395_, v_b_1391_);
v___x_1443_ = lean_unbox_usize(v___x_1442_);
lean_dec(v___x_1442_);
v___x_1444_ = lean_usize_to_uint64(v___x_1443_);
v___x_1445_ = l_Lean_Runtime_Big_ofUInt64(v___x_1444_);
v___y_1430_ = v___x_1445_;
goto v___jp_1429_;
}
}
v___jp_1446_:
{
lean_object* v___x_1447_; uint8_t v___x_1448_; 
lean_inc_ref(v_isScalar_1394_);
lean_inc(v_m_1393_);
v___x_1447_ = lean_apply_1(v_isScalar_1394_, v_m_1393_);
v___x_1448_ = lean_unbox(v___x_1447_);
if (v___x_1448_ == 0)
{
goto v___jp_1438_;
}
else
{
lean_object* v___x_1449_; size_t v___x_1450_; size_t v___x_1451_; uint8_t v___x_1452_; 
lean_inc_ref(v_unbox_1395_);
lean_inc(v_m_1393_);
v___x_1449_ = lean_apply_1(v_unbox_1395_, v_m_1393_);
v___x_1450_ = ((size_t)1ULL);
v___x_1451_ = lean_unbox_usize(v___x_1449_);
lean_dec(v___x_1449_);
v___x_1452_ = lean_usize_dec_eq(v___x_1451_, v___x_1450_);
if (v___x_1452_ == 0)
{
goto v___jp_1438_;
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; 
lean_dec_ref(v_ofBig_1398_);
lean_dec_ref(v_toBig_1397_);
lean_dec_ref(v_unbox_1395_);
lean_dec_ref(v_isScalar_1394_);
lean_dec(v_m_1393_);
lean_dec(v_e_1392_);
lean_dec(v_b_1391_);
v___x_1453_ = ((lean_object*)(l_Lean_Runtime_NumRepr_natDiv___boxed__const__1));
v___x_1454_ = lean_apply_1(v_box_1396_, v___x_1453_);
return v___x_1454_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natGcd(lean_object* v_R_1462_, lean_object* v_a_1463_, lean_object* v_b_1464_){
_start:
{
lean_object* v_isScalar_1465_; lean_object* v_unbox_1466_; lean_object* v_box_1467_; lean_object* v_toBig_1468_; lean_object* v_ofBig_1469_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1490_; lean_object* v___x_1506_; uint8_t v___x_1507_; 
v_isScalar_1465_ = lean_ctor_get(v_R_1462_, 0);
lean_inc_ref_n(v_isScalar_1465_, 2);
v_unbox_1466_ = lean_ctor_get(v_R_1462_, 1);
lean_inc_ref(v_unbox_1466_);
v_box_1467_ = lean_ctor_get(v_R_1462_, 2);
lean_inc_ref(v_box_1467_);
v_toBig_1468_ = lean_ctor_get(v_R_1462_, 3);
lean_inc_ref(v_toBig_1468_);
v_ofBig_1469_ = lean_ctor_get(v_R_1462_, 4);
lean_inc_ref(v_ofBig_1469_);
lean_dec_ref(v_R_1462_);
lean_inc(v_a_1463_);
v___x_1506_ = lean_apply_1(v_isScalar_1465_, v_a_1463_);
v___x_1507_ = lean_unbox(v___x_1506_);
if (v___x_1507_ == 0)
{
goto v___jp_1498_;
}
else
{
lean_object* v___x_1508_; uint8_t v___x_1509_; 
lean_inc_ref(v_isScalar_1465_);
lean_inc(v_b_1464_);
v___x_1508_ = lean_apply_1(v_isScalar_1465_, v_b_1464_);
v___x_1509_ = lean_unbox(v___x_1508_);
if (v___x_1509_ == 0)
{
goto v___jp_1498_;
}
else
{
lean_object* v___x_1510_; lean_object* v___x_1511_; size_t v___x_1512_; size_t v___x_1513_; size_t v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
lean_dec_ref(v_ofBig_1469_);
lean_dec_ref(v_toBig_1468_);
lean_dec_ref(v_isScalar_1465_);
lean_inc_ref(v_unbox_1466_);
v___x_1510_ = lean_apply_1(v_unbox_1466_, v_a_1463_);
v___x_1511_ = lean_apply_1(v_unbox_1466_, v_b_1464_);
v___x_1512_ = lean_unbox_usize(v___x_1510_);
lean_dec(v___x_1510_);
v___x_1513_ = lean_unbox_usize(v___x_1511_);
lean_dec(v___x_1511_);
v___x_1514_ = l_Lean_Runtime_gcdUSize(v___x_1512_, v___x_1513_);
v___x_1515_ = lean_box_usize(v___x_1514_);
v___x_1516_ = lean_apply_1(v_box_1467_, v___x_1515_);
return v___x_1516_;
}
}
v___jp_1470_:
{
lean_object* v___x_1473_; size_t v___x_1474_; size_t v___x_1475_; size_t v___x_1476_; size_t v___x_1477_; uint8_t v___x_1478_; 
v___x_1473_ = l_Lean_Runtime_Big_gcd(v___y_1471_, v___y_1472_);
v___x_1474_ = lean_sarray_size(v___x_1473_);
v___x_1475_ = ((size_t)3ULL);
v___x_1476_ = lean_usize_shift_right(v___x_1474_, v___x_1475_);
v___x_1477_ = ((size_t)1ULL);
v___x_1478_ = lean_usize_dec_le(v___x_1476_, v___x_1477_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; 
lean_dec_ref(v_box_1467_);
v___x_1479_ = lean_apply_1(v_ofBig_1469_, v___x_1473_);
return v___x_1479_;
}
else
{
uint64_t v_v_1480_; size_t v___x_1481_; size_t v___x_1482_; uint64_t v___x_1483_; uint8_t v___x_1484_; 
v_v_1480_ = l_Lean_Runtime_Big_low64(v___x_1473_);
v___x_1481_ = ((size_t)18446744073709551615ULL);
v___x_1482_ = lean_usize_shift_right(v___x_1481_, v___x_1477_);
v___x_1483_ = lean_usize_to_uint64(v___x_1482_);
v___x_1484_ = lean_uint64_dec_le(v_v_1480_, v___x_1483_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1485_; 
lean_dec_ref(v_box_1467_);
v___x_1485_ = lean_apply_1(v_ofBig_1469_, v___x_1473_);
return v___x_1485_;
}
else
{
size_t v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
lean_dec_ref(v___x_1473_);
lean_dec_ref(v_ofBig_1469_);
v___x_1486_ = lean_uint64_to_usize(v_v_1480_);
v___x_1487_ = lean_box_usize(v___x_1486_);
v___x_1488_ = lean_apply_1(v_box_1467_, v___x_1487_);
return v___x_1488_;
}
}
}
v___jp_1489_:
{
lean_object* v___x_1491_; uint8_t v___x_1492_; 
lean_inc(v_b_1464_);
v___x_1491_ = lean_apply_1(v_isScalar_1465_, v_b_1464_);
v___x_1492_ = lean_unbox(v___x_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; 
lean_dec_ref(v_unbox_1466_);
v___x_1493_ = lean_apply_1(v_toBig_1468_, v_b_1464_);
v___y_1471_ = v___y_1490_;
v___y_1472_ = v___x_1493_;
goto v___jp_1470_;
}
else
{
lean_object* v___x_1494_; size_t v___x_1495_; uint64_t v___x_1496_; lean_object* v___x_1497_; 
lean_dec_ref(v_toBig_1468_);
v___x_1494_ = lean_apply_1(v_unbox_1466_, v_b_1464_);
v___x_1495_ = lean_unbox_usize(v___x_1494_);
lean_dec(v___x_1494_);
v___x_1496_ = lean_usize_to_uint64(v___x_1495_);
v___x_1497_ = l_Lean_Runtime_Big_ofUInt64(v___x_1496_);
v___y_1471_ = v___y_1490_;
v___y_1472_ = v___x_1497_;
goto v___jp_1470_;
}
}
v___jp_1498_:
{
lean_object* v___x_1499_; uint8_t v___x_1500_; 
lean_inc_ref(v_isScalar_1465_);
lean_inc(v_a_1463_);
v___x_1499_ = lean_apply_1(v_isScalar_1465_, v_a_1463_);
v___x_1500_ = lean_unbox(v___x_1499_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_inc_ref(v_toBig_1468_);
v___x_1501_ = lean_apply_1(v_toBig_1468_, v_a_1463_);
v___y_1490_ = v___x_1501_;
goto v___jp_1489_;
}
else
{
lean_object* v___x_1502_; size_t v___x_1503_; uint64_t v___x_1504_; lean_object* v___x_1505_; 
lean_inc_ref(v_unbox_1466_);
v___x_1502_ = lean_apply_1(v_unbox_1466_, v_a_1463_);
v___x_1503_ = lean_unbox_usize(v___x_1502_);
lean_dec(v___x_1502_);
v___x_1504_ = lean_usize_to_uint64(v___x_1503_);
v___x_1505_ = l_Lean_Runtime_Big_ofUInt64(v___x_1504_);
v___y_1490_ = v___x_1505_;
goto v___jp_1489_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natLog2(lean_object* v_R_1517_, lean_object* v_a_1518_){
_start:
{
lean_object* v_isScalar_1519_; lean_object* v_unbox_1520_; lean_object* v_box_1521_; lean_object* v_toBig_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v_isScalar_1519_ = lean_ctor_get(v_R_1517_, 0);
lean_inc_ref(v_isScalar_1519_);
v_unbox_1520_ = lean_ctor_get(v_R_1517_, 1);
lean_inc_ref(v_unbox_1520_);
v_box_1521_ = lean_ctor_get(v_R_1517_, 2);
lean_inc_ref(v_box_1521_);
v_toBig_1522_ = lean_ctor_get(v_R_1517_, 3);
lean_inc_ref(v_toBig_1522_);
lean_dec_ref(v_R_1517_);
lean_inc(v_a_1518_);
v___x_1523_ = lean_apply_1(v_isScalar_1519_, v_a_1518_);
v___x_1524_ = lean_unbox(v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; size_t v___x_1526_; lean_object* v___x_1527_; 
lean_dec_ref(v_box_1521_);
lean_dec_ref(v_unbox_1520_);
v___x_1525_ = lean_apply_1(v_toBig_1522_, v_a_1518_);
v___x_1526_ = l_Lean_Runtime_Big_log2(v___x_1525_);
lean_dec_ref(v___x_1525_);
v___x_1527_ = lean_usize_to_nat(v___x_1526_);
return v___x_1527_;
}
else
{
lean_object* v___x_1528_; size_t v___x_1529_; size_t v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
lean_dec_ref(v_toBig_1522_);
v___x_1528_ = lean_apply_1(v_unbox_1520_, v_a_1518_);
v___x_1529_ = lean_unbox_usize(v___x_1528_);
lean_dec(v___x_1528_);
v___x_1530_ = l_Lean_Runtime_log2USize(v___x_1529_);
v___x_1531_ = lean_box_usize(v___x_1530_);
v___x_1532_ = lean_apply_1(v_box_1521_, v___x_1531_);
return v___x_1532_;
}
}
}
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_natSizeInBytes(lean_object* v_R_1533_, lean_object* v_a_1534_){
_start:
{
lean_object* v_isScalar_1535_; lean_object* v_toBig_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v_isScalar_1535_ = lean_ctor_get(v_R_1533_, 0);
lean_inc_ref(v_isScalar_1535_);
v_toBig_1536_ = lean_ctor_get(v_R_1533_, 3);
lean_inc_ref(v_toBig_1536_);
lean_dec_ref(v_R_1533_);
lean_inc(v_a_1534_);
v___x_1537_ = lean_apply_1(v_isScalar_1535_, v_a_1534_);
v___x_1538_ = lean_unbox(v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; size_t v___x_1540_; 
v___x_1539_ = lean_apply_1(v_toBig_1536_, v_a_1534_);
v___x_1540_ = lean_sarray_size(v___x_1539_);
lean_dec_ref(v___x_1539_);
return v___x_1540_;
}
else
{
lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; 
lean_dec_ref(v_toBig_1536_);
lean_dec(v_a_1534_);
v___x_1541_ = l_System_Platform_numBits;
v___x_1542_ = lean_unsigned_to_nat(64u);
v___x_1543_ = lean_nat_dec_eq(v___x_1541_, v___x_1542_);
if (v___x_1543_ == 0)
{
size_t v___x_1544_; 
v___x_1544_ = ((size_t)4ULL);
return v___x_1544_;
}
else
{
size_t v___x_1545_; 
v___x_1545_ = ((size_t)8ULL);
return v___x_1545_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natSizeInBytes___boxed(lean_object* v_R_1546_, lean_object* v_a_1547_){
_start:
{
size_t v_res_1548_; lean_object* v_r_1549_; 
v_res_1548_ = l_Lean_Runtime_NumRepr_natSizeInBytes(v_R_1546_, v_a_1547_);
v_r_1549_ = lean_box_usize(v_res_1548_);
return v_r_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_natTrailingZeros(lean_object* v_R_1550_, lean_object* v_a_1551_){
_start:
{
lean_object* v_isScalar_1552_; lean_object* v_unbox_1553_; lean_object* v_box_1554_; lean_object* v_toBig_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v_isScalar_1552_ = lean_ctor_get(v_R_1550_, 0);
lean_inc_ref(v_isScalar_1552_);
v_unbox_1553_ = lean_ctor_get(v_R_1550_, 1);
lean_inc_ref(v_unbox_1553_);
v_box_1554_ = lean_ctor_get(v_R_1550_, 2);
lean_inc_ref(v_box_1554_);
v_toBig_1555_ = lean_ctor_get(v_R_1550_, 3);
lean_inc_ref(v_toBig_1555_);
lean_dec_ref(v_R_1550_);
lean_inc(v_a_1551_);
v___x_1556_ = lean_apply_1(v_isScalar_1552_, v_a_1551_);
v___x_1557_ = lean_unbox(v___x_1556_);
if (v___x_1557_ == 0)
{
lean_object* v___x_1558_; size_t v___x_1559_; lean_object* v___x_1560_; 
lean_dec_ref(v_box_1554_);
lean_dec_ref(v_unbox_1553_);
v___x_1558_ = lean_apply_1(v_toBig_1555_, v_a_1551_);
v___x_1559_ = l_Lean_Runtime_Big_trailingZeros(v___x_1558_);
lean_dec_ref(v___x_1558_);
v___x_1560_ = lean_usize_to_nat(v___x_1559_);
return v___x_1560_;
}
else
{
lean_object* v___x_1561_; size_t v___x_1562_; size_t v___x_1563_; size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; size_t v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
lean_dec_ref(v_toBig_1555_);
v___x_1561_ = lean_apply_1(v_unbox_1553_, v_a_1551_);
v___x_1562_ = ((size_t)0ULL);
v___x_1563_ = lean_unbox_usize(v___x_1561_);
v___x_1564_ = lean_usize_sub(v___x_1562_, v___x_1563_);
v___x_1565_ = lean_unbox_usize(v___x_1561_);
lean_dec(v___x_1561_);
v___x_1566_ = lean_usize_land(v___x_1565_, v___x_1564_);
v___x_1567_ = l_Lean_Runtime_log2USize(v___x_1566_);
v___x_1568_ = lean_box_usize(v___x_1567_);
v___x_1569_ = lean_apply_1(v_box_1554_, v___x_1568_);
return v___x_1569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intTrailingZeros(lean_object* v_R_1570_, lean_object* v_a_1571_){
_start:
{
lean_object* v_box_1572_; lean_object* v_isScalarInt_1573_; lean_object* v_unboxInt_1574_; lean_object* v_intToBig_1575_; uint32_t v___y_1577_; lean_object* v___x_1586_; uint8_t v___x_1587_; 
v_box_1572_ = lean_ctor_get(v_R_1570_, 2);
lean_inc_ref(v_box_1572_);
v_isScalarInt_1573_ = lean_ctor_get(v_R_1570_, 5);
lean_inc_ref(v_isScalarInt_1573_);
v_unboxInt_1574_ = lean_ctor_get(v_R_1570_, 6);
lean_inc_ref(v_unboxInt_1574_);
v_intToBig_1575_ = lean_ctor_get(v_R_1570_, 8);
lean_inc_ref(v_intToBig_1575_);
lean_dec_ref(v_R_1570_);
lean_inc(v_a_1571_);
v___x_1586_ = lean_apply_1(v_isScalarInt_1573_, v_a_1571_);
v___x_1587_ = lean_unbox(v___x_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; size_t v___x_1589_; lean_object* v___x_1590_; 
lean_dec_ref(v_unboxInt_1574_);
lean_dec_ref(v_box_1572_);
v___x_1588_ = lean_apply_1(v_intToBig_1575_, v_a_1571_);
v___x_1589_ = l_Lean_Runtime_Big_trailingZeros(v___x_1588_);
lean_dec_ref(v___x_1588_);
v___x_1590_ = lean_usize_to_nat(v___x_1589_);
return v___x_1590_;
}
else
{
lean_object* v___x_1591_; size_t v___x_1592_; uint32_t v_v_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
lean_dec_ref(v_intToBig_1575_);
v___x_1591_ = lean_apply_1(v_unboxInt_1574_, v_a_1571_);
v___x_1592_ = lean_unbox_usize(v___x_1591_);
lean_dec(v___x_1591_);
v_v_1593_ = lean_usize_to_uint32(v___x_1592_);
v___x_1594_ = l_System_Platform_numBits;
v___x_1595_ = lean_unsigned_to_nat(64u);
v___x_1596_ = lean_nat_dec_eq(v___x_1594_, v___x_1595_);
if (v___x_1596_ == 0)
{
uint32_t v___x_1597_; uint32_t v___x_1598_; uint32_t v___x_1599_; uint8_t v___x_1600_; 
v___x_1597_ = 1073741824;
v___x_1598_ = lean_uint32_land(v_v_1593_, v___x_1597_);
v___x_1599_ = 0;
v___x_1600_ = lean_uint32_dec_eq(v___x_1598_, v___x_1599_);
if (v___x_1600_ == 0)
{
uint32_t v___x_1601_; uint32_t v___x_1602_; 
v___x_1601_ = 2147483648;
v___x_1602_ = lean_uint32_lor(v_v_1593_, v___x_1601_);
v___y_1577_ = v___x_1602_;
goto v___jp_1576_;
}
else
{
v___y_1577_ = v_v_1593_;
goto v___jp_1576_;
}
}
else
{
v___y_1577_ = v_v_1593_;
goto v___jp_1576_;
}
}
v___jp_1576_:
{
uint64_t v_v_1578_; uint64_t v___x_1579_; uint64_t v___x_1580_; uint64_t v___x_1581_; uint64_t v___x_1582_; size_t v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v_v_1578_ = lean_int32_to_int64(v___y_1577_);
v___x_1579_ = 0ULL;
v___x_1580_ = lean_uint64_sub(v___x_1579_, v_v_1578_);
v___x_1581_ = lean_uint64_land(v_v_1578_, v___x_1580_);
v___x_1582_ = lean_uint64_log2(v___x_1581_);
v___x_1583_ = lean_uint64_to_usize(v___x_1582_);
v___x_1584_ = lean_box_usize(v___x_1583_);
v___x_1585_ = lean_apply_1(v_box_1572_, v___x_1584_);
return v___x_1585_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intToNat(lean_object* v_R_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_box_1605_; lean_object* v_ofBig_1606_; lean_object* v_intToBig_1607_; lean_object* v___x_1608_; size_t v___x_1609_; size_t v___x_1610_; size_t v___x_1611_; size_t v___x_1612_; uint8_t v___x_1613_; 
v_box_1605_ = lean_ctor_get(v_R_1603_, 2);
lean_inc_ref(v_box_1605_);
v_ofBig_1606_ = lean_ctor_get(v_R_1603_, 4);
lean_inc_ref(v_ofBig_1606_);
v_intToBig_1607_ = lean_ctor_get(v_R_1603_, 8);
lean_inc_ref(v_intToBig_1607_);
lean_dec_ref(v_R_1603_);
v___x_1608_ = lean_apply_1(v_intToBig_1607_, v_a_1604_);
v___x_1609_ = lean_sarray_size(v___x_1608_);
v___x_1610_ = ((size_t)3ULL);
v___x_1611_ = lean_usize_shift_right(v___x_1609_, v___x_1610_);
v___x_1612_ = ((size_t)1ULL);
v___x_1613_ = lean_usize_dec_le(v___x_1611_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; 
lean_dec_ref(v_box_1605_);
v___x_1614_ = lean_apply_1(v_ofBig_1606_, v___x_1608_);
return v___x_1614_;
}
else
{
uint64_t v_v_1615_; size_t v___x_1616_; size_t v___x_1617_; uint64_t v___x_1618_; uint8_t v___x_1619_; 
v_v_1615_ = l_Lean_Runtime_Big_low64(v___x_1608_);
v___x_1616_ = ((size_t)18446744073709551615ULL);
v___x_1617_ = lean_usize_shift_right(v___x_1616_, v___x_1612_);
v___x_1618_ = lean_usize_to_uint64(v___x_1617_);
v___x_1619_ = lean_uint64_dec_le(v_v_1615_, v___x_1618_);
if (v___x_1619_ == 0)
{
lean_object* v___x_1620_; 
lean_dec_ref(v_box_1605_);
v___x_1620_ = lean_apply_1(v_ofBig_1606_, v___x_1608_);
return v___x_1620_;
}
else
{
size_t v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
lean_dec_ref(v___x_1608_);
lean_dec_ref(v_ofBig_1606_);
v___x_1621_ = lean_uint64_to_usize(v_v_1615_);
v___x_1622_ = lean_box_usize(v___x_1621_);
v___x_1623_ = lean_apply_1(v_box_1605_, v___x_1622_);
return v___x_1623_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intBinop(lean_object* v_R_1624_, lean_object* v_f_1625_, lean_object* v_a_1626_, lean_object* v_b_1627_){
_start:
{
lean_object* v___y_1629_; uint8_t v___y_1630_; uint8_t v_isNeg_1631_; lean_object* v_mag_1632_; lean_object* v___y_1640_; uint8_t v___y_1641_; uint8_t v___y_1642_; uint32_t v___y_1643_; lean_object* v_isScalarInt_1652_; lean_object* v_unboxInt_1653_; lean_object* v_intToBig_1654_; uint8_t v_isNeg_1656_; lean_object* v_mag_1657_; lean_object* v___x_1681_; uint32_t v___y_1683_; uint8_t v___x_1693_; 
v_isScalarInt_1652_ = lean_ctor_get(v_R_1624_, 5);
v_unboxInt_1653_ = lean_ctor_get(v_R_1624_, 6);
v_intToBig_1654_ = lean_ctor_get(v_R_1624_, 8);
lean_inc_ref(v_isScalarInt_1652_);
lean_inc(v_a_1626_);
v___x_1681_ = lean_apply_1(v_isScalarInt_1652_, v_a_1626_);
v___x_1693_ = lean_unbox(v___x_1681_);
if (v___x_1693_ == 0)
{
lean_object* v___x_1694_; size_t v___x_1695_; size_t v___x_1696_; size_t v___x_1697_; size_t v___x_1698_; uint8_t v___x_1699_; 
lean_inc_ref(v_intToBig_1654_);
v___x_1694_ = lean_apply_1(v_intToBig_1654_, v_a_1626_);
v___x_1695_ = lean_sarray_size(v___x_1694_);
v___x_1696_ = ((size_t)7ULL);
v___x_1697_ = lean_usize_land(v___x_1695_, v___x_1696_);
v___x_1698_ = ((size_t)1ULL);
v___x_1699_ = lean_usize_dec_eq(v___x_1697_, v___x_1698_);
v_isNeg_1656_ = v___x_1699_;
v_mag_1657_ = v___x_1694_;
goto v___jp_1655_;
}
else
{
lean_object* v___x_1700_; size_t v___x_1701_; uint32_t v_v_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
lean_inc_ref(v_unboxInt_1653_);
v___x_1700_ = lean_apply_1(v_unboxInt_1653_, v_a_1626_);
v___x_1701_ = lean_unbox_usize(v___x_1700_);
lean_dec(v___x_1700_);
v_v_1702_ = lean_usize_to_uint32(v___x_1701_);
v___x_1703_ = l_System_Platform_numBits;
v___x_1704_ = lean_unsigned_to_nat(64u);
v___x_1705_ = lean_nat_dec_eq(v___x_1703_, v___x_1704_);
if (v___x_1705_ == 0)
{
uint32_t v___x_1706_; uint32_t v___x_1707_; uint32_t v___x_1708_; uint8_t v___x_1709_; 
v___x_1706_ = 1073741824;
v___x_1707_ = lean_uint32_land(v_v_1702_, v___x_1706_);
v___x_1708_ = 0;
v___x_1709_ = lean_uint32_dec_eq(v___x_1707_, v___x_1708_);
if (v___x_1709_ == 0)
{
uint32_t v___x_1710_; uint32_t v___x_1711_; 
v___x_1710_ = 2147483648;
v___x_1711_ = lean_uint32_lor(v_v_1702_, v___x_1710_);
v___y_1683_ = v___x_1711_;
goto v___jp_1682_;
}
else
{
v___y_1683_ = v_v_1702_;
goto v___jp_1682_;
}
}
else
{
v___y_1683_ = v_v_1702_;
goto v___jp_1682_;
}
}
v___jp_1628_:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v_isNeg_1636_; lean_object* v_mag_1637_; lean_object* v___x_1638_; 
v___x_1633_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1633_, 0, v___y_1629_);
lean_ctor_set_uint8(v___x_1633_, sizeof(void*)*1, v___y_1630_);
v___x_1634_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1634_, 0, v_mag_1632_);
lean_ctor_set_uint8(v___x_1634_, sizeof(void*)*1, v_isNeg_1631_);
v___x_1635_ = lean_apply_2(v_f_1625_, v___x_1633_, v___x_1634_);
v_isNeg_1636_ = lean_ctor_get_uint8(v___x_1635_, sizeof(void*)*1);
v_mag_1637_ = lean_ctor_get(v___x_1635_, 0);
lean_inc_ref(v_mag_1637_);
lean_dec_ref(v___x_1635_);
v___x_1638_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_1624_, v_isNeg_1636_, v_mag_1637_);
return v___x_1638_;
}
v___jp_1639_:
{
uint64_t v___x_1644_; lean_object* v___x_1645_; uint64_t v___x_1646_; uint8_t v___x_1647_; 
v___x_1644_ = lean_int32_to_int64(v___y_1643_);
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = lean_int64_of_nat(v___x_1645_);
v___x_1647_ = lean_int64_dec_lt(v___x_1644_, v___x_1646_);
if (v___x_1647_ == 0)
{
lean_object* v___x_1648_; 
v___x_1648_ = l_Lean_Runtime_Big_ofUInt64(v___x_1644_);
v___y_1629_ = v___y_1640_;
v___y_1630_ = v___y_1642_;
v_isNeg_1631_ = v___x_1647_;
v_mag_1632_ = v___x_1648_;
goto v___jp_1628_;
}
else
{
uint64_t v___x_1649_; uint64_t v___x_1650_; lean_object* v___x_1651_; 
v___x_1649_ = 0ULL;
v___x_1650_ = lean_uint64_sub(v___x_1649_, v___x_1644_);
v___x_1651_ = l_Lean_Runtime_Big_ofUInt64(v___x_1650_);
v___y_1629_ = v___y_1640_;
v___y_1630_ = v___y_1642_;
v_isNeg_1631_ = v___y_1641_;
v_mag_1632_ = v___x_1651_;
goto v___jp_1628_;
}
}
v___jp_1655_:
{
lean_object* v___x_1658_; uint8_t v___x_1659_; 
lean_inc_ref(v_isScalarInt_1652_);
lean_inc(v_b_1627_);
v___x_1658_ = lean_apply_1(v_isScalarInt_1652_, v_b_1627_);
v___x_1659_ = lean_unbox(v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; size_t v___x_1661_; size_t v___x_1662_; size_t v___x_1663_; size_t v___x_1664_; uint8_t v___x_1665_; 
lean_inc_ref(v_intToBig_1654_);
v___x_1660_ = lean_apply_1(v_intToBig_1654_, v_b_1627_);
v___x_1661_ = lean_sarray_size(v___x_1660_);
v___x_1662_ = ((size_t)7ULL);
v___x_1663_ = lean_usize_land(v___x_1661_, v___x_1662_);
v___x_1664_ = ((size_t)1ULL);
v___x_1665_ = lean_usize_dec_eq(v___x_1663_, v___x_1664_);
v___y_1629_ = v_mag_1657_;
v___y_1630_ = v_isNeg_1656_;
v_isNeg_1631_ = v___x_1665_;
v_mag_1632_ = v___x_1660_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1666_; size_t v___x_1667_; uint32_t v_v_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
lean_inc_ref(v_unboxInt_1653_);
v___x_1666_ = lean_apply_1(v_unboxInt_1653_, v_b_1627_);
v___x_1667_ = lean_unbox_usize(v___x_1666_);
lean_dec(v___x_1666_);
v_v_1668_ = lean_usize_to_uint32(v___x_1667_);
v___x_1669_ = l_System_Platform_numBits;
v___x_1670_ = lean_unsigned_to_nat(64u);
v___x_1671_ = lean_nat_dec_eq(v___x_1669_, v___x_1670_);
if (v___x_1671_ == 0)
{
uint32_t v___x_1672_; uint32_t v___x_1673_; uint32_t v___x_1674_; uint8_t v___x_1675_; 
v___x_1672_ = 1073741824;
v___x_1673_ = lean_uint32_land(v_v_1668_, v___x_1672_);
v___x_1674_ = 0;
v___x_1675_ = lean_uint32_dec_eq(v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
uint32_t v___x_1676_; uint32_t v___x_1677_; uint8_t v___x_1678_; 
v___x_1676_ = 2147483648;
v___x_1677_ = lean_uint32_lor(v_v_1668_, v___x_1676_);
v___x_1678_ = lean_unbox(v___x_1658_);
v___y_1640_ = v_mag_1657_;
v___y_1641_ = v___x_1678_;
v___y_1642_ = v_isNeg_1656_;
v___y_1643_ = v___x_1677_;
goto v___jp_1639_;
}
else
{
uint8_t v___x_1679_; 
v___x_1679_ = lean_unbox(v___x_1658_);
v___y_1640_ = v_mag_1657_;
v___y_1641_ = v___x_1679_;
v___y_1642_ = v_isNeg_1656_;
v___y_1643_ = v_v_1668_;
goto v___jp_1639_;
}
}
else
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_unbox(v___x_1658_);
v___y_1640_ = v_mag_1657_;
v___y_1641_ = v___x_1680_;
v___y_1642_ = v_isNeg_1656_;
v___y_1643_ = v_v_1668_;
goto v___jp_1639_;
}
}
}
v___jp_1682_:
{
uint64_t v___x_1684_; lean_object* v___x_1685_; uint64_t v___x_1686_; uint8_t v___x_1687_; 
v___x_1684_ = lean_int32_to_int64(v___y_1683_);
v___x_1685_ = lean_unsigned_to_nat(0u);
v___x_1686_ = lean_int64_of_nat(v___x_1685_);
v___x_1687_ = lean_int64_dec_lt(v___x_1684_, v___x_1686_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Lean_Runtime_Big_ofUInt64(v___x_1684_);
v_isNeg_1656_ = v___x_1687_;
v_mag_1657_ = v___x_1688_;
goto v___jp_1655_;
}
else
{
uint64_t v___x_1689_; uint64_t v___x_1690_; lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1689_ = 0ULL;
v___x_1690_ = lean_uint64_sub(v___x_1689_, v___x_1684_);
v___x_1691_ = l_Lean_Runtime_Big_ofUInt64(v___x_1690_);
v___x_1692_ = lean_unbox(v___x_1681_);
v_isNeg_1656_ = v___x_1692_;
v_mag_1657_ = v___x_1691_;
goto v___jp_1655_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intNeg(lean_object* v_R_1712_, lean_object* v_a_1713_){
_start:
{
lean_object* v_mag_1715_; lean_object* v_mag_1719_; uint32_t v___y_1723_; lean_object* v_isScalarInt_1732_; lean_object* v_unboxInt_1733_; lean_object* v_intToBig_1734_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v_isScalarInt_1732_ = lean_ctor_get(v_R_1712_, 5);
v_unboxInt_1733_ = lean_ctor_get(v_R_1712_, 6);
v_intToBig_1734_ = lean_ctor_get(v_R_1712_, 8);
lean_inc_ref(v_isScalarInt_1732_);
lean_inc(v_a_1713_);
v___x_1735_ = lean_apply_1(v_isScalarInt_1732_, v_a_1713_);
v___x_1736_ = lean_unbox(v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; size_t v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; size_t v___x_1741_; uint8_t v___x_1742_; 
lean_inc_ref(v_intToBig_1734_);
v___x_1737_ = lean_apply_1(v_intToBig_1734_, v_a_1713_);
v___x_1738_ = lean_sarray_size(v___x_1737_);
v___x_1739_ = ((size_t)7ULL);
v___x_1740_ = lean_usize_land(v___x_1738_, v___x_1739_);
v___x_1741_ = ((size_t)1ULL);
v___x_1742_ = lean_usize_dec_eq(v___x_1740_, v___x_1741_);
if (v___x_1742_ == 0)
{
v_mag_1715_ = v___x_1737_;
goto v___jp_1714_;
}
else
{
v_mag_1719_ = v___x_1737_;
goto v___jp_1718_;
}
}
else
{
lean_object* v___x_1743_; size_t v___x_1744_; uint32_t v_v_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; 
lean_inc_ref(v_unboxInt_1733_);
v___x_1743_ = lean_apply_1(v_unboxInt_1733_, v_a_1713_);
v___x_1744_ = lean_unbox_usize(v___x_1743_);
lean_dec(v___x_1743_);
v_v_1745_ = lean_usize_to_uint32(v___x_1744_);
v___x_1746_ = l_System_Platform_numBits;
v___x_1747_ = lean_unsigned_to_nat(64u);
v___x_1748_ = lean_nat_dec_eq(v___x_1746_, v___x_1747_);
if (v___x_1748_ == 0)
{
uint32_t v___x_1749_; uint32_t v___x_1750_; uint32_t v___x_1751_; uint8_t v___x_1752_; 
v___x_1749_ = 1073741824;
v___x_1750_ = lean_uint32_land(v_v_1745_, v___x_1749_);
v___x_1751_ = 0;
v___x_1752_ = lean_uint32_dec_eq(v___x_1750_, v___x_1751_);
if (v___x_1752_ == 0)
{
uint32_t v___x_1753_; uint32_t v___x_1754_; 
v___x_1753_ = 2147483648;
v___x_1754_ = lean_uint32_lor(v_v_1745_, v___x_1753_);
v___y_1723_ = v___x_1754_;
goto v___jp_1722_;
}
else
{
v___y_1723_ = v_v_1745_;
goto v___jp_1722_;
}
}
else
{
v___y_1723_ = v_v_1745_;
goto v___jp_1722_;
}
}
v___jp_1714_:
{
uint8_t v___x_1716_; lean_object* v___x_1717_; 
v___x_1716_ = 1;
v___x_1717_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_1712_, v___x_1716_, v_mag_1715_);
return v___x_1717_;
}
v___jp_1718_:
{
uint8_t v___x_1720_; lean_object* v___x_1721_; 
v___x_1720_ = 0;
v___x_1721_ = l_Lean_Runtime_NumRepr_ofIntMag(v_R_1712_, v___x_1720_, v_mag_1719_);
return v___x_1721_;
}
v___jp_1722_:
{
uint64_t v___x_1724_; lean_object* v___x_1725_; uint64_t v___x_1726_; uint8_t v___x_1727_; 
v___x_1724_ = lean_int32_to_int64(v___y_1723_);
v___x_1725_ = lean_unsigned_to_nat(0u);
v___x_1726_ = lean_int64_of_nat(v___x_1725_);
v___x_1727_ = lean_int64_dec_lt(v___x_1724_, v___x_1726_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_Runtime_Big_ofUInt64(v___x_1724_);
v_mag_1715_ = v___x_1728_;
goto v___jp_1714_;
}
else
{
uint64_t v___x_1729_; uint64_t v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = 0ULL;
v___x_1730_ = lean_uint64_sub(v___x_1729_, v___x_1724_);
v___x_1731_ = l_Lean_Runtime_Big_ofUInt64(v___x_1730_);
v_mag_1719_ = v___x_1731_;
goto v___jp_1718_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intCmp(lean_object* v_R_1755_, lean_object* v_a_1756_, lean_object* v_b_1757_){
_start:
{
uint8_t v___y_1759_; lean_object* v___y_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; lean_object* v___y_1776_; uint8_t v___y_1777_; lean_object* v_mag_1778_; lean_object* v___y_1781_; uint8_t v___y_1782_; uint8_t v_isNeg_1783_; lean_object* v_mag_1784_; lean_object* v___y_1787_; uint8_t v___y_1788_; uint8_t v___y_1789_; uint32_t v___y_1790_; lean_object* v_isScalarInt_1799_; lean_object* v_unboxInt_1800_; lean_object* v_intToBig_1801_; uint8_t v_isNeg_1803_; lean_object* v_mag_1804_; lean_object* v___x_1828_; uint32_t v___y_1830_; uint8_t v___x_1840_; 
v_isScalarInt_1799_ = lean_ctor_get(v_R_1755_, 5);
lean_inc_ref_n(v_isScalarInt_1799_, 2);
v_unboxInt_1800_ = lean_ctor_get(v_R_1755_, 6);
lean_inc_ref(v_unboxInt_1800_);
v_intToBig_1801_ = lean_ctor_get(v_R_1755_, 8);
lean_inc_ref(v_intToBig_1801_);
lean_dec_ref(v_R_1755_);
lean_inc(v_a_1756_);
v___x_1828_ = lean_apply_1(v_isScalarInt_1799_, v_a_1756_);
v___x_1840_ = lean_unbox(v___x_1828_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; size_t v___x_1842_; size_t v___x_1843_; size_t v___x_1844_; size_t v___x_1845_; uint8_t v___x_1846_; 
lean_inc_ref(v_intToBig_1801_);
v___x_1841_ = lean_apply_1(v_intToBig_1801_, v_a_1756_);
v___x_1842_ = lean_sarray_size(v___x_1841_);
v___x_1843_ = ((size_t)7ULL);
v___x_1844_ = lean_usize_land(v___x_1842_, v___x_1843_);
v___x_1845_ = ((size_t)1ULL);
v___x_1846_ = lean_usize_dec_eq(v___x_1844_, v___x_1845_);
v_isNeg_1803_ = v___x_1846_;
v_mag_1804_ = v___x_1841_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1847_; size_t v___x_1848_; uint32_t v_v_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
lean_inc_ref(v_unboxInt_1800_);
v___x_1847_ = lean_apply_1(v_unboxInt_1800_, v_a_1756_);
v___x_1848_ = lean_unbox_usize(v___x_1847_);
lean_dec(v___x_1847_);
v_v_1849_ = lean_usize_to_uint32(v___x_1848_);
v___x_1850_ = l_System_Platform_numBits;
v___x_1851_ = lean_unsigned_to_nat(64u);
v___x_1852_ = lean_nat_dec_eq(v___x_1850_, v___x_1851_);
if (v___x_1852_ == 0)
{
uint32_t v___x_1853_; uint32_t v___x_1854_; uint32_t v___x_1855_; uint8_t v___x_1856_; 
v___x_1853_ = 1073741824;
v___x_1854_ = lean_uint32_land(v_v_1849_, v___x_1853_);
v___x_1855_ = 0;
v___x_1856_ = lean_uint32_dec_eq(v___x_1854_, v___x_1855_);
if (v___x_1856_ == 0)
{
uint32_t v___x_1857_; uint32_t v___x_1858_; 
v___x_1857_ = 2147483648;
v___x_1858_ = lean_uint32_lor(v_v_1849_, v___x_1857_);
v___y_1830_ = v___x_1858_;
goto v___jp_1829_;
}
else
{
v___y_1830_ = v_v_1849_;
goto v___jp_1829_;
}
}
else
{
v___y_1830_ = v_v_1849_;
goto v___jp_1829_;
}
}
v___jp_1758_:
{
if (v___y_1759_ == 0)
{
uint8_t v___x_1760_; 
v___x_1760_ = 2;
return v___x_1760_;
}
else
{
uint8_t v___x_1761_; 
v___x_1761_ = 0;
return v___x_1761_;
}
}
v___jp_1762_:
{
size_t v___x_1766_; size_t v___x_1767_; size_t v___x_1768_; size_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1766_ = lean_sarray_size(v___y_1763_);
lean_dec_ref(v___y_1763_);
v___x_1767_ = ((size_t)3ULL);
v___x_1768_ = lean_usize_shift_right(v___x_1766_, v___x_1767_);
v___x_1769_ = ((size_t)0ULL);
v___x_1770_ = lean_usize_dec_eq(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_dec_ref(v___y_1764_);
v___y_1759_ = v___y_1765_;
goto v___jp_1758_;
}
else
{
size_t v___x_1771_; size_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = lean_sarray_size(v___y_1764_);
lean_dec_ref(v___y_1764_);
v___x_1772_ = lean_usize_shift_right(v___x_1771_, v___x_1767_);
v___x_1773_ = lean_usize_dec_eq(v___x_1772_, v___x_1769_);
if (v___x_1773_ == 0)
{
v___y_1759_ = v___y_1765_;
goto v___jp_1758_;
}
else
{
uint8_t v___x_1774_; 
v___x_1774_ = 1;
return v___x_1774_;
}
}
}
v___jp_1775_:
{
if (v___y_1777_ == 0)
{
uint8_t v___x_1779_; 
v___x_1779_ = l_Lean_Runtime_Big_cmp(v___y_1776_, v_mag_1778_);
lean_dec_ref(v_mag_1778_);
lean_dec_ref(v___y_1776_);
return v___x_1779_;
}
else
{
v___y_1763_ = v___y_1776_;
v___y_1764_ = v_mag_1778_;
v___y_1765_ = v___y_1777_;
goto v___jp_1762_;
}
}
v___jp_1780_:
{
if (v_isNeg_1783_ == 0)
{
v___y_1776_ = v___y_1781_;
v___y_1777_ = v___y_1782_;
v_mag_1778_ = v_mag_1784_;
goto v___jp_1775_;
}
else
{
if (v___y_1782_ == 0)
{
v___y_1763_ = v___y_1781_;
v___y_1764_ = v_mag_1784_;
v___y_1765_ = v___y_1782_;
goto v___jp_1762_;
}
else
{
uint8_t v___x_1785_; 
v___x_1785_ = l_Lean_Runtime_Big_cmp(v_mag_1784_, v___y_1781_);
lean_dec_ref(v___y_1781_);
lean_dec_ref(v_mag_1784_);
return v___x_1785_;
}
}
}
v___jp_1786_:
{
uint64_t v___x_1791_; lean_object* v___x_1792_; uint64_t v___x_1793_; uint8_t v___x_1794_; 
v___x_1791_ = lean_int32_to_int64(v___y_1790_);
v___x_1792_ = lean_unsigned_to_nat(0u);
v___x_1793_ = lean_int64_of_nat(v___x_1792_);
v___x_1794_ = lean_int64_dec_lt(v___x_1791_, v___x_1793_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; 
v___x_1795_ = l_Lean_Runtime_Big_ofUInt64(v___x_1791_);
v___y_1776_ = v___y_1787_;
v___y_1777_ = v___y_1788_;
v_mag_1778_ = v___x_1795_;
goto v___jp_1775_;
}
else
{
uint64_t v___x_1796_; uint64_t v___x_1797_; lean_object* v___x_1798_; 
v___x_1796_ = 0ULL;
v___x_1797_ = lean_uint64_sub(v___x_1796_, v___x_1791_);
v___x_1798_ = l_Lean_Runtime_Big_ofUInt64(v___x_1797_);
v___y_1781_ = v___y_1787_;
v___y_1782_ = v___y_1788_;
v_isNeg_1783_ = v___y_1789_;
v_mag_1784_ = v___x_1798_;
goto v___jp_1780_;
}
}
v___jp_1802_:
{
lean_object* v___x_1805_; uint8_t v___x_1806_; 
lean_inc(v_b_1757_);
v___x_1805_ = lean_apply_1(v_isScalarInt_1799_, v_b_1757_);
v___x_1806_ = lean_unbox(v___x_1805_);
if (v___x_1806_ == 0)
{
lean_object* v___x_1807_; size_t v___x_1808_; size_t v___x_1809_; size_t v___x_1810_; size_t v___x_1811_; uint8_t v___x_1812_; 
lean_dec_ref(v_unboxInt_1800_);
v___x_1807_ = lean_apply_1(v_intToBig_1801_, v_b_1757_);
v___x_1808_ = lean_sarray_size(v___x_1807_);
v___x_1809_ = ((size_t)7ULL);
v___x_1810_ = lean_usize_land(v___x_1808_, v___x_1809_);
v___x_1811_ = ((size_t)1ULL);
v___x_1812_ = lean_usize_dec_eq(v___x_1810_, v___x_1811_);
v___y_1781_ = v_mag_1804_;
v___y_1782_ = v_isNeg_1803_;
v_isNeg_1783_ = v___x_1812_;
v_mag_1784_ = v___x_1807_;
goto v___jp_1780_;
}
else
{
lean_object* v___x_1813_; size_t v___x_1814_; uint32_t v_v_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v___x_1818_; 
lean_dec_ref(v_intToBig_1801_);
v___x_1813_ = lean_apply_1(v_unboxInt_1800_, v_b_1757_);
v___x_1814_ = lean_unbox_usize(v___x_1813_);
lean_dec(v___x_1813_);
v_v_1815_ = lean_usize_to_uint32(v___x_1814_);
v___x_1816_ = l_System_Platform_numBits;
v___x_1817_ = lean_unsigned_to_nat(64u);
v___x_1818_ = lean_nat_dec_eq(v___x_1816_, v___x_1817_);
if (v___x_1818_ == 0)
{
uint32_t v___x_1819_; uint32_t v___x_1820_; uint32_t v___x_1821_; uint8_t v___x_1822_; 
v___x_1819_ = 1073741824;
v___x_1820_ = lean_uint32_land(v_v_1815_, v___x_1819_);
v___x_1821_ = 0;
v___x_1822_ = lean_uint32_dec_eq(v___x_1820_, v___x_1821_);
if (v___x_1822_ == 0)
{
uint32_t v___x_1823_; uint32_t v___x_1824_; uint8_t v___x_1825_; 
v___x_1823_ = 2147483648;
v___x_1824_ = lean_uint32_lor(v_v_1815_, v___x_1823_);
v___x_1825_ = lean_unbox(v___x_1805_);
v___y_1787_ = v_mag_1804_;
v___y_1788_ = v_isNeg_1803_;
v___y_1789_ = v___x_1825_;
v___y_1790_ = v___x_1824_;
goto v___jp_1786_;
}
else
{
uint8_t v___x_1826_; 
v___x_1826_ = lean_unbox(v___x_1805_);
v___y_1787_ = v_mag_1804_;
v___y_1788_ = v_isNeg_1803_;
v___y_1789_ = v___x_1826_;
v___y_1790_ = v_v_1815_;
goto v___jp_1786_;
}
}
else
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_unbox(v___x_1805_);
v___y_1787_ = v_mag_1804_;
v___y_1788_ = v_isNeg_1803_;
v___y_1789_ = v___x_1827_;
v___y_1790_ = v_v_1815_;
goto v___jp_1786_;
}
}
}
v___jp_1829_:
{
uint64_t v___x_1831_; lean_object* v___x_1832_; uint64_t v___x_1833_; uint8_t v___x_1834_; 
v___x_1831_ = lean_int32_to_int64(v___y_1830_);
v___x_1832_ = lean_unsigned_to_nat(0u);
v___x_1833_ = lean_int64_of_nat(v___x_1832_);
v___x_1834_ = lean_int64_dec_lt(v___x_1831_, v___x_1833_);
if (v___x_1834_ == 0)
{
lean_object* v___x_1835_; 
v___x_1835_ = l_Lean_Runtime_Big_ofUInt64(v___x_1831_);
v_isNeg_1803_ = v___x_1834_;
v_mag_1804_ = v___x_1835_;
goto v___jp_1802_;
}
else
{
uint64_t v___x_1836_; uint64_t v___x_1837_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1836_ = 0ULL;
v___x_1837_ = lean_uint64_sub(v___x_1836_, v___x_1831_);
v___x_1838_ = l_Lean_Runtime_Big_ofUInt64(v___x_1837_);
v___x_1839_ = lean_unbox(v___x_1828_);
v_isNeg_1803_ = v___x_1839_;
v_mag_1804_ = v___x_1838_;
goto v___jp_1802_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intCmp___boxed(lean_object* v_R_1859_, lean_object* v_a_1860_, lean_object* v_b_1861_){
_start:
{
uint8_t v_res_1862_; lean_object* v_r_1863_; 
v_res_1862_ = l_Lean_Runtime_NumRepr_intCmp(v_R_1859_, v_a_1860_, v_b_1861_);
v_r_1863_ = lean_box(v_res_1862_);
return v_r_1863_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intEq(lean_object* v_R_1864_, lean_object* v_a_1865_, lean_object* v_b_1866_){
_start:
{
uint8_t v___y_1868_; uint8_t v___y_1874_; uint8_t v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; uint8_t v___y_1891_; lean_object* v___y_1892_; lean_object* v_mag_1893_; uint8_t v___y_1896_; lean_object* v___y_1897_; uint8_t v_isNeg_1898_; lean_object* v_mag_1899_; uint8_t v___y_1902_; uint8_t v___y_1903_; lean_object* v___y_1904_; uint32_t v___y_1905_; lean_object* v_isScalarInt_1914_; lean_object* v_unboxInt_1915_; lean_object* v_intToBig_1916_; uint8_t v_isNeg_1918_; lean_object* v_mag_1919_; lean_object* v___x_1943_; uint32_t v___y_1945_; uint8_t v___x_1955_; 
v_isScalarInt_1914_ = lean_ctor_get(v_R_1864_, 5);
lean_inc_ref_n(v_isScalarInt_1914_, 2);
v_unboxInt_1915_ = lean_ctor_get(v_R_1864_, 6);
lean_inc_ref(v_unboxInt_1915_);
v_intToBig_1916_ = lean_ctor_get(v_R_1864_, 8);
lean_inc_ref(v_intToBig_1916_);
lean_dec_ref(v_R_1864_);
lean_inc(v_a_1865_);
v___x_1943_ = lean_apply_1(v_isScalarInt_1914_, v_a_1865_);
v___x_1955_ = lean_unbox(v___x_1943_);
if (v___x_1955_ == 0)
{
lean_object* v___x_1956_; size_t v___x_1957_; size_t v___x_1958_; size_t v___x_1959_; size_t v___x_1960_; uint8_t v___x_1961_; 
lean_inc_ref(v_intToBig_1916_);
v___x_1956_ = lean_apply_1(v_intToBig_1916_, v_a_1865_);
v___x_1957_ = lean_sarray_size(v___x_1956_);
v___x_1958_ = ((size_t)7ULL);
v___x_1959_ = lean_usize_land(v___x_1957_, v___x_1958_);
v___x_1960_ = ((size_t)1ULL);
v___x_1961_ = lean_usize_dec_eq(v___x_1959_, v___x_1960_);
v_isNeg_1918_ = v___x_1961_;
v_mag_1919_ = v___x_1956_;
goto v___jp_1917_;
}
else
{
lean_object* v___x_1962_; size_t v___x_1963_; uint32_t v_v_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
lean_inc_ref(v_unboxInt_1915_);
v___x_1962_ = lean_apply_1(v_unboxInt_1915_, v_a_1865_);
v___x_1963_ = lean_unbox_usize(v___x_1962_);
lean_dec(v___x_1962_);
v_v_1964_ = lean_usize_to_uint32(v___x_1963_);
v___x_1965_ = l_System_Platform_numBits;
v___x_1966_ = lean_unsigned_to_nat(64u);
v___x_1967_ = lean_nat_dec_eq(v___x_1965_, v___x_1966_);
if (v___x_1967_ == 0)
{
uint32_t v___x_1968_; uint32_t v___x_1969_; uint32_t v___x_1970_; uint8_t v___x_1971_; 
v___x_1968_ = 1073741824;
v___x_1969_ = lean_uint32_land(v_v_1964_, v___x_1968_);
v___x_1970_ = 0;
v___x_1971_ = lean_uint32_dec_eq(v___x_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
uint32_t v___x_1972_; uint32_t v___x_1973_; 
v___x_1972_ = 2147483648;
v___x_1973_ = lean_uint32_lor(v_v_1964_, v___x_1972_);
v___y_1945_ = v___x_1973_;
goto v___jp_1944_;
}
else
{
v___y_1945_ = v_v_1964_;
goto v___jp_1944_;
}
}
else
{
v___y_1945_ = v_v_1964_;
goto v___jp_1944_;
}
}
v___jp_1867_:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1869_ = lean_box(v___y_1868_);
v___x_1870_ = lean_obj_tag_nat(v___x_1869_);
lean_dec(v___x_1869_);
v___x_1871_ = lean_unsigned_to_nat(1u);
v___x_1872_ = lean_nat_dec_eq(v___x_1870_, v___x_1871_);
return v___x_1872_;
}
v___jp_1873_:
{
if (v___y_1874_ == 0)
{
uint8_t v___x_1875_; 
v___x_1875_ = 2;
v___y_1868_ = v___x_1875_;
goto v___jp_1867_;
}
else
{
uint8_t v___x_1876_; 
v___x_1876_ = 0;
v___y_1868_ = v___x_1876_;
goto v___jp_1867_;
}
}
v___jp_1877_:
{
size_t v___x_1881_; size_t v___x_1882_; size_t v___x_1883_; size_t v___x_1884_; uint8_t v___x_1885_; 
v___x_1881_ = lean_sarray_size(v___y_1879_);
lean_dec_ref(v___y_1879_);
v___x_1882_ = ((size_t)3ULL);
v___x_1883_ = lean_usize_shift_right(v___x_1881_, v___x_1882_);
v___x_1884_ = ((size_t)0ULL);
v___x_1885_ = lean_usize_dec_eq(v___x_1883_, v___x_1884_);
if (v___x_1885_ == 0)
{
lean_dec_ref(v___y_1880_);
v___y_1874_ = v___y_1878_;
goto v___jp_1873_;
}
else
{
size_t v___x_1886_; size_t v___x_1887_; uint8_t v___x_1888_; 
v___x_1886_ = lean_sarray_size(v___y_1880_);
lean_dec_ref(v___y_1880_);
v___x_1887_ = lean_usize_shift_right(v___x_1886_, v___x_1882_);
v___x_1888_ = lean_usize_dec_eq(v___x_1887_, v___x_1884_);
if (v___x_1888_ == 0)
{
v___y_1874_ = v___y_1878_;
goto v___jp_1873_;
}
else
{
uint8_t v___x_1889_; 
v___x_1889_ = 1;
v___y_1868_ = v___x_1889_;
goto v___jp_1867_;
}
}
}
v___jp_1890_:
{
if (v___y_1891_ == 0)
{
uint8_t v___x_1894_; 
v___x_1894_ = l_Lean_Runtime_Big_cmp(v___y_1892_, v_mag_1893_);
lean_dec_ref(v_mag_1893_);
lean_dec_ref(v___y_1892_);
v___y_1868_ = v___x_1894_;
goto v___jp_1867_;
}
else
{
v___y_1878_ = v___y_1891_;
v___y_1879_ = v___y_1892_;
v___y_1880_ = v_mag_1893_;
goto v___jp_1877_;
}
}
v___jp_1895_:
{
if (v_isNeg_1898_ == 0)
{
v___y_1891_ = v___y_1896_;
v___y_1892_ = v___y_1897_;
v_mag_1893_ = v_mag_1899_;
goto v___jp_1890_;
}
else
{
if (v___y_1896_ == 0)
{
v___y_1878_ = v___y_1896_;
v___y_1879_ = v___y_1897_;
v___y_1880_ = v_mag_1899_;
goto v___jp_1877_;
}
else
{
uint8_t v___x_1900_; 
v___x_1900_ = l_Lean_Runtime_Big_cmp(v_mag_1899_, v___y_1897_);
lean_dec_ref(v___y_1897_);
lean_dec_ref(v_mag_1899_);
v___y_1868_ = v___x_1900_;
goto v___jp_1867_;
}
}
}
v___jp_1901_:
{
uint64_t v___x_1906_; lean_object* v___x_1907_; uint64_t v___x_1908_; uint8_t v___x_1909_; 
v___x_1906_ = lean_int32_to_int64(v___y_1905_);
v___x_1907_ = lean_unsigned_to_nat(0u);
v___x_1908_ = lean_int64_of_nat(v___x_1907_);
v___x_1909_ = lean_int64_dec_lt(v___x_1906_, v___x_1908_);
if (v___x_1909_ == 0)
{
lean_object* v___x_1910_; 
v___x_1910_ = l_Lean_Runtime_Big_ofUInt64(v___x_1906_);
v___y_1891_ = v___y_1903_;
v___y_1892_ = v___y_1904_;
v_mag_1893_ = v___x_1910_;
goto v___jp_1890_;
}
else
{
uint64_t v___x_1911_; uint64_t v___x_1912_; lean_object* v___x_1913_; 
v___x_1911_ = 0ULL;
v___x_1912_ = lean_uint64_sub(v___x_1911_, v___x_1906_);
v___x_1913_ = l_Lean_Runtime_Big_ofUInt64(v___x_1912_);
v___y_1896_ = v___y_1903_;
v___y_1897_ = v___y_1904_;
v_isNeg_1898_ = v___y_1902_;
v_mag_1899_ = v___x_1913_;
goto v___jp_1895_;
}
}
v___jp_1917_:
{
lean_object* v___x_1920_; uint8_t v___x_1921_; 
lean_inc(v_b_1866_);
v___x_1920_ = lean_apply_1(v_isScalarInt_1914_, v_b_1866_);
v___x_1921_ = lean_unbox(v___x_1920_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1922_; size_t v___x_1923_; size_t v___x_1924_; size_t v___x_1925_; size_t v___x_1926_; uint8_t v___x_1927_; 
lean_dec_ref(v_unboxInt_1915_);
v___x_1922_ = lean_apply_1(v_intToBig_1916_, v_b_1866_);
v___x_1923_ = lean_sarray_size(v___x_1922_);
v___x_1924_ = ((size_t)7ULL);
v___x_1925_ = lean_usize_land(v___x_1923_, v___x_1924_);
v___x_1926_ = ((size_t)1ULL);
v___x_1927_ = lean_usize_dec_eq(v___x_1925_, v___x_1926_);
v___y_1896_ = v_isNeg_1918_;
v___y_1897_ = v_mag_1919_;
v_isNeg_1898_ = v___x_1927_;
v_mag_1899_ = v___x_1922_;
goto v___jp_1895_;
}
else
{
lean_object* v___x_1928_; size_t v___x_1929_; uint32_t v_v_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; uint8_t v___x_1933_; 
lean_dec_ref(v_intToBig_1916_);
v___x_1928_ = lean_apply_1(v_unboxInt_1915_, v_b_1866_);
v___x_1929_ = lean_unbox_usize(v___x_1928_);
lean_dec(v___x_1928_);
v_v_1930_ = lean_usize_to_uint32(v___x_1929_);
v___x_1931_ = l_System_Platform_numBits;
v___x_1932_ = lean_unsigned_to_nat(64u);
v___x_1933_ = lean_nat_dec_eq(v___x_1931_, v___x_1932_);
if (v___x_1933_ == 0)
{
uint32_t v___x_1934_; uint32_t v___x_1935_; uint32_t v___x_1936_; uint8_t v___x_1937_; 
v___x_1934_ = 1073741824;
v___x_1935_ = lean_uint32_land(v_v_1930_, v___x_1934_);
v___x_1936_ = 0;
v___x_1937_ = lean_uint32_dec_eq(v___x_1935_, v___x_1936_);
if (v___x_1937_ == 0)
{
uint32_t v___x_1938_; uint32_t v___x_1939_; uint8_t v___x_1940_; 
v___x_1938_ = 2147483648;
v___x_1939_ = lean_uint32_lor(v_v_1930_, v___x_1938_);
v___x_1940_ = lean_unbox(v___x_1920_);
v___y_1902_ = v___x_1940_;
v___y_1903_ = v_isNeg_1918_;
v___y_1904_ = v_mag_1919_;
v___y_1905_ = v___x_1939_;
goto v___jp_1901_;
}
else
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_unbox(v___x_1920_);
v___y_1902_ = v___x_1941_;
v___y_1903_ = v_isNeg_1918_;
v___y_1904_ = v_mag_1919_;
v___y_1905_ = v_v_1930_;
goto v___jp_1901_;
}
}
else
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v___x_1920_);
v___y_1902_ = v___x_1942_;
v___y_1903_ = v_isNeg_1918_;
v___y_1904_ = v_mag_1919_;
v___y_1905_ = v_v_1930_;
goto v___jp_1901_;
}
}
}
v___jp_1944_:
{
uint64_t v___x_1946_; lean_object* v___x_1947_; uint64_t v___x_1948_; uint8_t v___x_1949_; 
v___x_1946_ = lean_int32_to_int64(v___y_1945_);
v___x_1947_ = lean_unsigned_to_nat(0u);
v___x_1948_ = lean_int64_of_nat(v___x_1947_);
v___x_1949_ = lean_int64_dec_lt(v___x_1946_, v___x_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_Runtime_Big_ofUInt64(v___x_1946_);
v_isNeg_1918_ = v___x_1949_;
v_mag_1919_ = v___x_1950_;
goto v___jp_1917_;
}
else
{
uint64_t v___x_1951_; uint64_t v___x_1952_; lean_object* v___x_1953_; uint8_t v___x_1954_; 
v___x_1951_ = 0ULL;
v___x_1952_ = lean_uint64_sub(v___x_1951_, v___x_1946_);
v___x_1953_ = l_Lean_Runtime_Big_ofUInt64(v___x_1952_);
v___x_1954_ = lean_unbox(v___x_1943_);
v_isNeg_1918_ = v___x_1954_;
v_mag_1919_ = v___x_1953_;
goto v___jp_1917_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intEq___boxed(lean_object* v_R_1974_, lean_object* v_a_1975_, lean_object* v_b_1976_){
_start:
{
uint8_t v_res_1977_; lean_object* v_r_1978_; 
v_res_1977_ = l_Lean_Runtime_NumRepr_intEq(v_R_1974_, v_a_1975_, v_b_1976_);
v_r_1978_ = lean_box(v_res_1977_);
return v_r_1978_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intLe(lean_object* v_R_1979_, lean_object* v_a_1980_, lean_object* v_b_1981_){
_start:
{
uint8_t v___y_1983_; uint8_t v___y_1991_; lean_object* v___y_1995_; lean_object* v___y_1996_; uint8_t v___y_1997_; lean_object* v___y_2008_; uint8_t v___y_2009_; lean_object* v_mag_2010_; lean_object* v___y_2013_; uint8_t v___y_2014_; uint8_t v_isNeg_2015_; lean_object* v_mag_2016_; lean_object* v___y_2019_; uint8_t v___y_2020_; uint8_t v___y_2021_; uint32_t v___y_2022_; lean_object* v_isScalarInt_2031_; lean_object* v_unboxInt_2032_; lean_object* v_intToBig_2033_; uint8_t v_isNeg_2035_; lean_object* v_mag_2036_; lean_object* v___x_2060_; uint32_t v___y_2062_; uint8_t v___x_2072_; 
v_isScalarInt_2031_ = lean_ctor_get(v_R_1979_, 5);
lean_inc_ref_n(v_isScalarInt_2031_, 2);
v_unboxInt_2032_ = lean_ctor_get(v_R_1979_, 6);
lean_inc_ref(v_unboxInt_2032_);
v_intToBig_2033_ = lean_ctor_get(v_R_1979_, 8);
lean_inc_ref(v_intToBig_2033_);
lean_dec_ref(v_R_1979_);
lean_inc(v_a_1980_);
v___x_2060_ = lean_apply_1(v_isScalarInt_2031_, v_a_1980_);
v___x_2072_ = lean_unbox(v___x_2060_);
if (v___x_2072_ == 0)
{
lean_object* v___x_2073_; size_t v___x_2074_; size_t v___x_2075_; size_t v___x_2076_; size_t v___x_2077_; uint8_t v___x_2078_; 
lean_inc_ref(v_intToBig_2033_);
v___x_2073_ = lean_apply_1(v_intToBig_2033_, v_a_1980_);
v___x_2074_ = lean_sarray_size(v___x_2073_);
v___x_2075_ = ((size_t)7ULL);
v___x_2076_ = lean_usize_land(v___x_2074_, v___x_2075_);
v___x_2077_ = ((size_t)1ULL);
v___x_2078_ = lean_usize_dec_eq(v___x_2076_, v___x_2077_);
v_isNeg_2035_ = v___x_2078_;
v_mag_2036_ = v___x_2073_;
goto v___jp_2034_;
}
else
{
lean_object* v___x_2079_; size_t v___x_2080_; uint32_t v_v_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; uint8_t v___x_2084_; 
lean_inc_ref(v_unboxInt_2032_);
v___x_2079_ = lean_apply_1(v_unboxInt_2032_, v_a_1980_);
v___x_2080_ = lean_unbox_usize(v___x_2079_);
lean_dec(v___x_2079_);
v_v_2081_ = lean_usize_to_uint32(v___x_2080_);
v___x_2082_ = l_System_Platform_numBits;
v___x_2083_ = lean_unsigned_to_nat(64u);
v___x_2084_ = lean_nat_dec_eq(v___x_2082_, v___x_2083_);
if (v___x_2084_ == 0)
{
uint32_t v___x_2085_; uint32_t v___x_2086_; uint32_t v___x_2087_; uint8_t v___x_2088_; 
v___x_2085_ = 1073741824;
v___x_2086_ = lean_uint32_land(v_v_2081_, v___x_2085_);
v___x_2087_ = 0;
v___x_2088_ = lean_uint32_dec_eq(v___x_2086_, v___x_2087_);
if (v___x_2088_ == 0)
{
uint32_t v___x_2089_; uint32_t v___x_2090_; 
v___x_2089_ = 2147483648;
v___x_2090_ = lean_uint32_lor(v_v_2081_, v___x_2089_);
v___y_2062_ = v___x_2090_;
goto v___jp_2061_;
}
else
{
v___y_2062_ = v_v_2081_;
goto v___jp_2061_;
}
}
else
{
v___y_2062_ = v_v_2081_;
goto v___jp_2061_;
}
}
v___jp_1982_:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; uint8_t v___x_1987_; 
v___x_1984_ = lean_box(v___y_1983_);
v___x_1985_ = lean_obj_tag_nat(v___x_1984_);
lean_dec(v___x_1984_);
v___x_1986_ = lean_unsigned_to_nat(2u);
v___x_1987_ = lean_nat_dec_eq(v___x_1985_, v___x_1986_);
if (v___x_1987_ == 0)
{
uint8_t v___x_1988_; 
v___x_1988_ = 1;
return v___x_1988_;
}
else
{
uint8_t v___x_1989_; 
v___x_1989_ = 0;
return v___x_1989_;
}
}
v___jp_1990_:
{
if (v___y_1991_ == 0)
{
uint8_t v___x_1992_; 
v___x_1992_ = 2;
v___y_1983_ = v___x_1992_;
goto v___jp_1982_;
}
else
{
uint8_t v___x_1993_; 
v___x_1993_ = 0;
v___y_1983_ = v___x_1993_;
goto v___jp_1982_;
}
}
v___jp_1994_:
{
size_t v___x_1998_; size_t v___x_1999_; size_t v___x_2000_; size_t v___x_2001_; uint8_t v___x_2002_; 
v___x_1998_ = lean_sarray_size(v___y_1996_);
lean_dec_ref(v___y_1996_);
v___x_1999_ = ((size_t)3ULL);
v___x_2000_ = lean_usize_shift_right(v___x_1998_, v___x_1999_);
v___x_2001_ = ((size_t)0ULL);
v___x_2002_ = lean_usize_dec_eq(v___x_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_dec_ref(v___y_1995_);
v___y_1991_ = v___y_1997_;
goto v___jp_1990_;
}
else
{
size_t v___x_2003_; size_t v___x_2004_; uint8_t v___x_2005_; 
v___x_2003_ = lean_sarray_size(v___y_1995_);
lean_dec_ref(v___y_1995_);
v___x_2004_ = lean_usize_shift_right(v___x_2003_, v___x_1999_);
v___x_2005_ = lean_usize_dec_eq(v___x_2004_, v___x_2001_);
if (v___x_2005_ == 0)
{
v___y_1991_ = v___y_1997_;
goto v___jp_1990_;
}
else
{
uint8_t v___x_2006_; 
v___x_2006_ = 1;
v___y_1983_ = v___x_2006_;
goto v___jp_1982_;
}
}
}
v___jp_2007_:
{
if (v___y_2009_ == 0)
{
uint8_t v___x_2011_; 
v___x_2011_ = l_Lean_Runtime_Big_cmp(v___y_2008_, v_mag_2010_);
lean_dec_ref(v_mag_2010_);
lean_dec_ref(v___y_2008_);
v___y_1983_ = v___x_2011_;
goto v___jp_1982_;
}
else
{
v___y_1995_ = v_mag_2010_;
v___y_1996_ = v___y_2008_;
v___y_1997_ = v___y_2009_;
goto v___jp_1994_;
}
}
v___jp_2012_:
{
if (v_isNeg_2015_ == 0)
{
v___y_2008_ = v___y_2013_;
v___y_2009_ = v___y_2014_;
v_mag_2010_ = v_mag_2016_;
goto v___jp_2007_;
}
else
{
if (v___y_2014_ == 0)
{
v___y_1995_ = v_mag_2016_;
v___y_1996_ = v___y_2013_;
v___y_1997_ = v___y_2014_;
goto v___jp_1994_;
}
else
{
uint8_t v___x_2017_; 
v___x_2017_ = l_Lean_Runtime_Big_cmp(v_mag_2016_, v___y_2013_);
lean_dec_ref(v___y_2013_);
lean_dec_ref(v_mag_2016_);
v___y_1983_ = v___x_2017_;
goto v___jp_1982_;
}
}
}
v___jp_2018_:
{
uint64_t v___x_2023_; lean_object* v___x_2024_; uint64_t v___x_2025_; uint8_t v___x_2026_; 
v___x_2023_ = lean_int32_to_int64(v___y_2022_);
v___x_2024_ = lean_unsigned_to_nat(0u);
v___x_2025_ = lean_int64_of_nat(v___x_2024_);
v___x_2026_ = lean_int64_dec_lt(v___x_2023_, v___x_2025_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2027_; 
v___x_2027_ = l_Lean_Runtime_Big_ofUInt64(v___x_2023_);
v___y_2008_ = v___y_2019_;
v___y_2009_ = v___y_2021_;
v_mag_2010_ = v___x_2027_;
goto v___jp_2007_;
}
else
{
uint64_t v___x_2028_; uint64_t v___x_2029_; lean_object* v___x_2030_; 
v___x_2028_ = 0ULL;
v___x_2029_ = lean_uint64_sub(v___x_2028_, v___x_2023_);
v___x_2030_ = l_Lean_Runtime_Big_ofUInt64(v___x_2029_);
v___y_2013_ = v___y_2019_;
v___y_2014_ = v___y_2021_;
v_isNeg_2015_ = v___y_2020_;
v_mag_2016_ = v___x_2030_;
goto v___jp_2012_;
}
}
v___jp_2034_:
{
lean_object* v___x_2037_; uint8_t v___x_2038_; 
lean_inc(v_b_1981_);
v___x_2037_ = lean_apply_1(v_isScalarInt_2031_, v_b_1981_);
v___x_2038_ = lean_unbox(v___x_2037_);
if (v___x_2038_ == 0)
{
lean_object* v___x_2039_; size_t v___x_2040_; size_t v___x_2041_; size_t v___x_2042_; size_t v___x_2043_; uint8_t v___x_2044_; 
lean_dec_ref(v_unboxInt_2032_);
v___x_2039_ = lean_apply_1(v_intToBig_2033_, v_b_1981_);
v___x_2040_ = lean_sarray_size(v___x_2039_);
v___x_2041_ = ((size_t)7ULL);
v___x_2042_ = lean_usize_land(v___x_2040_, v___x_2041_);
v___x_2043_ = ((size_t)1ULL);
v___x_2044_ = lean_usize_dec_eq(v___x_2042_, v___x_2043_);
v___y_2013_ = v_mag_2036_;
v___y_2014_ = v_isNeg_2035_;
v_isNeg_2015_ = v___x_2044_;
v_mag_2016_ = v___x_2039_;
goto v___jp_2012_;
}
else
{
lean_object* v___x_2045_; size_t v___x_2046_; uint32_t v_v_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; uint8_t v___x_2050_; 
lean_dec_ref(v_intToBig_2033_);
v___x_2045_ = lean_apply_1(v_unboxInt_2032_, v_b_1981_);
v___x_2046_ = lean_unbox_usize(v___x_2045_);
lean_dec(v___x_2045_);
v_v_2047_ = lean_usize_to_uint32(v___x_2046_);
v___x_2048_ = l_System_Platform_numBits;
v___x_2049_ = lean_unsigned_to_nat(64u);
v___x_2050_ = lean_nat_dec_eq(v___x_2048_, v___x_2049_);
if (v___x_2050_ == 0)
{
uint32_t v___x_2051_; uint32_t v___x_2052_; uint32_t v___x_2053_; uint8_t v___x_2054_; 
v___x_2051_ = 1073741824;
v___x_2052_ = lean_uint32_land(v_v_2047_, v___x_2051_);
v___x_2053_ = 0;
v___x_2054_ = lean_uint32_dec_eq(v___x_2052_, v___x_2053_);
if (v___x_2054_ == 0)
{
uint32_t v___x_2055_; uint32_t v___x_2056_; uint8_t v___x_2057_; 
v___x_2055_ = 2147483648;
v___x_2056_ = lean_uint32_lor(v_v_2047_, v___x_2055_);
v___x_2057_ = lean_unbox(v___x_2037_);
v___y_2019_ = v_mag_2036_;
v___y_2020_ = v___x_2057_;
v___y_2021_ = v_isNeg_2035_;
v___y_2022_ = v___x_2056_;
goto v___jp_2018_;
}
else
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_unbox(v___x_2037_);
v___y_2019_ = v_mag_2036_;
v___y_2020_ = v___x_2058_;
v___y_2021_ = v_isNeg_2035_;
v___y_2022_ = v_v_2047_;
goto v___jp_2018_;
}
}
else
{
uint8_t v___x_2059_; 
v___x_2059_ = lean_unbox(v___x_2037_);
v___y_2019_ = v_mag_2036_;
v___y_2020_ = v___x_2059_;
v___y_2021_ = v_isNeg_2035_;
v___y_2022_ = v_v_2047_;
goto v___jp_2018_;
}
}
}
v___jp_2061_:
{
uint64_t v___x_2063_; lean_object* v___x_2064_; uint64_t v___x_2065_; uint8_t v___x_2066_; 
v___x_2063_ = lean_int32_to_int64(v___y_2062_);
v___x_2064_ = lean_unsigned_to_nat(0u);
v___x_2065_ = lean_int64_of_nat(v___x_2064_);
v___x_2066_ = lean_int64_dec_lt(v___x_2063_, v___x_2065_);
if (v___x_2066_ == 0)
{
lean_object* v___x_2067_; 
v___x_2067_ = l_Lean_Runtime_Big_ofUInt64(v___x_2063_);
v_isNeg_2035_ = v___x_2066_;
v_mag_2036_ = v___x_2067_;
goto v___jp_2034_;
}
else
{
uint64_t v___x_2068_; uint64_t v___x_2069_; lean_object* v___x_2070_; uint8_t v___x_2071_; 
v___x_2068_ = 0ULL;
v___x_2069_ = lean_uint64_sub(v___x_2068_, v___x_2063_);
v___x_2070_ = l_Lean_Runtime_Big_ofUInt64(v___x_2069_);
v___x_2071_ = lean_unbox(v___x_2060_);
v_isNeg_2035_ = v___x_2071_;
v_mag_2036_ = v___x_2070_;
goto v___jp_2034_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intLe___boxed(lean_object* v_R_2091_, lean_object* v_a_2092_, lean_object* v_b_2093_){
_start:
{
uint8_t v_res_2094_; lean_object* v_r_2095_; 
v_res_2094_ = l_Lean_Runtime_NumRepr_intLe(v_R_2091_, v_a_2092_, v_b_2093_);
v_r_2095_ = lean_box(v_res_2094_);
return v_r_2095_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intLt(lean_object* v_R_2096_, lean_object* v_a_2097_, lean_object* v_b_2098_){
_start:
{
uint8_t v___y_2100_; uint8_t v___y_2106_; lean_object* v___y_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; lean_object* v___y_2123_; uint8_t v___y_2124_; lean_object* v_mag_2125_; lean_object* v___y_2128_; uint8_t v___y_2129_; uint8_t v_isNeg_2130_; lean_object* v_mag_2131_; uint8_t v___y_2134_; lean_object* v___y_2135_; uint8_t v___y_2136_; uint32_t v___y_2137_; lean_object* v_isScalarInt_2146_; lean_object* v_unboxInt_2147_; lean_object* v_intToBig_2148_; uint8_t v_isNeg_2150_; lean_object* v_mag_2151_; lean_object* v___x_2175_; uint32_t v___y_2177_; uint8_t v___x_2187_; 
v_isScalarInt_2146_ = lean_ctor_get(v_R_2096_, 5);
lean_inc_ref_n(v_isScalarInt_2146_, 2);
v_unboxInt_2147_ = lean_ctor_get(v_R_2096_, 6);
lean_inc_ref(v_unboxInt_2147_);
v_intToBig_2148_ = lean_ctor_get(v_R_2096_, 8);
lean_inc_ref(v_intToBig_2148_);
lean_dec_ref(v_R_2096_);
lean_inc(v_a_2097_);
v___x_2175_ = lean_apply_1(v_isScalarInt_2146_, v_a_2097_);
v___x_2187_ = lean_unbox(v___x_2175_);
if (v___x_2187_ == 0)
{
lean_object* v___x_2188_; size_t v___x_2189_; size_t v___x_2190_; size_t v___x_2191_; size_t v___x_2192_; uint8_t v___x_2193_; 
lean_inc_ref(v_intToBig_2148_);
v___x_2188_ = lean_apply_1(v_intToBig_2148_, v_a_2097_);
v___x_2189_ = lean_sarray_size(v___x_2188_);
v___x_2190_ = ((size_t)7ULL);
v___x_2191_ = lean_usize_land(v___x_2189_, v___x_2190_);
v___x_2192_ = ((size_t)1ULL);
v___x_2193_ = lean_usize_dec_eq(v___x_2191_, v___x_2192_);
v_isNeg_2150_ = v___x_2193_;
v_mag_2151_ = v___x_2188_;
goto v___jp_2149_;
}
else
{
lean_object* v___x_2194_; size_t v___x_2195_; uint32_t v_v_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
lean_inc_ref(v_unboxInt_2147_);
v___x_2194_ = lean_apply_1(v_unboxInt_2147_, v_a_2097_);
v___x_2195_ = lean_unbox_usize(v___x_2194_);
lean_dec(v___x_2194_);
v_v_2196_ = lean_usize_to_uint32(v___x_2195_);
v___x_2197_ = l_System_Platform_numBits;
v___x_2198_ = lean_unsigned_to_nat(64u);
v___x_2199_ = lean_nat_dec_eq(v___x_2197_, v___x_2198_);
if (v___x_2199_ == 0)
{
uint32_t v___x_2200_; uint32_t v___x_2201_; uint32_t v___x_2202_; uint8_t v___x_2203_; 
v___x_2200_ = 1073741824;
v___x_2201_ = lean_uint32_land(v_v_2196_, v___x_2200_);
v___x_2202_ = 0;
v___x_2203_ = lean_uint32_dec_eq(v___x_2201_, v___x_2202_);
if (v___x_2203_ == 0)
{
uint32_t v___x_2204_; uint32_t v___x_2205_; 
v___x_2204_ = 2147483648;
v___x_2205_ = lean_uint32_lor(v_v_2196_, v___x_2204_);
v___y_2177_ = v___x_2205_;
goto v___jp_2176_;
}
else
{
v___y_2177_ = v_v_2196_;
goto v___jp_2176_;
}
}
else
{
v___y_2177_ = v_v_2196_;
goto v___jp_2176_;
}
}
v___jp_2099_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; uint8_t v___x_2104_; 
v___x_2101_ = lean_box(v___y_2100_);
v___x_2102_ = lean_obj_tag_nat(v___x_2101_);
lean_dec(v___x_2101_);
v___x_2103_ = lean_unsigned_to_nat(0u);
v___x_2104_ = lean_nat_dec_eq(v___x_2102_, v___x_2103_);
return v___x_2104_;
}
v___jp_2105_:
{
if (v___y_2106_ == 0)
{
uint8_t v___x_2107_; 
v___x_2107_ = 2;
v___y_2100_ = v___x_2107_;
goto v___jp_2099_;
}
else
{
uint8_t v___x_2108_; 
v___x_2108_ = 0;
v___y_2100_ = v___x_2108_;
goto v___jp_2099_;
}
}
v___jp_2109_:
{
size_t v___x_2113_; size_t v___x_2114_; size_t v___x_2115_; size_t v___x_2116_; uint8_t v___x_2117_; 
v___x_2113_ = lean_sarray_size(v___y_2111_);
lean_dec_ref(v___y_2111_);
v___x_2114_ = ((size_t)3ULL);
v___x_2115_ = lean_usize_shift_right(v___x_2113_, v___x_2114_);
v___x_2116_ = ((size_t)0ULL);
v___x_2117_ = lean_usize_dec_eq(v___x_2115_, v___x_2116_);
if (v___x_2117_ == 0)
{
lean_dec_ref(v___y_2110_);
v___y_2106_ = v___y_2112_;
goto v___jp_2105_;
}
else
{
size_t v___x_2118_; size_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2118_ = lean_sarray_size(v___y_2110_);
lean_dec_ref(v___y_2110_);
v___x_2119_ = lean_usize_shift_right(v___x_2118_, v___x_2114_);
v___x_2120_ = lean_usize_dec_eq(v___x_2119_, v___x_2116_);
if (v___x_2120_ == 0)
{
v___y_2106_ = v___y_2112_;
goto v___jp_2105_;
}
else
{
uint8_t v___x_2121_; 
v___x_2121_ = 1;
v___y_2100_ = v___x_2121_;
goto v___jp_2099_;
}
}
}
v___jp_2122_:
{
if (v___y_2124_ == 0)
{
uint8_t v___x_2126_; 
v___x_2126_ = l_Lean_Runtime_Big_cmp(v___y_2123_, v_mag_2125_);
lean_dec_ref(v_mag_2125_);
lean_dec_ref(v___y_2123_);
v___y_2100_ = v___x_2126_;
goto v___jp_2099_;
}
else
{
v___y_2110_ = v_mag_2125_;
v___y_2111_ = v___y_2123_;
v___y_2112_ = v___y_2124_;
goto v___jp_2109_;
}
}
v___jp_2127_:
{
if (v_isNeg_2130_ == 0)
{
v___y_2123_ = v___y_2128_;
v___y_2124_ = v___y_2129_;
v_mag_2125_ = v_mag_2131_;
goto v___jp_2122_;
}
else
{
if (v___y_2129_ == 0)
{
v___y_2110_ = v_mag_2131_;
v___y_2111_ = v___y_2128_;
v___y_2112_ = v___y_2129_;
goto v___jp_2109_;
}
else
{
uint8_t v___x_2132_; 
v___x_2132_ = l_Lean_Runtime_Big_cmp(v_mag_2131_, v___y_2128_);
lean_dec_ref(v___y_2128_);
lean_dec_ref(v_mag_2131_);
v___y_2100_ = v___x_2132_;
goto v___jp_2099_;
}
}
}
v___jp_2133_:
{
uint64_t v___x_2138_; lean_object* v___x_2139_; uint64_t v___x_2140_; uint8_t v___x_2141_; 
v___x_2138_ = lean_int32_to_int64(v___y_2137_);
v___x_2139_ = lean_unsigned_to_nat(0u);
v___x_2140_ = lean_int64_of_nat(v___x_2139_);
v___x_2141_ = lean_int64_dec_lt(v___x_2138_, v___x_2140_);
if (v___x_2141_ == 0)
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Lean_Runtime_Big_ofUInt64(v___x_2138_);
v___y_2123_ = v___y_2135_;
v___y_2124_ = v___y_2136_;
v_mag_2125_ = v___x_2142_;
goto v___jp_2122_;
}
else
{
uint64_t v___x_2143_; uint64_t v___x_2144_; lean_object* v___x_2145_; 
v___x_2143_ = 0ULL;
v___x_2144_ = lean_uint64_sub(v___x_2143_, v___x_2138_);
v___x_2145_ = l_Lean_Runtime_Big_ofUInt64(v___x_2144_);
v___y_2128_ = v___y_2135_;
v___y_2129_ = v___y_2136_;
v_isNeg_2130_ = v___y_2134_;
v_mag_2131_ = v___x_2145_;
goto v___jp_2127_;
}
}
v___jp_2149_:
{
lean_object* v___x_2152_; uint8_t v___x_2153_; 
lean_inc(v_b_2098_);
v___x_2152_ = lean_apply_1(v_isScalarInt_2146_, v_b_2098_);
v___x_2153_ = lean_unbox(v___x_2152_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; size_t v___x_2158_; uint8_t v___x_2159_; 
lean_dec_ref(v_unboxInt_2147_);
v___x_2154_ = lean_apply_1(v_intToBig_2148_, v_b_2098_);
v___x_2155_ = lean_sarray_size(v___x_2154_);
v___x_2156_ = ((size_t)7ULL);
v___x_2157_ = lean_usize_land(v___x_2155_, v___x_2156_);
v___x_2158_ = ((size_t)1ULL);
v___x_2159_ = lean_usize_dec_eq(v___x_2157_, v___x_2158_);
v___y_2128_ = v_mag_2151_;
v___y_2129_ = v_isNeg_2150_;
v_isNeg_2130_ = v___x_2159_;
v_mag_2131_ = v___x_2154_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2160_; size_t v___x_2161_; uint32_t v_v_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
lean_dec_ref(v_intToBig_2148_);
v___x_2160_ = lean_apply_1(v_unboxInt_2147_, v_b_2098_);
v___x_2161_ = lean_unbox_usize(v___x_2160_);
lean_dec(v___x_2160_);
v_v_2162_ = lean_usize_to_uint32(v___x_2161_);
v___x_2163_ = l_System_Platform_numBits;
v___x_2164_ = lean_unsigned_to_nat(64u);
v___x_2165_ = lean_nat_dec_eq(v___x_2163_, v___x_2164_);
if (v___x_2165_ == 0)
{
uint32_t v___x_2166_; uint32_t v___x_2167_; uint32_t v___x_2168_; uint8_t v___x_2169_; 
v___x_2166_ = 1073741824;
v___x_2167_ = lean_uint32_land(v_v_2162_, v___x_2166_);
v___x_2168_ = 0;
v___x_2169_ = lean_uint32_dec_eq(v___x_2167_, v___x_2168_);
if (v___x_2169_ == 0)
{
uint32_t v___x_2170_; uint32_t v___x_2171_; uint8_t v___x_2172_; 
v___x_2170_ = 2147483648;
v___x_2171_ = lean_uint32_lor(v_v_2162_, v___x_2170_);
v___x_2172_ = lean_unbox(v___x_2152_);
v___y_2134_ = v___x_2172_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v_isNeg_2150_;
v___y_2137_ = v___x_2171_;
goto v___jp_2133_;
}
else
{
uint8_t v___x_2173_; 
v___x_2173_ = lean_unbox(v___x_2152_);
v___y_2134_ = v___x_2173_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v_isNeg_2150_;
v___y_2137_ = v_v_2162_;
goto v___jp_2133_;
}
}
else
{
uint8_t v___x_2174_; 
v___x_2174_ = lean_unbox(v___x_2152_);
v___y_2134_ = v___x_2174_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v_isNeg_2150_;
v___y_2137_ = v_v_2162_;
goto v___jp_2133_;
}
}
}
v___jp_2176_:
{
uint64_t v___x_2178_; lean_object* v___x_2179_; uint64_t v___x_2180_; uint8_t v___x_2181_; 
v___x_2178_ = lean_int32_to_int64(v___y_2177_);
v___x_2179_ = lean_unsigned_to_nat(0u);
v___x_2180_ = lean_int64_of_nat(v___x_2179_);
v___x_2181_ = lean_int64_dec_lt(v___x_2178_, v___x_2180_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2182_; 
v___x_2182_ = l_Lean_Runtime_Big_ofUInt64(v___x_2178_);
v_isNeg_2150_ = v___x_2181_;
v_mag_2151_ = v___x_2182_;
goto v___jp_2149_;
}
else
{
uint64_t v___x_2183_; uint64_t v___x_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; 
v___x_2183_ = 0ULL;
v___x_2184_ = lean_uint64_sub(v___x_2183_, v___x_2178_);
v___x_2185_ = l_Lean_Runtime_Big_ofUInt64(v___x_2184_);
v___x_2186_ = lean_unbox(v___x_2175_);
v_isNeg_2150_ = v___x_2186_;
v_mag_2151_ = v___x_2185_;
goto v___jp_2149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intLt___boxed(lean_object* v_R_2206_, lean_object* v_a_2207_, lean_object* v_b_2208_){
_start:
{
uint8_t v_res_2209_; lean_object* v_r_2210_; 
v_res_2209_ = l_Lean_Runtime_NumRepr_intLt(v_R_2206_, v_a_2207_, v_b_2208_);
v_r_2210_ = lean_box(v_res_2209_);
return v_r_2210_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_intNonneg(lean_object* v_R_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_isScalarInt_2213_; lean_object* v_unboxInt_2214_; lean_object* v_intToBig_2215_; lean_object* v___x_2216_; uint32_t v___y_2218_; uint8_t v___x_2225_; 
v_isScalarInt_2213_ = lean_ctor_get(v_R_2211_, 5);
lean_inc_ref(v_isScalarInt_2213_);
v_unboxInt_2214_ = lean_ctor_get(v_R_2211_, 6);
lean_inc_ref(v_unboxInt_2214_);
v_intToBig_2215_ = lean_ctor_get(v_R_2211_, 8);
lean_inc_ref(v_intToBig_2215_);
lean_dec_ref(v_R_2211_);
lean_inc(v_a_2212_);
v___x_2216_ = lean_apply_1(v_isScalarInt_2213_, v_a_2212_);
v___x_2225_ = lean_unbox(v___x_2216_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2226_; size_t v___x_2227_; size_t v___x_2228_; size_t v___x_2229_; size_t v___x_2230_; uint8_t v___x_2231_; 
lean_dec_ref(v_unboxInt_2214_);
v___x_2226_ = lean_apply_1(v_intToBig_2215_, v_a_2212_);
v___x_2227_ = lean_sarray_size(v___x_2226_);
lean_dec_ref(v___x_2226_);
v___x_2228_ = ((size_t)7ULL);
v___x_2229_ = lean_usize_land(v___x_2227_, v___x_2228_);
v___x_2230_ = ((size_t)1ULL);
v___x_2231_ = lean_usize_dec_eq(v___x_2229_, v___x_2230_);
if (v___x_2231_ == 0)
{
uint8_t v___x_2232_; 
v___x_2232_ = 1;
return v___x_2232_;
}
else
{
uint8_t v___x_2233_; 
v___x_2233_ = lean_unbox(v___x_2216_);
return v___x_2233_;
}
}
else
{
lean_object* v___x_2234_; size_t v___x_2235_; uint32_t v_v_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; uint8_t v___x_2239_; 
lean_dec_ref(v_intToBig_2215_);
v___x_2234_ = lean_apply_1(v_unboxInt_2214_, v_a_2212_);
v___x_2235_ = lean_unbox_usize(v___x_2234_);
lean_dec(v___x_2234_);
v_v_2236_ = lean_usize_to_uint32(v___x_2235_);
v___x_2237_ = l_System_Platform_numBits;
v___x_2238_ = lean_unsigned_to_nat(64u);
v___x_2239_ = lean_nat_dec_eq(v___x_2237_, v___x_2238_);
if (v___x_2239_ == 0)
{
uint32_t v___x_2240_; uint32_t v___x_2241_; uint32_t v___x_2242_; uint8_t v___x_2243_; 
v___x_2240_ = 1073741824;
v___x_2241_ = lean_uint32_land(v_v_2236_, v___x_2240_);
v___x_2242_ = 0;
v___x_2243_ = lean_uint32_dec_eq(v___x_2241_, v___x_2242_);
if (v___x_2243_ == 0)
{
uint32_t v___x_2244_; uint32_t v___x_2245_; 
v___x_2244_ = 2147483648;
v___x_2245_ = lean_uint32_lor(v_v_2236_, v___x_2244_);
v___y_2218_ = v___x_2245_;
goto v___jp_2217_;
}
else
{
v___y_2218_ = v_v_2236_;
goto v___jp_2217_;
}
}
else
{
v___y_2218_ = v_v_2236_;
goto v___jp_2217_;
}
}
v___jp_2217_:
{
uint64_t v___x_2219_; lean_object* v___x_2220_; uint64_t v___x_2221_; uint8_t v___x_2222_; 
v___x_2219_ = lean_int32_to_int64(v___y_2218_);
v___x_2220_ = lean_unsigned_to_nat(0u);
v___x_2221_ = lean_int64_of_nat(v___x_2220_);
v___x_2222_ = lean_int64_dec_lt(v___x_2219_, v___x_2221_);
if (v___x_2222_ == 0)
{
uint8_t v___x_2223_; 
v___x_2223_ = lean_unbox(v___x_2216_);
return v___x_2223_;
}
else
{
uint8_t v___x_2224_; 
v___x_2224_ = 0;
return v___x_2224_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_intNonneg___boxed(lean_object* v_R_2246_, lean_object* v_a_2247_){
_start:
{
uint8_t v_res_2248_; lean_object* v_r_2249_; 
v_res_2248_ = l_Lean_Runtime_NumRepr_intNonneg(v_R_2246_, v_a_2247_);
v_r_2249_ = lean_box(v_res_2248_);
return v_r_2249_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_uint8OfNat(lean_object* v_R_2250_, lean_object* v_a_2251_){
_start:
{
lean_object* v___y_2253_; lean_object* v_isScalar_2256_; lean_object* v_unbox_2257_; lean_object* v_toBig_2258_; lean_object* v___x_2259_; uint8_t v___x_2260_; 
v_isScalar_2256_ = lean_ctor_get(v_R_2250_, 0);
lean_inc_ref(v_isScalar_2256_);
v_unbox_2257_ = lean_ctor_get(v_R_2250_, 1);
lean_inc_ref(v_unbox_2257_);
v_toBig_2258_ = lean_ctor_get(v_R_2250_, 3);
lean_inc_ref(v_toBig_2258_);
lean_dec_ref(v_R_2250_);
lean_inc(v_a_2251_);
v___x_2259_ = lean_apply_1(v_isScalar_2256_, v_a_2251_);
v___x_2260_ = lean_unbox(v___x_2259_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; 
lean_dec_ref(v_unbox_2257_);
v___x_2261_ = lean_apply_1(v_toBig_2258_, v_a_2251_);
v___y_2253_ = v___x_2261_;
goto v___jp_2252_;
}
else
{
lean_object* v___x_2262_; size_t v___x_2263_; uint64_t v___x_2264_; lean_object* v___x_2265_; 
lean_dec_ref(v_toBig_2258_);
v___x_2262_ = lean_apply_1(v_unbox_2257_, v_a_2251_);
v___x_2263_ = lean_unbox_usize(v___x_2262_);
lean_dec(v___x_2262_);
v___x_2264_ = lean_usize_to_uint64(v___x_2263_);
v___x_2265_ = l_Lean_Runtime_Big_ofUInt64(v___x_2264_);
v___y_2253_ = v___x_2265_;
goto v___jp_2252_;
}
v___jp_2252_:
{
uint64_t v___x_2254_; uint8_t v___x_2255_; 
v___x_2254_ = l_Lean_Runtime_Big_low64(v___y_2253_);
lean_dec_ref(v___y_2253_);
v___x_2255_ = lean_uint64_to_uint8(v___x_2254_);
return v___x_2255_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint8OfNat___boxed(lean_object* v_R_2266_, lean_object* v_a_2267_){
_start:
{
uint8_t v_res_2268_; lean_object* v_r_2269_; 
v_res_2268_ = l_Lean_Runtime_NumRepr_uint8OfNat(v_R_2266_, v_a_2267_);
v_r_2269_ = lean_box(v_res_2268_);
return v_r_2269_;
}
}
LEAN_EXPORT uint16_t l_Lean_Runtime_NumRepr_uint16OfNat(lean_object* v_R_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v___y_2273_; lean_object* v_isScalar_2276_; lean_object* v_unbox_2277_; lean_object* v_toBig_2278_; lean_object* v___x_2279_; uint8_t v___x_2280_; 
v_isScalar_2276_ = lean_ctor_get(v_R_2270_, 0);
lean_inc_ref(v_isScalar_2276_);
v_unbox_2277_ = lean_ctor_get(v_R_2270_, 1);
lean_inc_ref(v_unbox_2277_);
v_toBig_2278_ = lean_ctor_get(v_R_2270_, 3);
lean_inc_ref(v_toBig_2278_);
lean_dec_ref(v_R_2270_);
lean_inc(v_a_2271_);
v___x_2279_ = lean_apply_1(v_isScalar_2276_, v_a_2271_);
v___x_2280_ = lean_unbox(v___x_2279_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; 
lean_dec_ref(v_unbox_2277_);
v___x_2281_ = lean_apply_1(v_toBig_2278_, v_a_2271_);
v___y_2273_ = v___x_2281_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2282_; size_t v___x_2283_; uint64_t v___x_2284_; lean_object* v___x_2285_; 
lean_dec_ref(v_toBig_2278_);
v___x_2282_ = lean_apply_1(v_unbox_2277_, v_a_2271_);
v___x_2283_ = lean_unbox_usize(v___x_2282_);
lean_dec(v___x_2282_);
v___x_2284_ = lean_usize_to_uint64(v___x_2283_);
v___x_2285_ = l_Lean_Runtime_Big_ofUInt64(v___x_2284_);
v___y_2273_ = v___x_2285_;
goto v___jp_2272_;
}
v___jp_2272_:
{
uint64_t v___x_2274_; uint16_t v___x_2275_; 
v___x_2274_ = l_Lean_Runtime_Big_low64(v___y_2273_);
lean_dec_ref(v___y_2273_);
v___x_2275_ = lean_uint64_to_uint16(v___x_2274_);
return v___x_2275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint16OfNat___boxed(lean_object* v_R_2286_, lean_object* v_a_2287_){
_start:
{
uint16_t v_res_2288_; lean_object* v_r_2289_; 
v_res_2288_ = l_Lean_Runtime_NumRepr_uint16OfNat(v_R_2286_, v_a_2287_);
v_r_2289_ = lean_box(v_res_2288_);
return v_r_2289_;
}
}
LEAN_EXPORT uint32_t l_Lean_Runtime_NumRepr_uint32OfNat(lean_object* v_R_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v___y_2293_; lean_object* v_isScalar_2296_; lean_object* v_unbox_2297_; lean_object* v_toBig_2298_; lean_object* v___x_2299_; uint8_t v___x_2300_; 
v_isScalar_2296_ = lean_ctor_get(v_R_2290_, 0);
lean_inc_ref(v_isScalar_2296_);
v_unbox_2297_ = lean_ctor_get(v_R_2290_, 1);
lean_inc_ref(v_unbox_2297_);
v_toBig_2298_ = lean_ctor_get(v_R_2290_, 3);
lean_inc_ref(v_toBig_2298_);
lean_dec_ref(v_R_2290_);
lean_inc(v_a_2291_);
v___x_2299_ = lean_apply_1(v_isScalar_2296_, v_a_2291_);
v___x_2300_ = lean_unbox(v___x_2299_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; 
lean_dec_ref(v_unbox_2297_);
v___x_2301_ = lean_apply_1(v_toBig_2298_, v_a_2291_);
v___y_2293_ = v___x_2301_;
goto v___jp_2292_;
}
else
{
lean_object* v___x_2302_; size_t v___x_2303_; uint64_t v___x_2304_; lean_object* v___x_2305_; 
lean_dec_ref(v_toBig_2298_);
v___x_2302_ = lean_apply_1(v_unbox_2297_, v_a_2291_);
v___x_2303_ = lean_unbox_usize(v___x_2302_);
lean_dec(v___x_2302_);
v___x_2304_ = lean_usize_to_uint64(v___x_2303_);
v___x_2305_ = l_Lean_Runtime_Big_ofUInt64(v___x_2304_);
v___y_2293_ = v___x_2305_;
goto v___jp_2292_;
}
v___jp_2292_:
{
uint64_t v___x_2294_; uint32_t v___x_2295_; 
v___x_2294_ = l_Lean_Runtime_Big_low64(v___y_2293_);
lean_dec_ref(v___y_2293_);
v___x_2295_ = lean_uint64_to_uint32(v___x_2294_);
return v___x_2295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint32OfNat___boxed(lean_object* v_R_2306_, lean_object* v_a_2307_){
_start:
{
uint32_t v_res_2308_; lean_object* v_r_2309_; 
v_res_2308_ = l_Lean_Runtime_NumRepr_uint32OfNat(v_R_2306_, v_a_2307_);
v_r_2309_ = lean_box_uint32(v_res_2308_);
return v_r_2309_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_uint64OfNat(lean_object* v_R_2310_, lean_object* v_a_2311_){
_start:
{
lean_object* v_isScalar_2312_; lean_object* v_unbox_2313_; lean_object* v_toBig_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v_isScalar_2312_ = lean_ctor_get(v_R_2310_, 0);
lean_inc_ref(v_isScalar_2312_);
v_unbox_2313_ = lean_ctor_get(v_R_2310_, 1);
lean_inc_ref(v_unbox_2313_);
v_toBig_2314_ = lean_ctor_get(v_R_2310_, 3);
lean_inc_ref(v_toBig_2314_);
lean_dec_ref(v_R_2310_);
lean_inc(v_a_2311_);
v___x_2315_ = lean_apply_1(v_isScalar_2312_, v_a_2311_);
v___x_2316_ = lean_unbox(v___x_2315_);
if (v___x_2316_ == 0)
{
lean_object* v___x_2317_; uint64_t v___x_2318_; 
lean_dec_ref(v_unbox_2313_);
v___x_2317_ = lean_apply_1(v_toBig_2314_, v_a_2311_);
v___x_2318_ = l_Lean_Runtime_Big_low64(v___x_2317_);
lean_dec_ref(v___x_2317_);
return v___x_2318_;
}
else
{
lean_object* v___x_2319_; size_t v___x_2320_; uint64_t v___x_2321_; lean_object* v___x_2322_; uint64_t v___x_2323_; 
lean_dec_ref(v_toBig_2314_);
v___x_2319_ = lean_apply_1(v_unbox_2313_, v_a_2311_);
v___x_2320_ = lean_unbox_usize(v___x_2319_);
lean_dec(v___x_2319_);
v___x_2321_ = lean_usize_to_uint64(v___x_2320_);
v___x_2322_ = l_Lean_Runtime_Big_ofUInt64(v___x_2321_);
v___x_2323_ = l_Lean_Runtime_Big_low64(v___x_2322_);
lean_dec_ref(v___x_2322_);
return v___x_2323_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_uint64OfNat___boxed(lean_object* v_R_2324_, lean_object* v_a_2325_){
_start:
{
uint64_t v_res_2326_; lean_object* v_r_2327_; 
v_res_2326_ = l_Lean_Runtime_NumRepr_uint64OfNat(v_R_2324_, v_a_2325_);
v_r_2327_ = lean_box_uint64(v_res_2326_);
return v_r_2327_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_usizeOfNat(lean_object* v_R_2328_, lean_object* v_a_2329_){
_start:
{
lean_object* v___y_2331_; lean_object* v_isScalar_2334_; lean_object* v_unbox_2335_; lean_object* v_toBig_2336_; lean_object* v___x_2337_; uint8_t v___x_2338_; 
v_isScalar_2334_ = lean_ctor_get(v_R_2328_, 0);
lean_inc_ref(v_isScalar_2334_);
v_unbox_2335_ = lean_ctor_get(v_R_2328_, 1);
lean_inc_ref(v_unbox_2335_);
v_toBig_2336_ = lean_ctor_get(v_R_2328_, 3);
lean_inc_ref(v_toBig_2336_);
lean_dec_ref(v_R_2328_);
lean_inc(v_a_2329_);
v___x_2337_ = lean_apply_1(v_isScalar_2334_, v_a_2329_);
v___x_2338_ = lean_unbox(v___x_2337_);
if (v___x_2338_ == 0)
{
lean_object* v___x_2339_; 
lean_dec_ref(v_unbox_2335_);
v___x_2339_ = lean_apply_1(v_toBig_2336_, v_a_2329_);
v___y_2331_ = v___x_2339_;
goto v___jp_2330_;
}
else
{
lean_object* v___x_2340_; size_t v___x_2341_; uint64_t v___x_2342_; lean_object* v___x_2343_; 
lean_dec_ref(v_toBig_2336_);
v___x_2340_ = lean_apply_1(v_unbox_2335_, v_a_2329_);
v___x_2341_ = lean_unbox_usize(v___x_2340_);
lean_dec(v___x_2340_);
v___x_2342_ = lean_usize_to_uint64(v___x_2341_);
v___x_2343_ = l_Lean_Runtime_Big_ofUInt64(v___x_2342_);
v___y_2331_ = v___x_2343_;
goto v___jp_2330_;
}
v___jp_2330_:
{
uint64_t v___x_2332_; size_t v___x_2333_; 
v___x_2332_ = l_Lean_Runtime_Big_low64(v___y_2331_);
lean_dec_ref(v___y_2331_);
v___x_2333_ = lean_uint64_to_usize(v___x_2332_);
return v___x_2333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_usizeOfNat___boxed(lean_object* v_R_2344_, lean_object* v_a_2345_){
_start:
{
size_t v_res_2346_; lean_object* v_r_2347_; 
v_res_2346_ = l_Lean_Runtime_NumRepr_usizeOfNat(v_R_2344_, v_a_2345_);
v_r_2347_ = lean_box_usize(v_res_2346_);
return v_r_2347_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_low64Int(lean_object* v_R_2348_, lean_object* v_a_2349_){
_start:
{
lean_object* v_mag_2351_; uint32_t v___y_2356_; lean_object* v_isScalarInt_2366_; lean_object* v_unboxInt_2367_; lean_object* v_intToBig_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v_isScalarInt_2366_ = lean_ctor_get(v_R_2348_, 5);
lean_inc_ref(v_isScalarInt_2366_);
v_unboxInt_2367_ = lean_ctor_get(v_R_2348_, 6);
lean_inc_ref(v_unboxInt_2367_);
v_intToBig_2368_ = lean_ctor_get(v_R_2348_, 8);
lean_inc_ref(v_intToBig_2368_);
lean_dec_ref(v_R_2348_);
lean_inc(v_a_2349_);
v___x_2369_ = lean_apply_1(v_isScalarInt_2366_, v_a_2349_);
v___x_2370_ = lean_unbox(v___x_2369_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; size_t v___x_2372_; size_t v___x_2373_; size_t v___x_2374_; size_t v___x_2375_; uint8_t v___x_2376_; 
lean_dec_ref(v_unboxInt_2367_);
v___x_2371_ = lean_apply_1(v_intToBig_2368_, v_a_2349_);
v___x_2372_ = lean_sarray_size(v___x_2371_);
v___x_2373_ = ((size_t)7ULL);
v___x_2374_ = lean_usize_land(v___x_2372_, v___x_2373_);
v___x_2375_ = ((size_t)1ULL);
v___x_2376_ = lean_usize_dec_eq(v___x_2374_, v___x_2375_);
if (v___x_2376_ == 0)
{
uint64_t v___x_2377_; 
v___x_2377_ = l_Lean_Runtime_Big_low64(v___x_2371_);
lean_dec_ref(v___x_2371_);
return v___x_2377_;
}
else
{
v_mag_2351_ = v___x_2371_;
goto v___jp_2350_;
}
}
else
{
lean_object* v___x_2378_; size_t v___x_2379_; uint32_t v_v_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; uint8_t v___x_2383_; 
lean_dec_ref(v_intToBig_2368_);
v___x_2378_ = lean_apply_1(v_unboxInt_2367_, v_a_2349_);
v___x_2379_ = lean_unbox_usize(v___x_2378_);
lean_dec(v___x_2378_);
v_v_2380_ = lean_usize_to_uint32(v___x_2379_);
v___x_2381_ = l_System_Platform_numBits;
v___x_2382_ = lean_unsigned_to_nat(64u);
v___x_2383_ = lean_nat_dec_eq(v___x_2381_, v___x_2382_);
if (v___x_2383_ == 0)
{
uint32_t v___x_2384_; uint32_t v___x_2385_; uint32_t v___x_2386_; uint8_t v___x_2387_; 
v___x_2384_ = 1073741824;
v___x_2385_ = lean_uint32_land(v_v_2380_, v___x_2384_);
v___x_2386_ = 0;
v___x_2387_ = lean_uint32_dec_eq(v___x_2385_, v___x_2386_);
if (v___x_2387_ == 0)
{
uint32_t v___x_2388_; uint32_t v___x_2389_; 
v___x_2388_ = 2147483648;
v___x_2389_ = lean_uint32_lor(v_v_2380_, v___x_2388_);
v___y_2356_ = v___x_2389_;
goto v___jp_2355_;
}
else
{
v___y_2356_ = v_v_2380_;
goto v___jp_2355_;
}
}
else
{
v___y_2356_ = v_v_2380_;
goto v___jp_2355_;
}
}
v___jp_2350_:
{
uint64_t v___x_2352_; uint64_t v___x_2353_; uint64_t v___x_2354_; 
v___x_2352_ = 0ULL;
v___x_2353_ = l_Lean_Runtime_Big_low64(v_mag_2351_);
lean_dec_ref(v_mag_2351_);
v___x_2354_ = lean_uint64_sub(v___x_2352_, v___x_2353_);
return v___x_2354_;
}
v___jp_2355_:
{
uint64_t v___x_2357_; lean_object* v___x_2358_; uint64_t v___x_2359_; uint8_t v___x_2360_; 
v___x_2357_ = lean_int32_to_int64(v___y_2356_);
v___x_2358_ = lean_unsigned_to_nat(0u);
v___x_2359_ = lean_int64_of_nat(v___x_2358_);
v___x_2360_ = lean_int64_dec_lt(v___x_2357_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; uint64_t v___x_2362_; 
v___x_2361_ = l_Lean_Runtime_Big_ofUInt64(v___x_2357_);
v___x_2362_ = l_Lean_Runtime_Big_low64(v___x_2361_);
lean_dec_ref(v___x_2361_);
return v___x_2362_;
}
else
{
uint64_t v___x_2363_; uint64_t v___x_2364_; lean_object* v___x_2365_; 
v___x_2363_ = 0ULL;
v___x_2364_ = lean_uint64_sub(v___x_2363_, v___x_2357_);
v___x_2365_ = l_Lean_Runtime_Big_ofUInt64(v___x_2364_);
v_mag_2351_ = v___x_2365_;
goto v___jp_2350_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_low64Int___boxed(lean_object* v_R_2390_, lean_object* v_a_2391_){
_start:
{
uint64_t v_res_2392_; lean_object* v_r_2393_; 
v_res_2392_ = l_Lean_Runtime_NumRepr_low64Int(v_R_2390_, v_a_2391_);
v_r_2393_ = lean_box_uint64(v_res_2392_);
return v_r_2393_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_NumRepr_int8OfInt(lean_object* v_R_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_mag_2397_; uint32_t v___y_2403_; lean_object* v_isScalarInt_2414_; lean_object* v_unboxInt_2415_; lean_object* v_intToBig_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; 
v_isScalarInt_2414_ = lean_ctor_get(v_R_2394_, 5);
lean_inc_ref(v_isScalarInt_2414_);
v_unboxInt_2415_ = lean_ctor_get(v_R_2394_, 6);
lean_inc_ref(v_unboxInt_2415_);
v_intToBig_2416_ = lean_ctor_get(v_R_2394_, 8);
lean_inc_ref(v_intToBig_2416_);
lean_dec_ref(v_R_2394_);
lean_inc(v_a_2395_);
v___x_2417_ = lean_apply_1(v_isScalarInt_2414_, v_a_2395_);
v___x_2418_ = lean_unbox(v___x_2417_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2419_; size_t v___x_2420_; size_t v___x_2421_; size_t v___x_2422_; size_t v___x_2423_; uint8_t v___x_2424_; 
lean_dec_ref(v_unboxInt_2415_);
v___x_2419_ = lean_apply_1(v_intToBig_2416_, v_a_2395_);
v___x_2420_ = lean_sarray_size(v___x_2419_);
v___x_2421_ = ((size_t)7ULL);
v___x_2422_ = lean_usize_land(v___x_2420_, v___x_2421_);
v___x_2423_ = ((size_t)1ULL);
v___x_2424_ = lean_usize_dec_eq(v___x_2422_, v___x_2423_);
if (v___x_2424_ == 0)
{
uint64_t v___x_2425_; uint8_t v___x_2426_; 
v___x_2425_ = l_Lean_Runtime_Big_low64(v___x_2419_);
lean_dec_ref(v___x_2419_);
v___x_2426_ = lean_uint64_to_uint8(v___x_2425_);
return v___x_2426_;
}
else
{
v_mag_2397_ = v___x_2419_;
goto v___jp_2396_;
}
}
else
{
lean_object* v___x_2427_; size_t v___x_2428_; uint32_t v_v_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; uint8_t v___x_2432_; 
lean_dec_ref(v_intToBig_2416_);
v___x_2427_ = lean_apply_1(v_unboxInt_2415_, v_a_2395_);
v___x_2428_ = lean_unbox_usize(v___x_2427_);
lean_dec(v___x_2427_);
v_v_2429_ = lean_usize_to_uint32(v___x_2428_);
v___x_2430_ = l_System_Platform_numBits;
v___x_2431_ = lean_unsigned_to_nat(64u);
v___x_2432_ = lean_nat_dec_eq(v___x_2430_, v___x_2431_);
if (v___x_2432_ == 0)
{
uint32_t v___x_2433_; uint32_t v___x_2434_; uint32_t v___x_2435_; uint8_t v___x_2436_; 
v___x_2433_ = 1073741824;
v___x_2434_ = lean_uint32_land(v_v_2429_, v___x_2433_);
v___x_2435_ = 0;
v___x_2436_ = lean_uint32_dec_eq(v___x_2434_, v___x_2435_);
if (v___x_2436_ == 0)
{
uint32_t v___x_2437_; uint32_t v___x_2438_; 
v___x_2437_ = 2147483648;
v___x_2438_ = lean_uint32_lor(v_v_2429_, v___x_2437_);
v___y_2403_ = v___x_2438_;
goto v___jp_2402_;
}
else
{
v___y_2403_ = v_v_2429_;
goto v___jp_2402_;
}
}
else
{
v___y_2403_ = v_v_2429_;
goto v___jp_2402_;
}
}
v___jp_2396_:
{
uint64_t v___x_2398_; uint64_t v___x_2399_; uint64_t v___x_2400_; uint8_t v___x_2401_; 
v___x_2398_ = 0ULL;
v___x_2399_ = l_Lean_Runtime_Big_low64(v_mag_2397_);
lean_dec_ref(v_mag_2397_);
v___x_2400_ = lean_uint64_sub(v___x_2398_, v___x_2399_);
v___x_2401_ = lean_uint64_to_uint8(v___x_2400_);
return v___x_2401_;
}
v___jp_2402_:
{
uint64_t v___x_2404_; lean_object* v___x_2405_; uint64_t v___x_2406_; uint8_t v___x_2407_; 
v___x_2404_ = lean_int32_to_int64(v___y_2403_);
v___x_2405_ = lean_unsigned_to_nat(0u);
v___x_2406_ = lean_int64_of_nat(v___x_2405_);
v___x_2407_ = lean_int64_dec_lt(v___x_2404_, v___x_2406_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; uint64_t v___x_2409_; uint8_t v___x_2410_; 
v___x_2408_ = l_Lean_Runtime_Big_ofUInt64(v___x_2404_);
v___x_2409_ = l_Lean_Runtime_Big_low64(v___x_2408_);
lean_dec_ref(v___x_2408_);
v___x_2410_ = lean_uint64_to_uint8(v___x_2409_);
return v___x_2410_;
}
else
{
uint64_t v___x_2411_; uint64_t v___x_2412_; lean_object* v___x_2413_; 
v___x_2411_ = 0ULL;
v___x_2412_ = lean_uint64_sub(v___x_2411_, v___x_2404_);
v___x_2413_ = l_Lean_Runtime_Big_ofUInt64(v___x_2412_);
v_mag_2397_ = v___x_2413_;
goto v___jp_2396_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int8OfInt___boxed(lean_object* v_R_2439_, lean_object* v_a_2440_){
_start:
{
uint8_t v_res_2441_; lean_object* v_r_2442_; 
v_res_2441_ = l_Lean_Runtime_NumRepr_int8OfInt(v_R_2439_, v_a_2440_);
v_r_2442_ = lean_box(v_res_2441_);
return v_r_2442_;
}
}
LEAN_EXPORT uint16_t l_Lean_Runtime_NumRepr_int16OfInt(lean_object* v_R_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v_mag_2446_; uint32_t v___y_2452_; lean_object* v_isScalarInt_2463_; lean_object* v_unboxInt_2464_; lean_object* v_intToBig_2465_; lean_object* v___x_2466_; uint8_t v___x_2467_; 
v_isScalarInt_2463_ = lean_ctor_get(v_R_2443_, 5);
lean_inc_ref(v_isScalarInt_2463_);
v_unboxInt_2464_ = lean_ctor_get(v_R_2443_, 6);
lean_inc_ref(v_unboxInt_2464_);
v_intToBig_2465_ = lean_ctor_get(v_R_2443_, 8);
lean_inc_ref(v_intToBig_2465_);
lean_dec_ref(v_R_2443_);
lean_inc(v_a_2444_);
v___x_2466_ = lean_apply_1(v_isScalarInt_2463_, v_a_2444_);
v___x_2467_ = lean_unbox(v___x_2466_);
if (v___x_2467_ == 0)
{
lean_object* v___x_2468_; size_t v___x_2469_; size_t v___x_2470_; size_t v___x_2471_; size_t v___x_2472_; uint8_t v___x_2473_; 
lean_dec_ref(v_unboxInt_2464_);
v___x_2468_ = lean_apply_1(v_intToBig_2465_, v_a_2444_);
v___x_2469_ = lean_sarray_size(v___x_2468_);
v___x_2470_ = ((size_t)7ULL);
v___x_2471_ = lean_usize_land(v___x_2469_, v___x_2470_);
v___x_2472_ = ((size_t)1ULL);
v___x_2473_ = lean_usize_dec_eq(v___x_2471_, v___x_2472_);
if (v___x_2473_ == 0)
{
uint64_t v___x_2474_; uint16_t v___x_2475_; 
v___x_2474_ = l_Lean_Runtime_Big_low64(v___x_2468_);
lean_dec_ref(v___x_2468_);
v___x_2475_ = lean_uint64_to_uint16(v___x_2474_);
return v___x_2475_;
}
else
{
v_mag_2446_ = v___x_2468_;
goto v___jp_2445_;
}
}
else
{
lean_object* v___x_2476_; size_t v___x_2477_; uint32_t v_v_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
lean_dec_ref(v_intToBig_2465_);
v___x_2476_ = lean_apply_1(v_unboxInt_2464_, v_a_2444_);
v___x_2477_ = lean_unbox_usize(v___x_2476_);
lean_dec(v___x_2476_);
v_v_2478_ = lean_usize_to_uint32(v___x_2477_);
v___x_2479_ = l_System_Platform_numBits;
v___x_2480_ = lean_unsigned_to_nat(64u);
v___x_2481_ = lean_nat_dec_eq(v___x_2479_, v___x_2480_);
if (v___x_2481_ == 0)
{
uint32_t v___x_2482_; uint32_t v___x_2483_; uint32_t v___x_2484_; uint8_t v___x_2485_; 
v___x_2482_ = 1073741824;
v___x_2483_ = lean_uint32_land(v_v_2478_, v___x_2482_);
v___x_2484_ = 0;
v___x_2485_ = lean_uint32_dec_eq(v___x_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
uint32_t v___x_2486_; uint32_t v___x_2487_; 
v___x_2486_ = 2147483648;
v___x_2487_ = lean_uint32_lor(v_v_2478_, v___x_2486_);
v___y_2452_ = v___x_2487_;
goto v___jp_2451_;
}
else
{
v___y_2452_ = v_v_2478_;
goto v___jp_2451_;
}
}
else
{
v___y_2452_ = v_v_2478_;
goto v___jp_2451_;
}
}
v___jp_2445_:
{
uint64_t v___x_2447_; uint64_t v___x_2448_; uint64_t v___x_2449_; uint16_t v___x_2450_; 
v___x_2447_ = 0ULL;
v___x_2448_ = l_Lean_Runtime_Big_low64(v_mag_2446_);
lean_dec_ref(v_mag_2446_);
v___x_2449_ = lean_uint64_sub(v___x_2447_, v___x_2448_);
v___x_2450_ = lean_uint64_to_uint16(v___x_2449_);
return v___x_2450_;
}
v___jp_2451_:
{
uint64_t v___x_2453_; lean_object* v___x_2454_; uint64_t v___x_2455_; uint8_t v___x_2456_; 
v___x_2453_ = lean_int32_to_int64(v___y_2452_);
v___x_2454_ = lean_unsigned_to_nat(0u);
v___x_2455_ = lean_int64_of_nat(v___x_2454_);
v___x_2456_ = lean_int64_dec_lt(v___x_2453_, v___x_2455_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2457_; uint64_t v___x_2458_; uint16_t v___x_2459_; 
v___x_2457_ = l_Lean_Runtime_Big_ofUInt64(v___x_2453_);
v___x_2458_ = l_Lean_Runtime_Big_low64(v___x_2457_);
lean_dec_ref(v___x_2457_);
v___x_2459_ = lean_uint64_to_uint16(v___x_2458_);
return v___x_2459_;
}
else
{
uint64_t v___x_2460_; uint64_t v___x_2461_; lean_object* v___x_2462_; 
v___x_2460_ = 0ULL;
v___x_2461_ = lean_uint64_sub(v___x_2460_, v___x_2453_);
v___x_2462_ = l_Lean_Runtime_Big_ofUInt64(v___x_2461_);
v_mag_2446_ = v___x_2462_;
goto v___jp_2445_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int16OfInt___boxed(lean_object* v_R_2488_, lean_object* v_a_2489_){
_start:
{
uint16_t v_res_2490_; lean_object* v_r_2491_; 
v_res_2490_ = l_Lean_Runtime_NumRepr_int16OfInt(v_R_2488_, v_a_2489_);
v_r_2491_ = lean_box(v_res_2490_);
return v_r_2491_;
}
}
LEAN_EXPORT uint32_t l_Lean_Runtime_NumRepr_int32OfInt(lean_object* v_R_2492_, lean_object* v_a_2493_){
_start:
{
lean_object* v_mag_2495_; uint32_t v___y_2501_; lean_object* v_isScalarInt_2512_; lean_object* v_unboxInt_2513_; lean_object* v_intToBig_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; 
v_isScalarInt_2512_ = lean_ctor_get(v_R_2492_, 5);
lean_inc_ref(v_isScalarInt_2512_);
v_unboxInt_2513_ = lean_ctor_get(v_R_2492_, 6);
lean_inc_ref(v_unboxInt_2513_);
v_intToBig_2514_ = lean_ctor_get(v_R_2492_, 8);
lean_inc_ref(v_intToBig_2514_);
lean_dec_ref(v_R_2492_);
lean_inc(v_a_2493_);
v___x_2515_ = lean_apply_1(v_isScalarInt_2512_, v_a_2493_);
v___x_2516_ = lean_unbox(v___x_2515_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; size_t v___x_2518_; size_t v___x_2519_; size_t v___x_2520_; size_t v___x_2521_; uint8_t v___x_2522_; 
lean_dec_ref(v_unboxInt_2513_);
v___x_2517_ = lean_apply_1(v_intToBig_2514_, v_a_2493_);
v___x_2518_ = lean_sarray_size(v___x_2517_);
v___x_2519_ = ((size_t)7ULL);
v___x_2520_ = lean_usize_land(v___x_2518_, v___x_2519_);
v___x_2521_ = ((size_t)1ULL);
v___x_2522_ = lean_usize_dec_eq(v___x_2520_, v___x_2521_);
if (v___x_2522_ == 0)
{
uint64_t v___x_2523_; uint32_t v___x_2524_; 
v___x_2523_ = l_Lean_Runtime_Big_low64(v___x_2517_);
lean_dec_ref(v___x_2517_);
v___x_2524_ = lean_uint64_to_uint32(v___x_2523_);
return v___x_2524_;
}
else
{
v_mag_2495_ = v___x_2517_;
goto v___jp_2494_;
}
}
else
{
lean_object* v___x_2525_; size_t v___x_2526_; uint32_t v_v_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; uint8_t v___x_2530_; 
lean_dec_ref(v_intToBig_2514_);
v___x_2525_ = lean_apply_1(v_unboxInt_2513_, v_a_2493_);
v___x_2526_ = lean_unbox_usize(v___x_2525_);
lean_dec(v___x_2525_);
v_v_2527_ = lean_usize_to_uint32(v___x_2526_);
v___x_2528_ = l_System_Platform_numBits;
v___x_2529_ = lean_unsigned_to_nat(64u);
v___x_2530_ = lean_nat_dec_eq(v___x_2528_, v___x_2529_);
if (v___x_2530_ == 0)
{
uint32_t v___x_2531_; uint32_t v___x_2532_; uint32_t v___x_2533_; uint8_t v___x_2534_; 
v___x_2531_ = 1073741824;
v___x_2532_ = lean_uint32_land(v_v_2527_, v___x_2531_);
v___x_2533_ = 0;
v___x_2534_ = lean_uint32_dec_eq(v___x_2532_, v___x_2533_);
if (v___x_2534_ == 0)
{
uint32_t v___x_2535_; uint32_t v___x_2536_; 
v___x_2535_ = 2147483648;
v___x_2536_ = lean_uint32_lor(v_v_2527_, v___x_2535_);
v___y_2501_ = v___x_2536_;
goto v___jp_2500_;
}
else
{
v___y_2501_ = v_v_2527_;
goto v___jp_2500_;
}
}
else
{
v___y_2501_ = v_v_2527_;
goto v___jp_2500_;
}
}
v___jp_2494_:
{
uint64_t v___x_2496_; uint64_t v___x_2497_; uint64_t v___x_2498_; uint32_t v___x_2499_; 
v___x_2496_ = 0ULL;
v___x_2497_ = l_Lean_Runtime_Big_low64(v_mag_2495_);
lean_dec_ref(v_mag_2495_);
v___x_2498_ = lean_uint64_sub(v___x_2496_, v___x_2497_);
v___x_2499_ = lean_uint64_to_uint32(v___x_2498_);
return v___x_2499_;
}
v___jp_2500_:
{
uint64_t v___x_2502_; lean_object* v___x_2503_; uint64_t v___x_2504_; uint8_t v___x_2505_; 
v___x_2502_ = lean_int32_to_int64(v___y_2501_);
v___x_2503_ = lean_unsigned_to_nat(0u);
v___x_2504_ = lean_int64_of_nat(v___x_2503_);
v___x_2505_ = lean_int64_dec_lt(v___x_2502_, v___x_2504_);
if (v___x_2505_ == 0)
{
lean_object* v___x_2506_; uint64_t v___x_2507_; uint32_t v___x_2508_; 
v___x_2506_ = l_Lean_Runtime_Big_ofUInt64(v___x_2502_);
v___x_2507_ = l_Lean_Runtime_Big_low64(v___x_2506_);
lean_dec_ref(v___x_2506_);
v___x_2508_ = lean_uint64_to_uint32(v___x_2507_);
return v___x_2508_;
}
else
{
uint64_t v___x_2509_; uint64_t v___x_2510_; lean_object* v___x_2511_; 
v___x_2509_ = 0ULL;
v___x_2510_ = lean_uint64_sub(v___x_2509_, v___x_2502_);
v___x_2511_ = l_Lean_Runtime_Big_ofUInt64(v___x_2510_);
v_mag_2495_ = v___x_2511_;
goto v___jp_2494_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int32OfInt___boxed(lean_object* v_R_2537_, lean_object* v_a_2538_){
_start:
{
uint32_t v_res_2539_; lean_object* v_r_2540_; 
v_res_2539_ = l_Lean_Runtime_NumRepr_int32OfInt(v_R_2537_, v_a_2538_);
v_r_2540_ = lean_box_uint32(v_res_2539_);
return v_r_2540_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_NumRepr_int64OfInt(lean_object* v_R_2541_, lean_object* v_a_2542_){
_start:
{
lean_object* v_mag_2544_; uint32_t v___y_2549_; lean_object* v_isScalarInt_2559_; lean_object* v_unboxInt_2560_; lean_object* v_intToBig_2561_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v_isScalarInt_2559_ = lean_ctor_get(v_R_2541_, 5);
lean_inc_ref(v_isScalarInt_2559_);
v_unboxInt_2560_ = lean_ctor_get(v_R_2541_, 6);
lean_inc_ref(v_unboxInt_2560_);
v_intToBig_2561_ = lean_ctor_get(v_R_2541_, 8);
lean_inc_ref(v_intToBig_2561_);
lean_dec_ref(v_R_2541_);
lean_inc(v_a_2542_);
v___x_2562_ = lean_apply_1(v_isScalarInt_2559_, v_a_2542_);
v___x_2563_ = lean_unbox(v___x_2562_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; size_t v___x_2565_; size_t v___x_2566_; size_t v___x_2567_; size_t v___x_2568_; uint8_t v___x_2569_; 
lean_dec_ref(v_unboxInt_2560_);
v___x_2564_ = lean_apply_1(v_intToBig_2561_, v_a_2542_);
v___x_2565_ = lean_sarray_size(v___x_2564_);
v___x_2566_ = ((size_t)7ULL);
v___x_2567_ = lean_usize_land(v___x_2565_, v___x_2566_);
v___x_2568_ = ((size_t)1ULL);
v___x_2569_ = lean_usize_dec_eq(v___x_2567_, v___x_2568_);
if (v___x_2569_ == 0)
{
uint64_t v___x_2570_; 
v___x_2570_ = l_Lean_Runtime_Big_low64(v___x_2564_);
lean_dec_ref(v___x_2564_);
return v___x_2570_;
}
else
{
v_mag_2544_ = v___x_2564_;
goto v___jp_2543_;
}
}
else
{
lean_object* v___x_2571_; size_t v___x_2572_; uint32_t v_v_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; uint8_t v___x_2576_; 
lean_dec_ref(v_intToBig_2561_);
v___x_2571_ = lean_apply_1(v_unboxInt_2560_, v_a_2542_);
v___x_2572_ = lean_unbox_usize(v___x_2571_);
lean_dec(v___x_2571_);
v_v_2573_ = lean_usize_to_uint32(v___x_2572_);
v___x_2574_ = l_System_Platform_numBits;
v___x_2575_ = lean_unsigned_to_nat(64u);
v___x_2576_ = lean_nat_dec_eq(v___x_2574_, v___x_2575_);
if (v___x_2576_ == 0)
{
uint32_t v___x_2577_; uint32_t v___x_2578_; uint32_t v___x_2579_; uint8_t v___x_2580_; 
v___x_2577_ = 1073741824;
v___x_2578_ = lean_uint32_land(v_v_2573_, v___x_2577_);
v___x_2579_ = 0;
v___x_2580_ = lean_uint32_dec_eq(v___x_2578_, v___x_2579_);
if (v___x_2580_ == 0)
{
uint32_t v___x_2581_; uint32_t v___x_2582_; 
v___x_2581_ = 2147483648;
v___x_2582_ = lean_uint32_lor(v_v_2573_, v___x_2581_);
v___y_2549_ = v___x_2582_;
goto v___jp_2548_;
}
else
{
v___y_2549_ = v_v_2573_;
goto v___jp_2548_;
}
}
else
{
v___y_2549_ = v_v_2573_;
goto v___jp_2548_;
}
}
v___jp_2543_:
{
uint64_t v___x_2545_; uint64_t v___x_2546_; uint64_t v___x_2547_; 
v___x_2545_ = 0ULL;
v___x_2546_ = l_Lean_Runtime_Big_low64(v_mag_2544_);
lean_dec_ref(v_mag_2544_);
v___x_2547_ = lean_uint64_sub(v___x_2545_, v___x_2546_);
return v___x_2547_;
}
v___jp_2548_:
{
uint64_t v___x_2550_; lean_object* v___x_2551_; uint64_t v___x_2552_; uint8_t v___x_2553_; 
v___x_2550_ = lean_int32_to_int64(v___y_2549_);
v___x_2551_ = lean_unsigned_to_nat(0u);
v___x_2552_ = lean_int64_of_nat(v___x_2551_);
v___x_2553_ = lean_int64_dec_lt(v___x_2550_, v___x_2552_);
if (v___x_2553_ == 0)
{
lean_object* v___x_2554_; uint64_t v___x_2555_; 
v___x_2554_ = l_Lean_Runtime_Big_ofUInt64(v___x_2550_);
v___x_2555_ = l_Lean_Runtime_Big_low64(v___x_2554_);
lean_dec_ref(v___x_2554_);
return v___x_2555_;
}
else
{
uint64_t v___x_2556_; uint64_t v___x_2557_; lean_object* v___x_2558_; 
v___x_2556_ = 0ULL;
v___x_2557_ = lean_uint64_sub(v___x_2556_, v___x_2550_);
v___x_2558_ = l_Lean_Runtime_Big_ofUInt64(v___x_2557_);
v_mag_2544_ = v___x_2558_;
goto v___jp_2543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_int64OfInt___boxed(lean_object* v_R_2583_, lean_object* v_a_2584_){
_start:
{
uint64_t v_res_2585_; lean_object* v_r_2586_; 
v_res_2585_ = l_Lean_Runtime_NumRepr_int64OfInt(v_R_2583_, v_a_2584_);
v_r_2586_ = lean_box_uint64(v_res_2585_);
return v_r_2586_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_NumRepr_isizeOfInt(lean_object* v_R_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v_mag_2590_; uint32_t v___y_2596_; lean_object* v_isScalarInt_2607_; lean_object* v_unboxInt_2608_; lean_object* v_intToBig_2609_; lean_object* v___x_2610_; uint8_t v___x_2611_; 
v_isScalarInt_2607_ = lean_ctor_get(v_R_2587_, 5);
lean_inc_ref(v_isScalarInt_2607_);
v_unboxInt_2608_ = lean_ctor_get(v_R_2587_, 6);
lean_inc_ref(v_unboxInt_2608_);
v_intToBig_2609_ = lean_ctor_get(v_R_2587_, 8);
lean_inc_ref(v_intToBig_2609_);
lean_dec_ref(v_R_2587_);
lean_inc(v_a_2588_);
v___x_2610_ = lean_apply_1(v_isScalarInt_2607_, v_a_2588_);
v___x_2611_ = lean_unbox(v___x_2610_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; size_t v___x_2613_; size_t v___x_2614_; size_t v___x_2615_; size_t v___x_2616_; uint8_t v___x_2617_; 
lean_dec_ref(v_unboxInt_2608_);
v___x_2612_ = lean_apply_1(v_intToBig_2609_, v_a_2588_);
v___x_2613_ = lean_sarray_size(v___x_2612_);
v___x_2614_ = ((size_t)7ULL);
v___x_2615_ = lean_usize_land(v___x_2613_, v___x_2614_);
v___x_2616_ = ((size_t)1ULL);
v___x_2617_ = lean_usize_dec_eq(v___x_2615_, v___x_2616_);
if (v___x_2617_ == 0)
{
uint64_t v___x_2618_; size_t v___x_2619_; 
v___x_2618_ = l_Lean_Runtime_Big_low64(v___x_2612_);
lean_dec_ref(v___x_2612_);
v___x_2619_ = lean_uint64_to_usize(v___x_2618_);
return v___x_2619_;
}
else
{
v_mag_2590_ = v___x_2612_;
goto v___jp_2589_;
}
}
else
{
lean_object* v___x_2620_; size_t v___x_2621_; uint32_t v_v_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
lean_dec_ref(v_intToBig_2609_);
v___x_2620_ = lean_apply_1(v_unboxInt_2608_, v_a_2588_);
v___x_2621_ = lean_unbox_usize(v___x_2620_);
lean_dec(v___x_2620_);
v_v_2622_ = lean_usize_to_uint32(v___x_2621_);
v___x_2623_ = l_System_Platform_numBits;
v___x_2624_ = lean_unsigned_to_nat(64u);
v___x_2625_ = lean_nat_dec_eq(v___x_2623_, v___x_2624_);
if (v___x_2625_ == 0)
{
uint32_t v___x_2626_; uint32_t v___x_2627_; uint32_t v___x_2628_; uint8_t v___x_2629_; 
v___x_2626_ = 1073741824;
v___x_2627_ = lean_uint32_land(v_v_2622_, v___x_2626_);
v___x_2628_ = 0;
v___x_2629_ = lean_uint32_dec_eq(v___x_2627_, v___x_2628_);
if (v___x_2629_ == 0)
{
uint32_t v___x_2630_; uint32_t v___x_2631_; 
v___x_2630_ = 2147483648;
v___x_2631_ = lean_uint32_lor(v_v_2622_, v___x_2630_);
v___y_2596_ = v___x_2631_;
goto v___jp_2595_;
}
else
{
v___y_2596_ = v_v_2622_;
goto v___jp_2595_;
}
}
else
{
v___y_2596_ = v_v_2622_;
goto v___jp_2595_;
}
}
v___jp_2589_:
{
uint64_t v___x_2591_; uint64_t v___x_2592_; uint64_t v___x_2593_; size_t v___x_2594_; 
v___x_2591_ = 0ULL;
v___x_2592_ = l_Lean_Runtime_Big_low64(v_mag_2590_);
lean_dec_ref(v_mag_2590_);
v___x_2593_ = lean_uint64_sub(v___x_2591_, v___x_2592_);
v___x_2594_ = lean_uint64_to_usize(v___x_2593_);
return v___x_2594_;
}
v___jp_2595_:
{
uint64_t v___x_2597_; lean_object* v___x_2598_; uint64_t v___x_2599_; uint8_t v___x_2600_; 
v___x_2597_ = lean_int32_to_int64(v___y_2596_);
v___x_2598_ = lean_unsigned_to_nat(0u);
v___x_2599_ = lean_int64_of_nat(v___x_2598_);
v___x_2600_ = lean_int64_dec_lt(v___x_2597_, v___x_2599_);
if (v___x_2600_ == 0)
{
lean_object* v___x_2601_; uint64_t v___x_2602_; size_t v___x_2603_; 
v___x_2601_ = l_Lean_Runtime_Big_ofUInt64(v___x_2597_);
v___x_2602_ = l_Lean_Runtime_Big_low64(v___x_2601_);
lean_dec_ref(v___x_2601_);
v___x_2603_ = lean_uint64_to_usize(v___x_2602_);
return v___x_2603_;
}
else
{
uint64_t v___x_2604_; uint64_t v___x_2605_; lean_object* v___x_2606_; 
v___x_2604_ = 0ULL;
v___x_2605_ = lean_uint64_sub(v___x_2604_, v___x_2597_);
v___x_2606_ = l_Lean_Runtime_Big_ofUInt64(v___x_2605_);
v_mag_2590_ = v___x_2606_;
goto v___jp_2589_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_isizeOfInt___boxed(lean_object* v_R_2632_, lean_object* v_a_2633_){
_start:
{
size_t v_res_2634_; lean_object* v_r_2635_; 
v_res_2634_ = l_Lean_Runtime_NumRepr_isizeOfInt(v_R_2632_, v_a_2633_);
v_r_2635_ = lean_box_usize(v_res_2634_);
return v_r_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_isScalar___boxed(lean_object* v_n_2637_){
_start:
{
uint8_t v_res_2638_; lean_object* v_r_2639_; 
v_res_2638_ = lean_is_scalar(v_n_2637_);
lean_dec(v_n_2637_);
v_r_2639_ = lean_box(v_res_2638_);
return v_r_2639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_unbox___boxed(lean_object* v_n_2641_){
_start:
{
size_t v_res_2642_; lean_object* v_r_2643_; 
v_res_2642_ = lean_unbox(v_n_2641_);
lean_dec(v_n_2641_);
v_r_2643_ = lean_box_usize(v_res_2642_);
return v_r_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_box___boxed(lean_object* v_n_2645_){
_start:
{
size_t v_n_boxed_2646_; lean_object* v_res_2647_; 
v_n_boxed_2646_ = lean_unbox_usize(v_n_2645_);
lean_dec(v_n_2645_);
v_res_2647_ = lean_box(v_n_boxed_2646_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_isScalarInt___boxed(lean_object* v_n_2649_){
_start:
{
uint8_t v_res_2650_; lean_object* v_r_2651_; 
v_res_2650_ = lean_is_scalar(v_n_2649_);
lean_dec(v_n_2649_);
v_r_2651_ = lean_box(v_res_2650_);
return v_r_2651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_unboxInt___boxed(lean_object* v_n_2653_){
_start:
{
size_t v_res_2654_; lean_object* v_r_2655_; 
v_res_2654_ = lean_unbox(v_n_2653_);
lean_dec(v_n_2653_);
v_r_2655_ = lean_box_usize(v_res_2654_);
return v_r_2655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_ofSmallInt64___boxed(lean_object* v_n_2657_){
_start:
{
uint64_t v_n_boxed_2658_; lean_object* v_res_2659_; 
v_n_boxed_2658_ = lean_unbox_uint64(v_n_2657_);
lean_dec_ref(v_n_2657_);
v_res_2659_ = lean_int64_to_int_sint(v_n_boxed_2658_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_exponentTooBig___boxed(lean_object* v_op_2661_){
_start:
{
uint8_t v_op_boxed_2662_; lean_object* v_res_2663_; 
v_op_boxed_2662_ = lean_unbox(v_op_2661_);
v_res_2663_ = lean_bignum_panic_exponent_too_big(v_op_boxed_2662_);
return v_res_2663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_invalidNumeral___boxed(lean_object* v_u_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = lean_bignum_panic_invalid_numeral(v_u_2665_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* lean_big_usize_to_nat(size_t v_n_2667_){
_start:
{
size_t v___x_2668_; size_t v___x_2669_; size_t v___x_2670_; uint8_t v___x_2671_; 
v___x_2668_ = ((size_t)1ULL);
v___x_2669_ = ((size_t)18446744073709551615ULL);
v___x_2670_ = lean_usize_shift_right(v___x_2669_, v___x_2668_);
v___x_2671_ = lean_usize_dec_le(v_n_2667_, v___x_2670_);
if (v___x_2671_ == 0)
{
uint64_t v___x_2672_; lean_object* v___x_2673_; 
v___x_2672_ = lean_usize_to_uint64(v_n_2667_);
v___x_2673_ = l_Lean_Runtime_Big_ofUInt64(v___x_2672_);
return v___x_2673_;
}
else
{
lean_object* v___x_2674_; 
v___x_2674_ = lean_box(v_n_2667_);
return v___x_2674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigUSizeToNat___boxed(lean_object* v_n_2675_){
_start:
{
size_t v_n_boxed_2676_; lean_object* v_res_2677_; 
v_n_boxed_2676_ = lean_unbox_usize(v_n_2675_);
lean_dec(v_n_2675_);
v_res_2677_ = lean_big_usize_to_nat(v_n_boxed_2676_);
return v_res_2677_;
}
}
LEAN_EXPORT lean_object* lean_big_uint64_to_nat(uint64_t v_n_2678_){
_start:
{
size_t v___x_2679_; size_t v___x_2680_; size_t v___x_2681_; uint64_t v___x_2682_; uint8_t v___x_2683_; 
v___x_2679_ = ((size_t)1ULL);
v___x_2680_ = ((size_t)18446744073709551615ULL);
v___x_2681_ = lean_usize_shift_right(v___x_2680_, v___x_2679_);
v___x_2682_ = lean_usize_to_uint64(v___x_2681_);
v___x_2683_ = lean_uint64_dec_le(v_n_2678_, v___x_2682_);
if (v___x_2683_ == 0)
{
lean_object* v___x_2684_; 
v___x_2684_ = l_Lean_Runtime_Big_ofUInt64(v_n_2678_);
return v___x_2684_;
}
else
{
size_t v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_uint64_to_usize(v_n_2678_);
v___x_2686_ = lean_box(v___x_2685_);
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigUInt64ToNat___boxed(lean_object* v_n_2687_){
_start:
{
uint64_t v_n_boxed_2688_; lean_object* v_res_2689_; 
v_n_boxed_2688_ = lean_unbox_uint64(v_n_2687_);
lean_dec_ref(v_n_2687_);
v_res_2689_ = lean_big_uint64_to_nat(v_n_boxed_2688_);
return v_res_2689_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_of_decimal(lean_object* v_s_2690_){
_start:
{
lean_object* v_b_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; uint8_t v___x_2697_; 
v_b_2694_ = lean_string_to_utf8(v_s_2690_);
v___x_2695_ = lean_unsigned_to_nat(0u);
v___x_2696_ = lean_byte_array_size(v_b_2694_);
v___x_2697_ = lean_nat_dec_lt(v___x_2695_, v___x_2696_);
if (v___x_2697_ == 0)
{
lean_dec_ref(v_b_2694_);
goto v___jp_2691_;
}
else
{
uint8_t v___x_2698_; 
v___x_2698_ = l_Lean_Runtime_digitsFrom(v_b_2694_, v___x_2695_);
if (v___x_2698_ == 0)
{
lean_dec_ref(v_b_2694_);
goto v___jp_2691_;
}
else
{
lean_object* v___x_2699_; size_t v___x_2700_; size_t v___x_2701_; size_t v___x_2702_; size_t v___x_2703_; uint8_t v___x_2704_; 
v___x_2699_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2694_, v___x_2695_, v___x_2696_);
lean_dec_ref(v_b_2694_);
v___x_2700_ = lean_sarray_size(v___x_2699_);
v___x_2701_ = ((size_t)3ULL);
v___x_2702_ = lean_usize_shift_right(v___x_2700_, v___x_2701_);
v___x_2703_ = ((size_t)1ULL);
v___x_2704_ = lean_usize_dec_le(v___x_2702_, v___x_2703_);
if (v___x_2704_ == 0)
{
return v___x_2699_;
}
else
{
uint64_t v_v_2705_; size_t v___x_2706_; size_t v___x_2707_; uint64_t v___x_2708_; uint8_t v___x_2709_; 
v_v_2705_ = l_Lean_Runtime_Big_low64(v___x_2699_);
v___x_2706_ = ((size_t)18446744073709551615ULL);
v___x_2707_ = lean_usize_shift_right(v___x_2706_, v___x_2703_);
v___x_2708_ = lean_usize_to_uint64(v___x_2707_);
v___x_2709_ = lean_uint64_dec_le(v_v_2705_, v___x_2708_);
if (v___x_2709_ == 0)
{
return v___x_2699_;
}
else
{
size_t v___x_2710_; lean_object* v___x_2711_; 
lean_dec_ref(v___x_2699_);
v___x_2710_ = lean_uint64_to_usize(v_v_2705_);
v___x_2711_ = lean_box(v___x_2710_);
return v___x_2711_;
}
}
}
}
v___jp_2691_:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2692_ = lean_box(0);
v___x_2693_ = lean_bignum_panic_invalid_numeral(v___x_2692_);
return v___x_2693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(uint8_t v_neg_2712_, lean_object* v_m_2713_){
_start:
{
lean_object* v___y_2715_; size_t v___x_2718_; size_t v___x_2719_; size_t v_n_2720_; size_t v___x_2729_; uint8_t v___x_2730_; 
v___x_2718_ = lean_sarray_size(v_m_2713_);
v___x_2719_ = ((size_t)3ULL);
v_n_2720_ = lean_usize_shift_right(v___x_2718_, v___x_2719_);
v___x_2729_ = ((size_t)1ULL);
v___x_2730_ = lean_usize_dec_le(v_n_2720_, v___x_2729_);
if (v___x_2730_ == 0)
{
goto v___jp_2721_;
}
else
{
uint64_t v_v_2731_; uint8_t v___y_2733_; uint64_t v___y_2739_; uint64_t v___y_2742_; 
v_v_2731_ = l_Lean_Runtime_Big_low64(v_m_2713_);
if (v_neg_2712_ == 0)
{
lean_object* v___x_2744_; lean_object* v___x_2745_; uint8_t v___x_2746_; 
v___x_2744_ = l_System_Platform_numBits;
v___x_2745_ = lean_unsigned_to_nat(64u);
v___x_2746_ = lean_nat_dec_eq(v___x_2744_, v___x_2745_);
if (v___x_2746_ == 0)
{
uint64_t v___x_2747_; 
v___x_2747_ = 1073741824ULL;
v___y_2742_ = v___x_2747_;
goto v___jp_2741_;
}
else
{
uint64_t v___x_2748_; 
v___x_2748_ = 2147483648ULL;
v___y_2742_ = v___x_2748_;
goto v___jp_2741_;
}
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; 
v___x_2749_ = l_System_Platform_numBits;
v___x_2750_ = lean_unsigned_to_nat(64u);
v___x_2751_ = lean_nat_dec_eq(v___x_2749_, v___x_2750_);
if (v___x_2751_ == 0)
{
uint64_t v___x_2752_; 
v___x_2752_ = 1073741824ULL;
v___y_2739_ = v___x_2752_;
goto v___jp_2738_;
}
else
{
uint64_t v___x_2753_; 
v___x_2753_ = 2147483648ULL;
v___y_2739_ = v___x_2753_;
goto v___jp_2738_;
}
}
v___jp_2732_:
{
if (v___y_2733_ == 0)
{
goto v___jp_2721_;
}
else
{
lean_dec_ref(v_m_2713_);
if (v_neg_2712_ == 0)
{
lean_object* v___x_2734_; 
v___x_2734_ = lean_int64_to_int_sint(v_v_2731_);
return v___x_2734_;
}
else
{
uint64_t v___x_2735_; uint64_t v___x_2736_; lean_object* v___x_2737_; 
v___x_2735_ = 0ULL;
v___x_2736_ = lean_uint64_sub(v___x_2735_, v_v_2731_);
v___x_2737_ = lean_int64_to_int_sint(v___x_2736_);
return v___x_2737_;
}
}
}
v___jp_2738_:
{
uint8_t v___x_2740_; 
v___x_2740_ = lean_uint64_dec_le(v_v_2731_, v___y_2739_);
v___y_2733_ = v___x_2740_;
goto v___jp_2732_;
}
v___jp_2741_:
{
uint8_t v___x_2743_; 
v___x_2743_ = lean_uint64_dec_lt(v_v_2731_, v___y_2742_);
v___y_2733_ = v___x_2743_;
goto v___jp_2732_;
}
}
v___jp_2714_:
{
if (v_neg_2712_ == 0)
{
return v___y_2715_;
}
else
{
uint8_t v___x_2716_; lean_object* v___x_2717_; 
v___x_2716_ = 1;
v___x_2717_ = lean_byte_array_push(v___y_2715_, v___x_2716_);
return v___x_2717_;
}
}
v___jp_2721_:
{
size_t v___x_2722_; size_t v___x_2723_; size_t v___x_2724_; uint8_t v___x_2725_; 
v___x_2722_ = ((size_t)7ULL);
v___x_2723_ = lean_usize_land(v___x_2718_, v___x_2722_);
v___x_2724_ = ((size_t)0ULL);
v___x_2725_ = lean_usize_dec_eq(v___x_2723_, v___x_2724_);
if (v___x_2725_ == 0)
{
size_t v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
v___x_2726_ = lean_usize_shift_left(v_n_2720_, v___x_2719_);
v___x_2727_ = lean_usize_to_nat(v___x_2726_);
v___x_2728_ = lean_byte_array_shrink(v_m_2713_, v___x_2727_);
lean_dec(v___x_2727_);
v___y_2715_ = v___x_2728_;
goto v___jp_2714_;
}
else
{
v___y_2715_ = v_m_2713_;
goto v___jp_2714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0___boxed(lean_object* v_neg_2754_, lean_object* v_m_2755_){
_start:
{
uint8_t v_neg_boxed_2756_; lean_object* v_res_2757_; 
v_neg_boxed_2756_ = lean_unbox(v_neg_2754_);
v_res_2757_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v_neg_boxed_2756_, v_m_2755_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_of_decimal(lean_object* v_s_2758_){
_start:
{
lean_object* v_b_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; uint8_t v___y_2767_; lean_object* v___y_2768_; uint8_t v___x_2774_; 
v_b_2763_ = lean_string_to_utf8(v_s_2758_);
v___x_2764_ = lean_unsigned_to_nat(0u);
v___x_2765_ = lean_byte_array_size(v_b_2763_);
v___x_2774_ = lean_nat_dec_lt(v___x_2764_, v___x_2765_);
if (v___x_2774_ == 0)
{
v___y_2767_ = v___x_2774_;
v___y_2768_ = v___x_2764_;
goto v___jp_2766_;
}
else
{
uint8_t v___x_2775_; uint8_t v___x_2776_; uint8_t v___x_2777_; 
v___x_2775_ = lean_byte_array_fget(v_b_2763_, v___x_2764_);
v___x_2776_ = 45;
v___x_2777_ = lean_uint8_dec_eq(v___x_2775_, v___x_2776_);
if (v___x_2777_ == 0)
{
v___y_2767_ = v___x_2777_;
v___y_2768_ = v___x_2764_;
goto v___jp_2766_;
}
else
{
lean_object* v___x_2778_; 
v___x_2778_ = lean_unsigned_to_nat(1u);
v___y_2767_ = v___x_2777_;
v___y_2768_ = v___x_2778_;
goto v___jp_2766_;
}
}
v___jp_2759_:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2760_ = lean_box(0);
v___x_2761_ = lean_bignum_panic_invalid_numeral(v___x_2760_);
v___x_2762_ = lean_nat_to_int(v___x_2761_);
return v___x_2762_;
}
v___jp_2766_:
{
uint8_t v___x_2769_; 
v___x_2769_ = lean_nat_dec_lt(v___y_2768_, v___x_2765_);
if (v___x_2769_ == 0)
{
lean_dec(v___y_2768_);
lean_dec_ref(v_b_2763_);
goto v___jp_2759_;
}
else
{
uint8_t v___x_2770_; 
lean_inc(v___y_2768_);
v___x_2770_ = l_Lean_Runtime_digitsFrom(v_b_2763_, v___y_2768_);
if (v___x_2770_ == 0)
{
lean_dec(v___y_2768_);
lean_dec_ref(v_b_2763_);
goto v___jp_2759_;
}
else
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___x_2771_ = lean_nat_sub(v___x_2765_, v___y_2768_);
v___x_2772_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2763_, v___y_2768_, v___x_2771_);
lean_dec(v___x_2771_);
lean_dec_ref(v_b_2763_);
v___x_2773_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_2767_, v___x_2772_);
return v___x_2773_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object* v_n_2779_){
_start:
{
uint8_t v___x_2780_; 
v___x_2780_ = lean_is_scalar(v_n_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_Runtime_Big_toDecimal(v_n_2779_);
return v___x_2781_;
}
else
{
size_t v___x_2782_; uint64_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2782_ = lean_unbox(v_n_2779_);
lean_dec(v_n_2779_);
v___x_2783_ = lean_usize_to_uint64(v___x_2782_);
v___x_2784_ = l_Lean_Runtime_Big_ofUInt64(v___x_2783_);
v___x_2785_ = l_Lean_Runtime_Big_toDecimal(v___x_2784_);
return v___x_2785_;
}
}
}
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t v_n_2786_){
_start:
{
uint8_t v___x_2787_; uint64_t v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2787_ = 0;
v___x_2788_ = lean_usize_to_uint64(v_n_2786_);
v___x_2789_ = l_Lean_Runtime_Big_ofUInt64(v___x_2788_);
v___x_2790_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2787_, v___x_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigSizeTToInt___boxed(lean_object* v_n_2791_){
_start:
{
size_t v_n_boxed_2792_; lean_object* v_res_2793_; 
v_n_boxed_2792_ = lean_unbox_usize(v_n_2791_);
lean_dec(v_n_2791_);
v_res_2793_ = lean_big_size_t_to_int(v_n_boxed_2792_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t v_n_2794_){
_start:
{
lean_object* v___x_2795_; uint64_t v___x_2796_; uint8_t v___x_2797_; 
v___x_2795_ = lean_unsigned_to_nat(0u);
v___x_2796_ = lean_int64_of_nat(v___x_2795_);
v___x_2797_ = lean_int64_dec_lt(v_n_2794_, v___x_2796_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2798_ = l_Lean_Runtime_Big_ofUInt64(v_n_2794_);
v___x_2799_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2797_, v___x_2798_);
return v___x_2799_;
}
else
{
uint64_t v___x_2800_; uint64_t v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2800_ = 0ULL;
v___x_2801_ = lean_uint64_sub(v___x_2800_, v_n_2794_);
v___x_2802_ = l_Lean_Runtime_Big_ofUInt64(v___x_2801_);
v___x_2803_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2797_, v___x_2802_);
return v___x_2803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigInt64ToInt___boxed(lean_object* v_n_2804_){
_start:
{
uint64_t v_n_boxed_2805_; lean_object* v_res_2806_; 
v_n_boxed_2805_ = lean_unbox_uint64(v_n_2804_);
lean_dec_ref(v_n_2804_);
v_res_2806_ = lean_bignum_big_int64_to_int(v_n_boxed_2805_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t v_n_2807_){
_start:
{
uint64_t v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = lean_int32_to_int64(v_n_2807_);
v___x_2809_ = lean_bignum_big_int64_to_int(v___x_2808_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigIntToInt___boxed(lean_object* v_n_2810_){
_start:
{
uint32_t v_n_boxed_2811_; lean_object* v_res_2812_; 
v_n_boxed_2811_ = lean_unbox_uint32(v_n_2810_);
lean_dec(v_n_2810_);
v_res_2812_ = lean_bignum_big_int_to_int(v_n_boxed_2811_);
return v_res_2812_;
}
}
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object* v_s_2813_){
_start:
{
lean_object* v_str_2814_; lean_object* v_startInclusive_2815_; lean_object* v_endExclusive_2816_; uint8_t v___x_2817_; uint8_t v___x_2818_; lean_object* v___x_2819_; uint64_t v___x_2820_; lean_object* v___x_2821_; 
v_str_2814_ = lean_ctor_get(v_s_2813_, 0);
lean_inc_ref(v_str_2814_);
v_startInclusive_2815_ = lean_ctor_get(v_s_2813_, 1);
lean_inc_n(v_startInclusive_2815_, 2);
v_endExclusive_2816_ = lean_ctor_get(v_s_2813_, 2);
lean_inc(v_endExclusive_2816_);
lean_dec_ref(v_s_2813_);
v___x_2817_ = 1;
v___x_2818_ = 0;
v___x_2819_ = lean_unsigned_to_nat(0u);
v___x_2820_ = 0ULL;
v___x_2821_ = l_Lean_Runtime_scanDigits(v_str_2814_, v___x_2817_, v_endExclusive_2816_, v_startInclusive_2815_, v___x_2818_, v___x_2819_, v___x_2820_);
if (lean_obj_tag(v___x_2821_) == 0)
{
lean_object* v___x_2822_; 
lean_dec(v_endExclusive_2816_);
lean_dec(v_startInclusive_2815_);
lean_dec_ref(v_str_2814_);
v___x_2822_ = lean_box(0);
return v___x_2822_;
}
else
{
lean_object* v_val_2823_; lean_object* v___x_2825_; uint8_t v_isShared_2826_; uint8_t v_isSharedCheck_2873_; 
v_val_2823_ = lean_ctor_get(v___x_2821_, 0);
v_isSharedCheck_2873_ = !lean_is_exclusive(v___x_2821_);
if (v_isSharedCheck_2873_ == 0)
{
v___x_2825_ = v___x_2821_;
v_isShared_2826_ = v_isSharedCheck_2873_;
goto v_resetjp_2824_;
}
else
{
lean_inc(v_val_2823_);
lean_dec(v___x_2821_);
v___x_2825_ = lean_box(0);
v_isShared_2826_ = v_isSharedCheck_2873_;
goto v_resetjp_2824_;
}
v_resetjp_2824_:
{
lean_object* v_fst_2827_; lean_object* v_snd_2828_; lean_object* v___x_2829_; uint8_t v___x_2830_; 
v_fst_2827_ = lean_ctor_get(v_val_2823_, 0);
lean_inc(v_fst_2827_);
v_snd_2828_ = lean_ctor_get(v_val_2823_, 1);
lean_inc(v_snd_2828_);
lean_dec(v_val_2823_);
v___x_2829_ = lean_unsigned_to_nat(19u);
v___x_2830_ = lean_nat_dec_le(v_fst_2827_, v___x_2829_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v_b_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; size_t v___x_2835_; size_t v___x_2836_; size_t v___x_2837_; size_t v___x_2838_; uint8_t v___x_2839_; 
lean_dec(v_snd_2828_);
v___x_2831_ = lean_mk_empty_byte_array(v_fst_2827_);
lean_dec(v_fst_2827_);
v_b_2832_ = l_Lean_Runtime_collectDigits(v_str_2814_, v_endExclusive_2816_, v_startInclusive_2815_, v___x_2831_);
lean_dec(v_endExclusive_2816_);
lean_dec_ref(v_str_2814_);
v___x_2833_ = lean_byte_array_size(v_b_2832_);
v___x_2834_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2832_, v___x_2819_, v___x_2833_);
lean_dec_ref(v_b_2832_);
v___x_2835_ = lean_sarray_size(v___x_2834_);
v___x_2836_ = ((size_t)3ULL);
v___x_2837_ = lean_usize_shift_right(v___x_2835_, v___x_2836_);
v___x_2838_ = ((size_t)1ULL);
v___x_2839_ = lean_usize_dec_le(v___x_2837_, v___x_2838_);
if (v___x_2839_ == 0)
{
lean_object* v___x_2841_; 
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2834_);
v___x_2841_ = v___x_2825_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2834_);
v___x_2841_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
return v___x_2841_;
}
}
else
{
uint64_t v_v_2843_; size_t v___x_2844_; size_t v___x_2845_; uint64_t v___x_2846_; uint8_t v___x_2847_; 
v_v_2843_ = l_Lean_Runtime_Big_low64(v___x_2834_);
v___x_2844_ = ((size_t)18446744073709551615ULL);
v___x_2845_ = lean_usize_shift_right(v___x_2844_, v___x_2838_);
v___x_2846_ = lean_usize_to_uint64(v___x_2845_);
v___x_2847_ = lean_uint64_dec_le(v_v_2843_, v___x_2846_);
if (v___x_2847_ == 0)
{
lean_object* v___x_2849_; 
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2834_);
v___x_2849_ = v___x_2825_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2834_);
v___x_2849_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
return v___x_2849_;
}
}
else
{
size_t v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2854_; 
lean_dec_ref(v___x_2834_);
v___x_2851_ = lean_uint64_to_usize(v_v_2843_);
v___x_2852_ = lean_box(v___x_2851_);
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2852_);
v___x_2854_ = v___x_2825_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2852_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
}
else
{
size_t v___x_2856_; size_t v___x_2857_; size_t v___x_2858_; uint64_t v___x_2859_; uint64_t v___x_2860_; uint8_t v___x_2861_; 
lean_dec(v_fst_2827_);
lean_dec(v_endExclusive_2816_);
lean_dec(v_startInclusive_2815_);
lean_dec_ref(v_str_2814_);
v___x_2856_ = ((size_t)1ULL);
v___x_2857_ = ((size_t)18446744073709551615ULL);
v___x_2858_ = lean_usize_shift_right(v___x_2857_, v___x_2856_);
v___x_2859_ = lean_usize_to_uint64(v___x_2858_);
v___x_2860_ = lean_unbox_uint64(v_snd_2828_);
v___x_2861_ = lean_uint64_dec_le(v___x_2860_, v___x_2859_);
if (v___x_2861_ == 0)
{
uint64_t v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2865_; 
v___x_2862_ = lean_unbox_uint64(v_snd_2828_);
lean_dec(v_snd_2828_);
v___x_2863_ = l_Lean_Runtime_Big_ofUInt64(v___x_2862_);
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2863_);
v___x_2865_ = v___x_2825_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v___x_2863_);
v___x_2865_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
return v___x_2865_;
}
}
else
{
uint64_t v___x_2867_; size_t v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2871_; 
v___x_2867_ = lean_unbox_uint64(v_snd_2828_);
lean_dec(v_snd_2828_);
v___x_2868_ = lean_uint64_to_usize(v___x_2867_);
v___x_2869_ = lean_box(v___x_2868_);
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2869_);
v___x_2871_ = v___x_2825_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v___x_2869_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
return v___x_2871_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object* v_s_2874_){
_start:
{
uint8_t v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; uint64_t v___x_2878_; lean_object* v___x_2879_; 
v___x_2875_ = 0;
v___x_2876_ = lean_unsigned_to_nat(0u);
v___x_2877_ = lean_string_utf8_byte_size(v_s_2874_);
v___x_2878_ = 0ULL;
v___x_2879_ = l_Lean_Runtime_scanDigits(v_s_2874_, v___x_2875_, v___x_2877_, v___x_2876_, v___x_2875_, v___x_2876_, v___x_2878_);
if (lean_obj_tag(v___x_2879_) == 0)
{
lean_object* v___x_2880_; 
lean_dec_ref(v_s_2874_);
v___x_2880_ = lean_box(0);
return v___x_2880_;
}
else
{
lean_object* v_val_2881_; lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_2931_; 
v_val_2881_ = lean_ctor_get(v___x_2879_, 0);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2879_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2883_ = v___x_2879_;
v_isShared_2884_ = v_isSharedCheck_2931_;
goto v_resetjp_2882_;
}
else
{
lean_inc(v_val_2881_);
lean_dec(v___x_2879_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_2931_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v_fst_2885_; lean_object* v_snd_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v_fst_2885_ = lean_ctor_get(v_val_2881_, 0);
lean_inc(v_fst_2885_);
v_snd_2886_ = lean_ctor_get(v_val_2881_, 1);
lean_inc(v_snd_2886_);
lean_dec(v_val_2881_);
v___x_2887_ = lean_unsigned_to_nat(19u);
v___x_2888_ = lean_nat_dec_le(v_fst_2885_, v___x_2887_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v_b_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; size_t v___x_2893_; size_t v___x_2894_; size_t v___x_2895_; size_t v___x_2896_; uint8_t v___x_2897_; 
lean_dec(v_snd_2886_);
v___x_2889_ = lean_mk_empty_byte_array(v_fst_2885_);
lean_dec(v_fst_2885_);
v_b_2890_ = l_Lean_Runtime_collectDigits(v_s_2874_, v___x_2877_, v___x_2876_, v___x_2889_);
lean_dec_ref(v_s_2874_);
v___x_2891_ = lean_byte_array_size(v_b_2890_);
v___x_2892_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2890_, v___x_2876_, v___x_2891_);
lean_dec_ref(v_b_2890_);
v___x_2893_ = lean_sarray_size(v___x_2892_);
v___x_2894_ = ((size_t)3ULL);
v___x_2895_ = lean_usize_shift_right(v___x_2893_, v___x_2894_);
v___x_2896_ = ((size_t)1ULL);
v___x_2897_ = lean_usize_dec_le(v___x_2895_, v___x_2896_);
if (v___x_2897_ == 0)
{
lean_object* v___x_2899_; 
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2892_);
v___x_2899_ = v___x_2883_;
goto v_reusejp_2898_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v___x_2892_);
v___x_2899_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2898_;
}
v_reusejp_2898_:
{
return v___x_2899_;
}
}
else
{
uint64_t v_v_2901_; size_t v___x_2902_; size_t v___x_2903_; uint64_t v___x_2904_; uint8_t v___x_2905_; 
v_v_2901_ = l_Lean_Runtime_Big_low64(v___x_2892_);
v___x_2902_ = ((size_t)18446744073709551615ULL);
v___x_2903_ = lean_usize_shift_right(v___x_2902_, v___x_2896_);
v___x_2904_ = lean_usize_to_uint64(v___x_2903_);
v___x_2905_ = lean_uint64_dec_le(v_v_2901_, v___x_2904_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2907_; 
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2892_);
v___x_2907_ = v___x_2883_;
goto v_reusejp_2906_;
}
else
{
lean_object* v_reuseFailAlloc_2908_; 
v_reuseFailAlloc_2908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2908_, 0, v___x_2892_);
v___x_2907_ = v_reuseFailAlloc_2908_;
goto v_reusejp_2906_;
}
v_reusejp_2906_:
{
return v___x_2907_;
}
}
else
{
size_t v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2912_; 
lean_dec_ref(v___x_2892_);
v___x_2909_ = lean_uint64_to_usize(v_v_2901_);
v___x_2910_ = lean_box(v___x_2909_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2910_);
v___x_2912_ = v___x_2883_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v___x_2910_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
}
}
else
{
size_t v___x_2914_; size_t v___x_2915_; size_t v___x_2916_; uint64_t v___x_2917_; uint64_t v___x_2918_; uint8_t v___x_2919_; 
lean_dec(v_fst_2885_);
lean_dec_ref(v_s_2874_);
v___x_2914_ = ((size_t)1ULL);
v___x_2915_ = ((size_t)18446744073709551615ULL);
v___x_2916_ = lean_usize_shift_right(v___x_2915_, v___x_2914_);
v___x_2917_ = lean_usize_to_uint64(v___x_2916_);
v___x_2918_ = lean_unbox_uint64(v_snd_2886_);
v___x_2919_ = lean_uint64_dec_le(v___x_2918_, v___x_2917_);
if (v___x_2919_ == 0)
{
uint64_t v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2923_; 
v___x_2920_ = lean_unbox_uint64(v_snd_2886_);
lean_dec(v_snd_2886_);
v___x_2921_ = l_Lean_Runtime_Big_ofUInt64(v___x_2920_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2921_);
v___x_2923_ = v___x_2883_;
goto v_reusejp_2922_;
}
else
{
lean_object* v_reuseFailAlloc_2924_; 
v_reuseFailAlloc_2924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2924_, 0, v___x_2921_);
v___x_2923_ = v_reuseFailAlloc_2924_;
goto v_reusejp_2922_;
}
v_reusejp_2922_:
{
return v___x_2923_;
}
}
else
{
uint64_t v___x_2925_; size_t v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2929_; 
v___x_2925_ = lean_unbox_uint64(v_snd_2886_);
lean_dec(v_snd_2886_);
v___x_2926_ = lean_uint64_to_usize(v___x_2925_);
v___x_2927_ = lean_box(v___x_2926_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2927_);
v___x_2929_ = v___x_2883_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v___x_2927_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
return v___x_2929_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object* v_a_2932_){
_start:
{
lean_object* v___y_2934_; uint8_t v___x_2950_; 
v___x_2950_ = lean_is_scalar(v_a_2932_);
if (v___x_2950_ == 0)
{
v___y_2934_ = v_a_2932_;
goto v___jp_2933_;
}
else
{
size_t v___x_2951_; uint64_t v___x_2952_; lean_object* v___x_2953_; 
v___x_2951_ = lean_unbox(v_a_2932_);
lean_dec(v_a_2932_);
v___x_2952_ = lean_usize_to_uint64(v___x_2951_);
v___x_2953_ = l_Lean_Runtime_Big_ofUInt64(v___x_2952_);
v___y_2934_ = v___x_2953_;
goto v___jp_2933_;
}
v___jp_2933_:
{
uint64_t v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; size_t v___x_2938_; size_t v___x_2939_; size_t v___x_2940_; size_t v___x_2941_; uint8_t v___x_2942_; 
v___x_2935_ = 1ULL;
v___x_2936_ = l_Lean_Runtime_Big_ofUInt64(v___x_2935_);
v___x_2937_ = l_Lean_Runtime_Big_add(v___y_2934_, v___x_2936_);
lean_dec_ref(v___x_2936_);
lean_dec_ref(v___y_2934_);
v___x_2938_ = lean_sarray_size(v___x_2937_);
v___x_2939_ = ((size_t)3ULL);
v___x_2940_ = lean_usize_shift_right(v___x_2938_, v___x_2939_);
v___x_2941_ = ((size_t)1ULL);
v___x_2942_ = lean_usize_dec_le(v___x_2940_, v___x_2941_);
if (v___x_2942_ == 0)
{
return v___x_2937_;
}
else
{
uint64_t v_v_2943_; size_t v___x_2944_; size_t v___x_2945_; uint64_t v___x_2946_; uint8_t v___x_2947_; 
v_v_2943_ = l_Lean_Runtime_Big_low64(v___x_2937_);
v___x_2944_ = ((size_t)18446744073709551615ULL);
v___x_2945_ = lean_usize_shift_right(v___x_2944_, v___x_2941_);
v___x_2946_ = lean_usize_to_uint64(v___x_2945_);
v___x_2947_ = lean_uint64_dec_le(v_v_2943_, v___x_2946_);
if (v___x_2947_ == 0)
{
return v___x_2937_;
}
else
{
size_t v___x_2948_; lean_object* v___x_2949_; 
lean_dec_ref(v___x_2937_);
v___x_2948_ = lean_uint64_to_usize(v_v_2943_);
v___x_2949_ = lean_box(v___x_2948_);
return v___x_2949_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object* v_a_2954_, lean_object* v_b_2955_){
_start:
{
lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2973_; uint8_t v___x_2978_; 
v___x_2978_ = lean_is_scalar(v_a_2954_);
if (v___x_2978_ == 0)
{
v___y_2973_ = v_a_2954_;
goto v___jp_2972_;
}
else
{
size_t v___x_2979_; uint64_t v___x_2980_; lean_object* v___x_2981_; 
v___x_2979_ = lean_unbox(v_a_2954_);
lean_dec(v_a_2954_);
v___x_2980_ = lean_usize_to_uint64(v___x_2979_);
v___x_2981_ = l_Lean_Runtime_Big_ofUInt64(v___x_2980_);
v___y_2973_ = v___x_2981_;
goto v___jp_2972_;
}
v___jp_2956_:
{
lean_object* v___x_2959_; size_t v___x_2960_; size_t v___x_2961_; size_t v___x_2962_; size_t v___x_2963_; uint8_t v___x_2964_; 
v___x_2959_ = l_Lean_Runtime_Big_add(v___y_2957_, v___y_2958_);
lean_dec_ref(v___y_2958_);
lean_dec_ref(v___y_2957_);
v___x_2960_ = lean_sarray_size(v___x_2959_);
v___x_2961_ = ((size_t)3ULL);
v___x_2962_ = lean_usize_shift_right(v___x_2960_, v___x_2961_);
v___x_2963_ = ((size_t)1ULL);
v___x_2964_ = lean_usize_dec_le(v___x_2962_, v___x_2963_);
if (v___x_2964_ == 0)
{
return v___x_2959_;
}
else
{
uint64_t v_v_2965_; size_t v___x_2966_; size_t v___x_2967_; uint64_t v___x_2968_; uint8_t v___x_2969_; 
v_v_2965_ = l_Lean_Runtime_Big_low64(v___x_2959_);
v___x_2966_ = ((size_t)18446744073709551615ULL);
v___x_2967_ = lean_usize_shift_right(v___x_2966_, v___x_2963_);
v___x_2968_ = lean_usize_to_uint64(v___x_2967_);
v___x_2969_ = lean_uint64_dec_le(v_v_2965_, v___x_2968_);
if (v___x_2969_ == 0)
{
return v___x_2959_;
}
else
{
size_t v___x_2970_; lean_object* v___x_2971_; 
lean_dec_ref(v___x_2959_);
v___x_2970_ = lean_uint64_to_usize(v_v_2965_);
v___x_2971_ = lean_box(v___x_2970_);
return v___x_2971_;
}
}
}
v___jp_2972_:
{
uint8_t v___x_2974_; 
v___x_2974_ = lean_is_scalar(v_b_2955_);
if (v___x_2974_ == 0)
{
v___y_2957_ = v___y_2973_;
v___y_2958_ = v_b_2955_;
goto v___jp_2956_;
}
else
{
size_t v___x_2975_; uint64_t v___x_2976_; lean_object* v___x_2977_; 
v___x_2975_ = lean_unbox(v_b_2955_);
lean_dec(v_b_2955_);
v___x_2976_ = lean_usize_to_uint64(v___x_2975_);
v___x_2977_ = l_Lean_Runtime_Big_ofUInt64(v___x_2976_);
v___y_2957_ = v___y_2973_;
v___y_2958_ = v___x_2977_;
goto v___jp_2956_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object* v_a_2982_, lean_object* v_b_2983_){
_start:
{
lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_3001_; uint8_t v___x_3006_; 
v___x_3006_ = lean_is_scalar(v_a_2982_);
if (v___x_3006_ == 0)
{
v___y_3001_ = v_a_2982_;
goto v___jp_3000_;
}
else
{
size_t v___x_3007_; uint64_t v___x_3008_; lean_object* v___x_3009_; 
v___x_3007_ = lean_unbox(v_a_2982_);
lean_dec(v_a_2982_);
v___x_3008_ = lean_usize_to_uint64(v___x_3007_);
v___x_3009_ = l_Lean_Runtime_Big_ofUInt64(v___x_3008_);
v___y_3001_ = v___x_3009_;
goto v___jp_3000_;
}
v___jp_2984_:
{
lean_object* v___x_2987_; size_t v___x_2988_; size_t v___x_2989_; size_t v___x_2990_; size_t v___x_2991_; uint8_t v___x_2992_; 
v___x_2987_ = l_Lean_Runtime_Big_sub(v___y_2985_, v___y_2986_);
lean_dec_ref(v___y_2986_);
lean_dec_ref(v___y_2985_);
v___x_2988_ = lean_sarray_size(v___x_2987_);
v___x_2989_ = ((size_t)3ULL);
v___x_2990_ = lean_usize_shift_right(v___x_2988_, v___x_2989_);
v___x_2991_ = ((size_t)1ULL);
v___x_2992_ = lean_usize_dec_le(v___x_2990_, v___x_2991_);
if (v___x_2992_ == 0)
{
return v___x_2987_;
}
else
{
uint64_t v_v_2993_; size_t v___x_2994_; size_t v___x_2995_; uint64_t v___x_2996_; uint8_t v___x_2997_; 
v_v_2993_ = l_Lean_Runtime_Big_low64(v___x_2987_);
v___x_2994_ = ((size_t)18446744073709551615ULL);
v___x_2995_ = lean_usize_shift_right(v___x_2994_, v___x_2991_);
v___x_2996_ = lean_usize_to_uint64(v___x_2995_);
v___x_2997_ = lean_uint64_dec_le(v_v_2993_, v___x_2996_);
if (v___x_2997_ == 0)
{
return v___x_2987_;
}
else
{
size_t v___x_2998_; lean_object* v___x_2999_; 
lean_dec_ref(v___x_2987_);
v___x_2998_ = lean_uint64_to_usize(v_v_2993_);
v___x_2999_ = lean_box(v___x_2998_);
return v___x_2999_;
}
}
}
v___jp_3000_:
{
uint8_t v___x_3002_; 
v___x_3002_ = lean_is_scalar(v_b_2983_);
if (v___x_3002_ == 0)
{
v___y_2985_ = v___y_3001_;
v___y_2986_ = v_b_2983_;
goto v___jp_2984_;
}
else
{
size_t v___x_3003_; uint64_t v___x_3004_; lean_object* v___x_3005_; 
v___x_3003_ = lean_unbox(v_b_2983_);
lean_dec(v_b_2983_);
v___x_3004_ = lean_usize_to_uint64(v___x_3003_);
v___x_3005_ = l_Lean_Runtime_Big_ofUInt64(v___x_3004_);
v___y_2985_ = v___y_3001_;
v___y_2986_ = v___x_3005_;
goto v___jp_2984_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object* v_a_3010_, lean_object* v_b_3011_){
_start:
{
lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3029_; uint8_t v___x_3034_; 
v___x_3034_ = lean_is_scalar(v_a_3010_);
if (v___x_3034_ == 0)
{
v___y_3029_ = v_a_3010_;
goto v___jp_3028_;
}
else
{
size_t v___x_3035_; uint64_t v___x_3036_; lean_object* v___x_3037_; 
v___x_3035_ = lean_unbox(v_a_3010_);
lean_dec(v_a_3010_);
v___x_3036_ = lean_usize_to_uint64(v___x_3035_);
v___x_3037_ = l_Lean_Runtime_Big_ofUInt64(v___x_3036_);
v___y_3029_ = v___x_3037_;
goto v___jp_3028_;
}
v___jp_3012_:
{
lean_object* v___x_3015_; size_t v___x_3016_; size_t v___x_3017_; size_t v___x_3018_; size_t v___x_3019_; uint8_t v___x_3020_; 
v___x_3015_ = l_Lean_Runtime_Big_mul(v___y_3013_, v___y_3014_);
lean_dec_ref(v___y_3014_);
lean_dec_ref(v___y_3013_);
v___x_3016_ = lean_sarray_size(v___x_3015_);
v___x_3017_ = ((size_t)3ULL);
v___x_3018_ = lean_usize_shift_right(v___x_3016_, v___x_3017_);
v___x_3019_ = ((size_t)1ULL);
v___x_3020_ = lean_usize_dec_le(v___x_3018_, v___x_3019_);
if (v___x_3020_ == 0)
{
return v___x_3015_;
}
else
{
uint64_t v_v_3021_; size_t v___x_3022_; size_t v___x_3023_; uint64_t v___x_3024_; uint8_t v___x_3025_; 
v_v_3021_ = l_Lean_Runtime_Big_low64(v___x_3015_);
v___x_3022_ = ((size_t)18446744073709551615ULL);
v___x_3023_ = lean_usize_shift_right(v___x_3022_, v___x_3019_);
v___x_3024_ = lean_usize_to_uint64(v___x_3023_);
v___x_3025_ = lean_uint64_dec_le(v_v_3021_, v___x_3024_);
if (v___x_3025_ == 0)
{
return v___x_3015_;
}
else
{
size_t v___x_3026_; lean_object* v___x_3027_; 
lean_dec_ref(v___x_3015_);
v___x_3026_ = lean_uint64_to_usize(v_v_3021_);
v___x_3027_ = lean_box(v___x_3026_);
return v___x_3027_;
}
}
}
v___jp_3028_:
{
uint8_t v___x_3030_; 
v___x_3030_ = lean_is_scalar(v_b_3011_);
if (v___x_3030_ == 0)
{
v___y_3013_ = v___y_3029_;
v___y_3014_ = v_b_3011_;
goto v___jp_3012_;
}
else
{
size_t v___x_3031_; uint64_t v___x_3032_; lean_object* v___x_3033_; 
v___x_3031_ = lean_unbox(v_b_3011_);
lean_dec(v_b_3011_);
v___x_3032_ = lean_usize_to_uint64(v___x_3031_);
v___x_3033_ = l_Lean_Runtime_Big_ofUInt64(v___x_3032_);
v___y_3013_ = v___y_3029_;
v___y_3014_ = v___x_3033_;
goto v___jp_3012_;
}
}
}
}
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t v_a_3038_, size_t v_b_3039_){
_start:
{
uint64_t v___x_3040_; lean_object* v___x_3041_; uint64_t v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; size_t v___x_3045_; size_t v___x_3046_; size_t v___x_3047_; size_t v___x_3048_; uint8_t v___x_3049_; 
v___x_3040_ = lean_usize_to_uint64(v_a_3038_);
v___x_3041_ = l_Lean_Runtime_Big_ofUInt64(v___x_3040_);
v___x_3042_ = lean_usize_to_uint64(v_b_3039_);
v___x_3043_ = l_Lean_Runtime_Big_ofUInt64(v___x_3042_);
v___x_3044_ = l_Lean_Runtime_Big_mul(v___x_3041_, v___x_3043_);
lean_dec_ref(v___x_3043_);
lean_dec_ref(v___x_3041_);
v___x_3045_ = lean_sarray_size(v___x_3044_);
v___x_3046_ = ((size_t)3ULL);
v___x_3047_ = lean_usize_shift_right(v___x_3045_, v___x_3046_);
v___x_3048_ = ((size_t)1ULL);
v___x_3049_ = lean_usize_dec_le(v___x_3047_, v___x_3048_);
if (v___x_3049_ == 0)
{
return v___x_3044_;
}
else
{
uint64_t v_v_3050_; size_t v___x_3051_; size_t v___x_3052_; uint64_t v___x_3053_; uint8_t v___x_3054_; 
v_v_3050_ = l_Lean_Runtime_Big_low64(v___x_3044_);
v___x_3051_ = ((size_t)18446744073709551615ULL);
v___x_3052_ = lean_usize_shift_right(v___x_3051_, v___x_3048_);
v___x_3053_ = lean_usize_to_uint64(v___x_3052_);
v___x_3054_ = lean_uint64_dec_le(v_v_3050_, v___x_3053_);
if (v___x_3054_ == 0)
{
return v___x_3044_;
}
else
{
size_t v___x_3055_; lean_object* v___x_3056_; 
lean_dec_ref(v___x_3044_);
v___x_3055_ = lean_uint64_to_usize(v_v_3050_);
v___x_3056_ = lean_box(v___x_3055_);
return v___x_3056_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natOverflowMul___boxed(lean_object* v_a_3057_, lean_object* v_b_3058_){
_start:
{
size_t v_a_boxed_3059_; size_t v_b_boxed_3060_; lean_object* v_res_3061_; 
v_a_boxed_3059_ = lean_unbox_usize(v_a_3057_);
lean_dec(v_a_3057_);
v_b_boxed_3060_ = lean_unbox_usize(v_b_3058_);
lean_dec(v_b_3058_);
v_res_3061_ = lean_nat_overflow_mul(v_a_boxed_3059_, v_b_boxed_3060_);
return v_res_3061_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object* v_a_3062_, lean_object* v_b_3063_){
_start:
{
lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3082_; uint8_t v___x_3092_; 
v___x_3092_ = lean_is_scalar(v_b_3063_);
if (v___x_3092_ == 0)
{
goto v___jp_3087_;
}
else
{
size_t v___x_3093_; size_t v___x_3094_; uint8_t v___x_3095_; 
v___x_3093_ = lean_unbox(v_b_3063_);
v___x_3094_ = ((size_t)0ULL);
v___x_3095_ = lean_usize_dec_eq(v___x_3093_, v___x_3094_);
if (v___x_3095_ == 0)
{
goto v___jp_3087_;
}
else
{
lean_object* v___x_3096_; 
lean_dec(v_b_3063_);
lean_dec(v_a_3062_);
v___x_3096_ = lean_box(v___x_3094_);
return v___x_3096_;
}
}
v___jp_3064_:
{
lean_object* v___x_3067_; lean_object* v_fst_3068_; size_t v___x_3069_; size_t v___x_3070_; size_t v___x_3071_; size_t v___x_3072_; uint8_t v___x_3073_; 
v___x_3067_ = l_Lean_Runtime_Big_divMod(v___y_3065_, v___y_3066_);
v_fst_3068_ = lean_ctor_get(v___x_3067_, 0);
lean_inc(v_fst_3068_);
lean_dec_ref(v___x_3067_);
v___x_3069_ = lean_sarray_size(v_fst_3068_);
v___x_3070_ = ((size_t)3ULL);
v___x_3071_ = lean_usize_shift_right(v___x_3069_, v___x_3070_);
v___x_3072_ = ((size_t)1ULL);
v___x_3073_ = lean_usize_dec_le(v___x_3071_, v___x_3072_);
if (v___x_3073_ == 0)
{
return v_fst_3068_;
}
else
{
uint64_t v_v_3074_; size_t v___x_3075_; size_t v___x_3076_; uint64_t v___x_3077_; uint8_t v___x_3078_; 
v_v_3074_ = l_Lean_Runtime_Big_low64(v_fst_3068_);
v___x_3075_ = ((size_t)18446744073709551615ULL);
v___x_3076_ = lean_usize_shift_right(v___x_3075_, v___x_3072_);
v___x_3077_ = lean_usize_to_uint64(v___x_3076_);
v___x_3078_ = lean_uint64_dec_le(v_v_3074_, v___x_3077_);
if (v___x_3078_ == 0)
{
return v_fst_3068_;
}
else
{
size_t v___x_3079_; lean_object* v___x_3080_; 
lean_dec(v_fst_3068_);
v___x_3079_ = lean_uint64_to_usize(v_v_3074_);
v___x_3080_ = lean_box(v___x_3079_);
return v___x_3080_;
}
}
}
v___jp_3081_:
{
uint8_t v___x_3083_; 
v___x_3083_ = lean_is_scalar(v_b_3063_);
if (v___x_3083_ == 0)
{
v___y_3065_ = v___y_3082_;
v___y_3066_ = v_b_3063_;
goto v___jp_3064_;
}
else
{
size_t v___x_3084_; uint64_t v___x_3085_; lean_object* v___x_3086_; 
v___x_3084_ = lean_unbox(v_b_3063_);
lean_dec(v_b_3063_);
v___x_3085_ = lean_usize_to_uint64(v___x_3084_);
v___x_3086_ = l_Lean_Runtime_Big_ofUInt64(v___x_3085_);
v___y_3065_ = v___y_3082_;
v___y_3066_ = v___x_3086_;
goto v___jp_3064_;
}
}
v___jp_3087_:
{
uint8_t v___x_3088_; 
v___x_3088_ = lean_is_scalar(v_a_3062_);
if (v___x_3088_ == 0)
{
v___y_3082_ = v_a_3062_;
goto v___jp_3081_;
}
else
{
size_t v___x_3089_; uint64_t v___x_3090_; lean_object* v___x_3091_; 
v___x_3089_ = lean_unbox(v_a_3062_);
lean_dec(v_a_3062_);
v___x_3090_ = lean_usize_to_uint64(v___x_3089_);
v___x_3091_ = l_Lean_Runtime_Big_ofUInt64(v___x_3090_);
v___y_3082_ = v___x_3091_;
goto v___jp_3081_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object* v_a_3097_, lean_object* v_b_3098_){
_start:
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_bignum_nat_big_div(v_a_3097_, v_b_3098_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object* v_a_3100_, lean_object* v_b_3101_){
_start:
{
lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v___y_3120_; uint8_t v___x_3130_; 
v___x_3130_ = lean_is_scalar(v_b_3101_);
if (v___x_3130_ == 0)
{
goto v___jp_3125_;
}
else
{
size_t v___x_3131_; size_t v___x_3132_; uint8_t v___x_3133_; 
v___x_3131_ = lean_unbox(v_b_3101_);
v___x_3132_ = ((size_t)0ULL);
v___x_3133_ = lean_usize_dec_eq(v___x_3131_, v___x_3132_);
if (v___x_3133_ == 0)
{
goto v___jp_3125_;
}
else
{
lean_dec(v_b_3101_);
return v_a_3100_;
}
}
v___jp_3102_:
{
lean_object* v___x_3105_; lean_object* v_snd_3106_; size_t v___x_3107_; size_t v___x_3108_; size_t v___x_3109_; size_t v___x_3110_; uint8_t v___x_3111_; 
v___x_3105_ = l_Lean_Runtime_Big_divMod(v___y_3103_, v___y_3104_);
v_snd_3106_ = lean_ctor_get(v___x_3105_, 1);
lean_inc(v_snd_3106_);
lean_dec_ref(v___x_3105_);
v___x_3107_ = lean_sarray_size(v_snd_3106_);
v___x_3108_ = ((size_t)3ULL);
v___x_3109_ = lean_usize_shift_right(v___x_3107_, v___x_3108_);
v___x_3110_ = ((size_t)1ULL);
v___x_3111_ = lean_usize_dec_le(v___x_3109_, v___x_3110_);
if (v___x_3111_ == 0)
{
return v_snd_3106_;
}
else
{
uint64_t v_v_3112_; size_t v___x_3113_; size_t v___x_3114_; uint64_t v___x_3115_; uint8_t v___x_3116_; 
v_v_3112_ = l_Lean_Runtime_Big_low64(v_snd_3106_);
v___x_3113_ = ((size_t)18446744073709551615ULL);
v___x_3114_ = lean_usize_shift_right(v___x_3113_, v___x_3110_);
v___x_3115_ = lean_usize_to_uint64(v___x_3114_);
v___x_3116_ = lean_uint64_dec_le(v_v_3112_, v___x_3115_);
if (v___x_3116_ == 0)
{
return v_snd_3106_;
}
else
{
size_t v___x_3117_; lean_object* v___x_3118_; 
lean_dec(v_snd_3106_);
v___x_3117_ = lean_uint64_to_usize(v_v_3112_);
v___x_3118_ = lean_box(v___x_3117_);
return v___x_3118_;
}
}
}
v___jp_3119_:
{
uint8_t v___x_3121_; 
v___x_3121_ = lean_is_scalar(v_b_3101_);
if (v___x_3121_ == 0)
{
v___y_3103_ = v___y_3120_;
v___y_3104_ = v_b_3101_;
goto v___jp_3102_;
}
else
{
size_t v___x_3122_; uint64_t v___x_3123_; lean_object* v___x_3124_; 
v___x_3122_ = lean_unbox(v_b_3101_);
lean_dec(v_b_3101_);
v___x_3123_ = lean_usize_to_uint64(v___x_3122_);
v___x_3124_ = l_Lean_Runtime_Big_ofUInt64(v___x_3123_);
v___y_3103_ = v___y_3120_;
v___y_3104_ = v___x_3124_;
goto v___jp_3102_;
}
}
v___jp_3125_:
{
uint8_t v___x_3126_; 
v___x_3126_ = lean_is_scalar(v_a_3100_);
if (v___x_3126_ == 0)
{
v___y_3120_ = v_a_3100_;
goto v___jp_3119_;
}
else
{
size_t v___x_3127_; uint64_t v___x_3128_; lean_object* v___x_3129_; 
v___x_3127_ = lean_unbox(v_a_3100_);
lean_dec(v_a_3100_);
v___x_3128_ = lean_usize_to_uint64(v___x_3127_);
v___x_3129_ = l_Lean_Runtime_Big_ofUInt64(v___x_3128_);
v___y_3120_ = v___x_3129_;
goto v___jp_3119_;
}
}
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object* v_a_3134_, lean_object* v_b_3135_){
_start:
{
lean_object* v___y_3137_; lean_object* v___y_3138_; lean_object* v___y_3145_; uint8_t v___x_3150_; 
v___x_3150_ = lean_is_scalar(v_a_3134_);
if (v___x_3150_ == 0)
{
v___y_3145_ = v_a_3134_;
goto v___jp_3144_;
}
else
{
size_t v___x_3151_; uint64_t v___x_3152_; lean_object* v___x_3153_; 
v___x_3151_ = lean_unbox(v_a_3134_);
lean_dec(v_a_3134_);
v___x_3152_ = lean_usize_to_uint64(v___x_3151_);
v___x_3153_ = l_Lean_Runtime_Big_ofUInt64(v___x_3152_);
v___y_3145_ = v___x_3153_;
goto v___jp_3144_;
}
v___jp_3136_:
{
uint8_t v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; 
v___x_3139_ = l_Lean_Runtime_Big_cmp(v___y_3137_, v___y_3138_);
lean_dec_ref(v___y_3138_);
lean_dec_ref(v___y_3137_);
v___x_3140_ = lean_box(v___x_3139_);
v___x_3141_ = lean_obj_tag_nat(v___x_3140_);
lean_dec(v___x_3140_);
v___x_3142_ = lean_unsigned_to_nat(1u);
v___x_3143_ = lean_nat_dec_eq(v___x_3141_, v___x_3142_);
return v___x_3143_;
}
v___jp_3144_:
{
uint8_t v___x_3146_; 
v___x_3146_ = lean_is_scalar(v_b_3135_);
if (v___x_3146_ == 0)
{
v___y_3137_ = v___y_3145_;
v___y_3138_ = v_b_3135_;
goto v___jp_3136_;
}
else
{
size_t v___x_3147_; uint64_t v___x_3148_; lean_object* v___x_3149_; 
v___x_3147_ = lean_unbox(v_b_3135_);
lean_dec(v_b_3135_);
v___x_3148_ = lean_usize_to_uint64(v___x_3147_);
v___x_3149_ = l_Lean_Runtime_Big_ofUInt64(v___x_3148_);
v___y_3137_ = v___y_3145_;
v___y_3138_ = v___x_3149_;
goto v___jp_3136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natEq___boxed(lean_object* v_a_3154_, lean_object* v_b_3155_){
_start:
{
uint8_t v_res_3156_; lean_object* v_r_3157_; 
v_res_3156_ = lean_bignum_nat_big_eq(v_a_3154_, v_b_3155_);
v_r_3157_ = lean_box(v_res_3156_);
return v_r_3157_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object* v_a_3158_, lean_object* v_b_3159_){
_start:
{
lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3171_; uint8_t v___x_3176_; 
v___x_3176_ = lean_is_scalar(v_a_3158_);
if (v___x_3176_ == 0)
{
v___y_3171_ = v_a_3158_;
goto v___jp_3170_;
}
else
{
size_t v___x_3177_; uint64_t v___x_3178_; lean_object* v___x_3179_; 
v___x_3177_ = lean_unbox(v_a_3158_);
lean_dec(v_a_3158_);
v___x_3178_ = lean_usize_to_uint64(v___x_3177_);
v___x_3179_ = l_Lean_Runtime_Big_ofUInt64(v___x_3178_);
v___y_3171_ = v___x_3179_;
goto v___jp_3170_;
}
v___jp_3160_:
{
uint8_t v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; uint8_t v___x_3167_; 
v___x_3163_ = l_Lean_Runtime_Big_cmp(v___y_3161_, v___y_3162_);
lean_dec_ref(v___y_3162_);
lean_dec_ref(v___y_3161_);
v___x_3164_ = lean_box(v___x_3163_);
v___x_3165_ = lean_obj_tag_nat(v___x_3164_);
lean_dec(v___x_3164_);
v___x_3166_ = lean_unsigned_to_nat(2u);
v___x_3167_ = lean_nat_dec_eq(v___x_3165_, v___x_3166_);
if (v___x_3167_ == 0)
{
uint8_t v___x_3168_; 
v___x_3168_ = 1;
return v___x_3168_;
}
else
{
uint8_t v___x_3169_; 
v___x_3169_ = 0;
return v___x_3169_;
}
}
v___jp_3170_:
{
uint8_t v___x_3172_; 
v___x_3172_ = lean_is_scalar(v_b_3159_);
if (v___x_3172_ == 0)
{
v___y_3161_ = v___y_3171_;
v___y_3162_ = v_b_3159_;
goto v___jp_3160_;
}
else
{
size_t v___x_3173_; uint64_t v___x_3174_; lean_object* v___x_3175_; 
v___x_3173_ = lean_unbox(v_b_3159_);
lean_dec(v_b_3159_);
v___x_3174_ = lean_usize_to_uint64(v___x_3173_);
v___x_3175_ = l_Lean_Runtime_Big_ofUInt64(v___x_3174_);
v___y_3161_ = v___y_3171_;
v___y_3162_ = v___x_3175_;
goto v___jp_3160_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLe___boxed(lean_object* v_a_3180_, lean_object* v_b_3181_){
_start:
{
uint8_t v_res_3182_; lean_object* v_r_3183_; 
v_res_3182_ = lean_bignum_nat_big_le(v_a_3180_, v_b_3181_);
v_r_3183_ = lean_box(v_res_3182_);
return v_r_3183_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object* v_a_3184_, lean_object* v_b_3185_){
_start:
{
lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3195_; uint8_t v___x_3200_; 
v___x_3200_ = lean_is_scalar(v_a_3184_);
if (v___x_3200_ == 0)
{
v___y_3195_ = v_a_3184_;
goto v___jp_3194_;
}
else
{
size_t v___x_3201_; uint64_t v___x_3202_; lean_object* v___x_3203_; 
v___x_3201_ = lean_unbox(v_a_3184_);
lean_dec(v_a_3184_);
v___x_3202_ = lean_usize_to_uint64(v___x_3201_);
v___x_3203_ = l_Lean_Runtime_Big_ofUInt64(v___x_3202_);
v___y_3195_ = v___x_3203_;
goto v___jp_3194_;
}
v___jp_3186_:
{
uint8_t v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; uint8_t v___x_3193_; 
v___x_3189_ = l_Lean_Runtime_Big_cmp(v___y_3187_, v___y_3188_);
lean_dec_ref(v___y_3188_);
lean_dec_ref(v___y_3187_);
v___x_3190_ = lean_box(v___x_3189_);
v___x_3191_ = lean_obj_tag_nat(v___x_3190_);
lean_dec(v___x_3190_);
v___x_3192_ = lean_unsigned_to_nat(0u);
v___x_3193_ = lean_nat_dec_eq(v___x_3191_, v___x_3192_);
return v___x_3193_;
}
v___jp_3194_:
{
uint8_t v___x_3196_; 
v___x_3196_ = lean_is_scalar(v_b_3185_);
if (v___x_3196_ == 0)
{
v___y_3187_ = v___y_3195_;
v___y_3188_ = v_b_3185_;
goto v___jp_3186_;
}
else
{
size_t v___x_3197_; uint64_t v___x_3198_; lean_object* v___x_3199_; 
v___x_3197_ = lean_unbox(v_b_3185_);
lean_dec(v_b_3185_);
v___x_3198_ = lean_usize_to_uint64(v___x_3197_);
v___x_3199_ = l_Lean_Runtime_Big_ofUInt64(v___x_3198_);
v___y_3187_ = v___y_3195_;
v___y_3188_ = v___x_3199_;
goto v___jp_3186_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLt___boxed(lean_object* v_a_3204_, lean_object* v_b_3205_){
_start:
{
uint8_t v_res_3206_; lean_object* v_r_3207_; 
v_res_3206_ = lean_bignum_nat_big_lt(v_a_3204_, v_b_3205_);
v_r_3207_ = lean_box(v_res_3206_);
return v_r_3207_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object* v_a_3208_, lean_object* v_b_3209_){
_start:
{
lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3227_; uint8_t v___x_3232_; 
v___x_3232_ = lean_is_scalar(v_a_3208_);
if (v___x_3232_ == 0)
{
v___y_3227_ = v_a_3208_;
goto v___jp_3226_;
}
else
{
size_t v___x_3233_; uint64_t v___x_3234_; lean_object* v___x_3235_; 
v___x_3233_ = lean_unbox(v_a_3208_);
lean_dec(v_a_3208_);
v___x_3234_ = lean_usize_to_uint64(v___x_3233_);
v___x_3235_ = l_Lean_Runtime_Big_ofUInt64(v___x_3234_);
v___y_3227_ = v___x_3235_;
goto v___jp_3226_;
}
v___jp_3210_:
{
lean_object* v___x_3213_; size_t v___x_3214_; size_t v___x_3215_; size_t v___x_3216_; size_t v___x_3217_; uint8_t v___x_3218_; 
v___x_3213_ = l_Lean_Runtime_Big_land(v___y_3211_, v___y_3212_);
lean_dec_ref(v___y_3212_);
lean_dec_ref(v___y_3211_);
v___x_3214_ = lean_sarray_size(v___x_3213_);
v___x_3215_ = ((size_t)3ULL);
v___x_3216_ = lean_usize_shift_right(v___x_3214_, v___x_3215_);
v___x_3217_ = ((size_t)1ULL);
v___x_3218_ = lean_usize_dec_le(v___x_3216_, v___x_3217_);
if (v___x_3218_ == 0)
{
return v___x_3213_;
}
else
{
uint64_t v_v_3219_; size_t v___x_3220_; size_t v___x_3221_; uint64_t v___x_3222_; uint8_t v___x_3223_; 
v_v_3219_ = l_Lean_Runtime_Big_low64(v___x_3213_);
v___x_3220_ = ((size_t)18446744073709551615ULL);
v___x_3221_ = lean_usize_shift_right(v___x_3220_, v___x_3217_);
v___x_3222_ = lean_usize_to_uint64(v___x_3221_);
v___x_3223_ = lean_uint64_dec_le(v_v_3219_, v___x_3222_);
if (v___x_3223_ == 0)
{
return v___x_3213_;
}
else
{
size_t v___x_3224_; lean_object* v___x_3225_; 
lean_dec_ref(v___x_3213_);
v___x_3224_ = lean_uint64_to_usize(v_v_3219_);
v___x_3225_ = lean_box(v___x_3224_);
return v___x_3225_;
}
}
}
v___jp_3226_:
{
uint8_t v___x_3228_; 
v___x_3228_ = lean_is_scalar(v_b_3209_);
if (v___x_3228_ == 0)
{
v___y_3211_ = v___y_3227_;
v___y_3212_ = v_b_3209_;
goto v___jp_3210_;
}
else
{
size_t v___x_3229_; uint64_t v___x_3230_; lean_object* v___x_3231_; 
v___x_3229_ = lean_unbox(v_b_3209_);
lean_dec(v_b_3209_);
v___x_3230_ = lean_usize_to_uint64(v___x_3229_);
v___x_3231_ = l_Lean_Runtime_Big_ofUInt64(v___x_3230_);
v___y_3211_ = v___y_3227_;
v___y_3212_ = v___x_3231_;
goto v___jp_3210_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object* v_a_3236_, lean_object* v_b_3237_){
_start:
{
lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3255_; uint8_t v___x_3260_; 
v___x_3260_ = lean_is_scalar(v_a_3236_);
if (v___x_3260_ == 0)
{
v___y_3255_ = v_a_3236_;
goto v___jp_3254_;
}
else
{
size_t v___x_3261_; uint64_t v___x_3262_; lean_object* v___x_3263_; 
v___x_3261_ = lean_unbox(v_a_3236_);
lean_dec(v_a_3236_);
v___x_3262_ = lean_usize_to_uint64(v___x_3261_);
v___x_3263_ = l_Lean_Runtime_Big_ofUInt64(v___x_3262_);
v___y_3255_ = v___x_3263_;
goto v___jp_3254_;
}
v___jp_3238_:
{
lean_object* v___x_3241_; size_t v___x_3242_; size_t v___x_3243_; size_t v___x_3244_; size_t v___x_3245_; uint8_t v___x_3246_; 
v___x_3241_ = l_Lean_Runtime_Big_lor(v___y_3239_, v___y_3240_);
lean_dec_ref(v___y_3240_);
lean_dec_ref(v___y_3239_);
v___x_3242_ = lean_sarray_size(v___x_3241_);
v___x_3243_ = ((size_t)3ULL);
v___x_3244_ = lean_usize_shift_right(v___x_3242_, v___x_3243_);
v___x_3245_ = ((size_t)1ULL);
v___x_3246_ = lean_usize_dec_le(v___x_3244_, v___x_3245_);
if (v___x_3246_ == 0)
{
return v___x_3241_;
}
else
{
uint64_t v_v_3247_; size_t v___x_3248_; size_t v___x_3249_; uint64_t v___x_3250_; uint8_t v___x_3251_; 
v_v_3247_ = l_Lean_Runtime_Big_low64(v___x_3241_);
v___x_3248_ = ((size_t)18446744073709551615ULL);
v___x_3249_ = lean_usize_shift_right(v___x_3248_, v___x_3245_);
v___x_3250_ = lean_usize_to_uint64(v___x_3249_);
v___x_3251_ = lean_uint64_dec_le(v_v_3247_, v___x_3250_);
if (v___x_3251_ == 0)
{
return v___x_3241_;
}
else
{
size_t v___x_3252_; lean_object* v___x_3253_; 
lean_dec_ref(v___x_3241_);
v___x_3252_ = lean_uint64_to_usize(v_v_3247_);
v___x_3253_ = lean_box(v___x_3252_);
return v___x_3253_;
}
}
}
v___jp_3254_:
{
uint8_t v___x_3256_; 
v___x_3256_ = lean_is_scalar(v_b_3237_);
if (v___x_3256_ == 0)
{
v___y_3239_ = v___y_3255_;
v___y_3240_ = v_b_3237_;
goto v___jp_3238_;
}
else
{
size_t v___x_3257_; uint64_t v___x_3258_; lean_object* v___x_3259_; 
v___x_3257_ = lean_unbox(v_b_3237_);
lean_dec(v_b_3237_);
v___x_3258_ = lean_usize_to_uint64(v___x_3257_);
v___x_3259_ = l_Lean_Runtime_Big_ofUInt64(v___x_3258_);
v___y_3239_ = v___y_3255_;
v___y_3240_ = v___x_3259_;
goto v___jp_3238_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object* v_a_3264_, lean_object* v_b_3265_){
_start:
{
lean_object* v___y_3267_; lean_object* v___y_3268_; lean_object* v___y_3283_; uint8_t v___x_3288_; 
v___x_3288_ = lean_is_scalar(v_a_3264_);
if (v___x_3288_ == 0)
{
v___y_3283_ = v_a_3264_;
goto v___jp_3282_;
}
else
{
size_t v___x_3289_; uint64_t v___x_3290_; lean_object* v___x_3291_; 
v___x_3289_ = lean_unbox(v_a_3264_);
lean_dec(v_a_3264_);
v___x_3290_ = lean_usize_to_uint64(v___x_3289_);
v___x_3291_ = l_Lean_Runtime_Big_ofUInt64(v___x_3290_);
v___y_3283_ = v___x_3291_;
goto v___jp_3282_;
}
v___jp_3266_:
{
lean_object* v___x_3269_; size_t v___x_3270_; size_t v___x_3271_; size_t v___x_3272_; size_t v___x_3273_; uint8_t v___x_3274_; 
v___x_3269_ = l_Lean_Runtime_Big_xor(v___y_3267_, v___y_3268_);
lean_dec_ref(v___y_3268_);
lean_dec_ref(v___y_3267_);
v___x_3270_ = lean_sarray_size(v___x_3269_);
v___x_3271_ = ((size_t)3ULL);
v___x_3272_ = lean_usize_shift_right(v___x_3270_, v___x_3271_);
v___x_3273_ = ((size_t)1ULL);
v___x_3274_ = lean_usize_dec_le(v___x_3272_, v___x_3273_);
if (v___x_3274_ == 0)
{
return v___x_3269_;
}
else
{
uint64_t v_v_3275_; size_t v___x_3276_; size_t v___x_3277_; uint64_t v___x_3278_; uint8_t v___x_3279_; 
v_v_3275_ = l_Lean_Runtime_Big_low64(v___x_3269_);
v___x_3276_ = ((size_t)18446744073709551615ULL);
v___x_3277_ = lean_usize_shift_right(v___x_3276_, v___x_3273_);
v___x_3278_ = lean_usize_to_uint64(v___x_3277_);
v___x_3279_ = lean_uint64_dec_le(v_v_3275_, v___x_3278_);
if (v___x_3279_ == 0)
{
return v___x_3269_;
}
else
{
size_t v___x_3280_; lean_object* v___x_3281_; 
lean_dec_ref(v___x_3269_);
v___x_3280_ = lean_uint64_to_usize(v_v_3275_);
v___x_3281_ = lean_box(v___x_3280_);
return v___x_3281_;
}
}
}
v___jp_3282_:
{
uint8_t v___x_3284_; 
v___x_3284_ = lean_is_scalar(v_b_3265_);
if (v___x_3284_ == 0)
{
v___y_3267_ = v___y_3283_;
v___y_3268_ = v_b_3265_;
goto v___jp_3266_;
}
else
{
size_t v___x_3285_; uint64_t v___x_3286_; lean_object* v___x_3287_; 
v___x_3285_ = lean_unbox(v_b_3265_);
lean_dec(v_b_3265_);
v___x_3286_ = lean_usize_to_uint64(v___x_3285_);
v___x_3287_ = l_Lean_Runtime_Big_ofUInt64(v___x_3286_);
v___y_3267_ = v___y_3283_;
v___y_3268_ = v___x_3287_;
goto v___jp_3266_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object* v_a_3292_, lean_object* v_b_3293_){
_start:
{
lean_object* v___y_3298_; uint8_t v___y_3314_; uint8_t v___x_3323_; 
v___x_3323_ = lean_is_scalar(v_a_3292_);
if (v___x_3323_ == 0)
{
v___y_3314_ = v___x_3323_;
goto v___jp_3313_;
}
else
{
size_t v___x_3324_; size_t v___x_3325_; uint8_t v___x_3326_; 
v___x_3324_ = lean_unbox(v_a_3292_);
v___x_3325_ = ((size_t)0ULL);
v___x_3326_ = lean_usize_dec_eq(v___x_3324_, v___x_3325_);
if (v___x_3326_ == 0)
{
v___y_3314_ = v___x_3326_;
goto v___jp_3313_;
}
else
{
lean_object* v___x_3327_; 
lean_dec(v_b_3293_);
lean_dec(v_a_3292_);
v___x_3327_ = lean_box(v___x_3325_);
return v___x_3327_;
}
}
v___jp_3294_:
{
uint8_t v___x_3295_; lean_object* v___x_3296_; 
v___x_3295_ = 0;
v___x_3296_ = lean_bignum_panic_exponent_too_big(v___x_3295_);
return v___x_3296_;
}
v___jp_3297_:
{
size_t v___x_3299_; lean_object* v___x_3300_; size_t v___x_3301_; size_t v___x_3302_; size_t v___x_3303_; size_t v___x_3304_; uint8_t v___x_3305_; 
v___x_3299_ = lean_unbox(v_b_3293_);
lean_dec(v_b_3293_);
v___x_3300_ = l_Lean_Runtime_Big_shiftLeft(v___y_3298_, v___x_3299_);
lean_dec_ref(v___y_3298_);
v___x_3301_ = lean_sarray_size(v___x_3300_);
v___x_3302_ = ((size_t)3ULL);
v___x_3303_ = lean_usize_shift_right(v___x_3301_, v___x_3302_);
v___x_3304_ = ((size_t)1ULL);
v___x_3305_ = lean_usize_dec_le(v___x_3303_, v___x_3304_);
if (v___x_3305_ == 0)
{
return v___x_3300_;
}
else
{
uint64_t v_v_3306_; size_t v___x_3307_; size_t v___x_3308_; uint64_t v___x_3309_; uint8_t v___x_3310_; 
v_v_3306_ = l_Lean_Runtime_Big_low64(v___x_3300_);
v___x_3307_ = ((size_t)18446744073709551615ULL);
v___x_3308_ = lean_usize_shift_right(v___x_3307_, v___x_3304_);
v___x_3309_ = lean_usize_to_uint64(v___x_3308_);
v___x_3310_ = lean_uint64_dec_le(v_v_3306_, v___x_3309_);
if (v___x_3310_ == 0)
{
return v___x_3300_;
}
else
{
size_t v___x_3311_; lean_object* v___x_3312_; 
lean_dec_ref(v___x_3300_);
v___x_3311_ = lean_uint64_to_usize(v_v_3306_);
v___x_3312_ = lean_box(v___x_3311_);
return v___x_3312_;
}
}
}
v___jp_3313_:
{
uint8_t v___x_3315_; 
v___x_3315_ = lean_is_scalar(v_b_3293_);
if (v___x_3315_ == 0)
{
lean_dec(v_b_3293_);
lean_dec(v_a_3292_);
goto v___jp_3294_;
}
else
{
if (v___y_3314_ == 0)
{
size_t v___x_3316_; size_t v___x_3317_; uint8_t v___x_3318_; 
v___x_3316_ = ((size_t)4294967295ULL);
v___x_3317_ = lean_unbox(v_b_3293_);
v___x_3318_ = lean_usize_dec_lt(v___x_3316_, v___x_3317_);
if (v___x_3318_ == 0)
{
uint8_t v___x_3319_; 
v___x_3319_ = lean_is_scalar(v_a_3292_);
if (v___x_3319_ == 0)
{
v___y_3298_ = v_a_3292_;
goto v___jp_3297_;
}
else
{
size_t v___x_3320_; uint64_t v___x_3321_; lean_object* v___x_3322_; 
v___x_3320_ = lean_unbox(v_a_3292_);
lean_dec(v_a_3292_);
v___x_3321_ = lean_usize_to_uint64(v___x_3320_);
v___x_3322_ = l_Lean_Runtime_Big_ofUInt64(v___x_3321_);
v___y_3298_ = v___x_3322_;
goto v___jp_3297_;
}
}
else
{
lean_dec(v_b_3293_);
lean_dec(v_a_3292_);
goto v___jp_3294_;
}
}
else
{
lean_dec(v_b_3293_);
lean_dec(v_a_3292_);
goto v___jp_3294_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object* v_a_3328_, lean_object* v_b_3329_){
_start:
{
lean_object* v___y_3331_; uint8_t v___x_3346_; 
v___x_3346_ = lean_is_scalar(v_b_3329_);
if (v___x_3346_ == 0)
{
size_t v___x_3347_; lean_object* v___x_3348_; 
lean_dec(v_b_3329_);
lean_dec(v_a_3328_);
v___x_3347_ = ((size_t)0ULL);
v___x_3348_ = lean_box(v___x_3347_);
return v___x_3348_;
}
else
{
uint8_t v___x_3349_; 
v___x_3349_ = lean_is_scalar(v_a_3328_);
if (v___x_3349_ == 0)
{
v___y_3331_ = v_a_3328_;
goto v___jp_3330_;
}
else
{
size_t v___x_3350_; uint64_t v___x_3351_; lean_object* v___x_3352_; 
v___x_3350_ = lean_unbox(v_a_3328_);
lean_dec(v_a_3328_);
v___x_3351_ = lean_usize_to_uint64(v___x_3350_);
v___x_3352_ = l_Lean_Runtime_Big_ofUInt64(v___x_3351_);
v___y_3331_ = v___x_3352_;
goto v___jp_3330_;
}
}
v___jp_3330_:
{
size_t v___x_3332_; lean_object* v___x_3333_; size_t v___x_3334_; size_t v___x_3335_; size_t v___x_3336_; size_t v___x_3337_; uint8_t v___x_3338_; 
v___x_3332_ = lean_unbox(v_b_3329_);
lean_dec(v_b_3329_);
v___x_3333_ = l_Lean_Runtime_Big_shiftRight(v___y_3331_, v___x_3332_);
lean_dec_ref(v___y_3331_);
v___x_3334_ = lean_sarray_size(v___x_3333_);
v___x_3335_ = ((size_t)3ULL);
v___x_3336_ = lean_usize_shift_right(v___x_3334_, v___x_3335_);
v___x_3337_ = ((size_t)1ULL);
v___x_3338_ = lean_usize_dec_le(v___x_3336_, v___x_3337_);
if (v___x_3338_ == 0)
{
return v___x_3333_;
}
else
{
uint64_t v_v_3339_; size_t v___x_3340_; size_t v___x_3341_; uint64_t v___x_3342_; uint8_t v___x_3343_; 
v_v_3339_ = l_Lean_Runtime_Big_low64(v___x_3333_);
v___x_3340_ = ((size_t)18446744073709551615ULL);
v___x_3341_ = lean_usize_shift_right(v___x_3340_, v___x_3337_);
v___x_3342_ = lean_usize_to_uint64(v___x_3341_);
v___x_3343_ = lean_uint64_dec_le(v_v_3339_, v___x_3342_);
if (v___x_3343_ == 0)
{
return v___x_3333_;
}
else
{
size_t v___x_3344_; lean_object* v___x_3345_; 
lean_dec_ref(v___x_3333_);
v___x_3344_ = lean_uint64_to_usize(v_v_3339_);
v___x_3345_ = lean_box(v___x_3344_);
return v___x_3345_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object* v_a_3353_, lean_object* v_b_3354_){
_start:
{
uint8_t v___x_3363_; 
v___x_3363_ = lean_is_scalar(v_b_3354_);
if (v___x_3363_ == 0)
{
lean_dec(v_b_3354_);
goto v___jp_3358_;
}
else
{
size_t v___x_3364_; size_t v___x_3365_; size_t v___y_3367_; size_t v___y_3368_; lean_object* v___y_3385_; lean_object* v___y_3400_; uint8_t v___x_3415_; 
v___x_3364_ = ((size_t)4294967295ULL);
v___x_3365_ = lean_unbox(v_b_3354_);
lean_dec(v_b_3354_);
v___x_3415_ = lean_usize_dec_lt(v___x_3364_, v___x_3365_);
if (v___x_3415_ == 0)
{
uint8_t v___x_3416_; 
v___x_3416_ = lean_is_scalar(v_a_3353_);
if (v___x_3416_ == 0)
{
v___y_3400_ = v_a_3353_;
goto v___jp_3399_;
}
else
{
size_t v___x_3417_; uint64_t v___x_3418_; lean_object* v___x_3419_; 
v___x_3417_ = lean_unbox(v_a_3353_);
lean_dec(v_a_3353_);
v___x_3418_ = lean_usize_to_uint64(v___x_3417_);
v___x_3419_ = l_Lean_Runtime_Big_ofUInt64(v___x_3418_);
v___y_3400_ = v___x_3419_;
goto v___jp_3399_;
}
}
else
{
goto v___jp_3358_;
}
v___jp_3366_:
{
uint64_t v___x_3369_; lean_object* v___x_3370_; size_t v___x_3371_; lean_object* v___x_3372_; size_t v___x_3373_; size_t v___x_3374_; size_t v___x_3375_; uint8_t v___x_3376_; 
v___x_3369_ = 1ULL;
v___x_3370_ = l_Lean_Runtime_Big_ofUInt64(v___x_3369_);
v___x_3371_ = lean_usize_mul(v___y_3367_, v___x_3365_);
v___x_3372_ = l_Lean_Runtime_Big_shiftLeft(v___x_3370_, v___x_3371_);
lean_dec_ref(v___x_3370_);
v___x_3373_ = lean_sarray_size(v___x_3372_);
v___x_3374_ = lean_usize_shift_right(v___x_3373_, v___y_3368_);
v___x_3375_ = ((size_t)1ULL);
v___x_3376_ = lean_usize_dec_le(v___x_3374_, v___x_3375_);
if (v___x_3376_ == 0)
{
return v___x_3372_;
}
else
{
uint64_t v_v_3377_; size_t v___x_3378_; size_t v___x_3379_; uint64_t v___x_3380_; uint8_t v___x_3381_; 
v_v_3377_ = l_Lean_Runtime_Big_low64(v___x_3372_);
v___x_3378_ = ((size_t)18446744073709551615ULL);
v___x_3379_ = lean_usize_shift_right(v___x_3378_, v___x_3375_);
v___x_3380_ = lean_usize_to_uint64(v___x_3379_);
v___x_3381_ = lean_uint64_dec_le(v_v_3377_, v___x_3380_);
if (v___x_3381_ == 0)
{
return v___x_3372_;
}
else
{
size_t v___x_3382_; lean_object* v___x_3383_; 
lean_dec_ref(v___x_3372_);
v___x_3382_ = lean_uint64_to_usize(v_v_3377_);
v___x_3383_ = lean_box(v___x_3382_);
return v___x_3383_;
}
}
}
v___jp_3384_:
{
lean_object* v___x_3386_; size_t v___x_3387_; size_t v___x_3388_; size_t v___x_3389_; size_t v___x_3390_; uint8_t v___x_3391_; 
v___x_3386_ = l_Lean_Runtime_Big_pow(v___y_3385_, v___x_3365_);
v___x_3387_ = lean_sarray_size(v___x_3386_);
v___x_3388_ = ((size_t)3ULL);
v___x_3389_ = lean_usize_shift_right(v___x_3387_, v___x_3388_);
v___x_3390_ = ((size_t)1ULL);
v___x_3391_ = lean_usize_dec_le(v___x_3389_, v___x_3390_);
if (v___x_3391_ == 0)
{
return v___x_3386_;
}
else
{
uint64_t v_v_3392_; size_t v___x_3393_; size_t v___x_3394_; uint64_t v___x_3395_; uint8_t v___x_3396_; 
v_v_3392_ = l_Lean_Runtime_Big_low64(v___x_3386_);
v___x_3393_ = ((size_t)18446744073709551615ULL);
v___x_3394_ = lean_usize_shift_right(v___x_3393_, v___x_3390_);
v___x_3395_ = lean_usize_to_uint64(v___x_3394_);
v___x_3396_ = lean_uint64_dec_le(v_v_3392_, v___x_3395_);
if (v___x_3396_ == 0)
{
return v___x_3386_;
}
else
{
size_t v___x_3397_; lean_object* v___x_3398_; 
lean_dec_ref(v___x_3386_);
v___x_3397_ = lean_uint64_to_usize(v_v_3392_);
v___x_3398_ = lean_box(v___x_3397_);
return v___x_3398_;
}
}
}
v___jp_3399_:
{
size_t v___x_3401_; size_t v___x_3402_; size_t v___x_3403_; size_t v___x_3404_; uint8_t v___x_3405_; 
v___x_3401_ = lean_sarray_size(v___y_3400_);
v___x_3402_ = ((size_t)3ULL);
v___x_3403_ = lean_usize_shift_right(v___x_3401_, v___x_3402_);
v___x_3404_ = ((size_t)0ULL);
v___x_3405_ = lean_usize_dec_eq(v___x_3403_, v___x_3404_);
if (v___x_3405_ == 0)
{
size_t v___x_3406_; size_t v___x_3407_; uint8_t v___x_3408_; 
v___x_3406_ = l_Lean_Runtime_Big_trailingZeros(v___y_3400_);
v___x_3407_ = l_Lean_Runtime_Big_log2(v___y_3400_);
v___x_3408_ = lean_usize_dec_eq(v___x_3406_, v___x_3407_);
if (v___x_3408_ == 0)
{
v___y_3385_ = v___y_3400_;
goto v___jp_3384_;
}
else
{
uint8_t v___x_3409_; 
lean_dec_ref(v___y_3400_);
v___x_3409_ = lean_usize_dec_eq(v___x_3407_, v___x_3404_);
if (v___x_3409_ == 0)
{
size_t v___x_3410_; size_t v___x_3411_; uint8_t v___x_3412_; 
v___x_3410_ = ((size_t)18446744073709551615ULL);
v___x_3411_ = lean_usize_div(v___x_3410_, v___x_3407_);
v___x_3412_ = lean_usize_dec_lt(v___x_3411_, v___x_3365_);
if (v___x_3412_ == 0)
{
v___y_3367_ = v___x_3407_;
v___y_3368_ = v___x_3402_;
goto v___jp_3366_;
}
else
{
uint8_t v___x_3413_; lean_object* v___x_3414_; 
v___x_3413_ = 1;
v___x_3414_ = lean_bignum_panic_exponent_too_big(v___x_3413_);
return v___x_3414_;
}
}
else
{
v___y_3367_ = v___x_3407_;
v___y_3368_ = v___x_3402_;
goto v___jp_3366_;
}
}
}
else
{
v___y_3385_ = v___y_3400_;
goto v___jp_3384_;
}
}
}
v___jp_3355_:
{
uint8_t v___x_3356_; lean_object* v___x_3357_; 
v___x_3356_ = 1;
v___x_3357_ = lean_bignum_panic_exponent_too_big(v___x_3356_);
return v___x_3357_;
}
v___jp_3358_:
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_is_scalar(v_a_3353_);
if (v___x_3359_ == 0)
{
lean_dec(v_a_3353_);
goto v___jp_3355_;
}
else
{
size_t v___x_3360_; size_t v___x_3361_; uint8_t v___x_3362_; 
v___x_3360_ = lean_unbox(v_a_3353_);
v___x_3361_ = ((size_t)1ULL);
v___x_3362_ = lean_usize_dec_le(v___x_3360_, v___x_3361_);
if (v___x_3362_ == 0)
{
lean_dec(v_a_3353_);
goto v___jp_3355_;
}
else
{
return v_a_3353_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object* v_b_3420_, lean_object* v_e_3421_, lean_object* v_m_3422_){
_start:
{
lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___y_3448_; uint8_t v___x_3465_; 
v___x_3465_ = lean_is_scalar(v_m_3422_);
if (v___x_3465_ == 0)
{
goto v___jp_3458_;
}
else
{
size_t v___x_3466_; size_t v___x_3467_; uint8_t v___x_3468_; 
v___x_3466_ = lean_unbox(v_m_3422_);
v___x_3467_ = ((size_t)0ULL);
v___x_3468_ = lean_usize_dec_eq(v___x_3466_, v___x_3467_);
if (v___x_3468_ == 0)
{
goto v___jp_3458_;
}
else
{
lean_object* v___x_3469_; 
lean_dec(v_m_3422_);
v___x_3469_ = lean_bignum_nat_pow(v_b_3420_, v_e_3421_);
return v___x_3469_;
}
}
v___jp_3423_:
{
lean_object* v___x_3427_; size_t v___x_3428_; size_t v___x_3429_; size_t v___x_3430_; size_t v___x_3431_; uint8_t v___x_3432_; 
v___x_3427_ = l_Lean_Runtime_Big_powMod(v___y_3425_, v___y_3424_, v___y_3426_);
lean_dec_ref(v___y_3424_);
v___x_3428_ = lean_sarray_size(v___x_3427_);
v___x_3429_ = ((size_t)3ULL);
v___x_3430_ = lean_usize_shift_right(v___x_3428_, v___x_3429_);
v___x_3431_ = ((size_t)1ULL);
v___x_3432_ = lean_usize_dec_le(v___x_3430_, v___x_3431_);
if (v___x_3432_ == 0)
{
return v___x_3427_;
}
else
{
uint64_t v_v_3433_; size_t v___x_3434_; size_t v___x_3435_; uint64_t v___x_3436_; uint8_t v___x_3437_; 
v_v_3433_ = l_Lean_Runtime_Big_low64(v___x_3427_);
v___x_3434_ = ((size_t)18446744073709551615ULL);
v___x_3435_ = lean_usize_shift_right(v___x_3434_, v___x_3431_);
v___x_3436_ = lean_usize_to_uint64(v___x_3435_);
v___x_3437_ = lean_uint64_dec_le(v_v_3433_, v___x_3436_);
if (v___x_3437_ == 0)
{
return v___x_3427_;
}
else
{
size_t v___x_3438_; lean_object* v___x_3439_; 
lean_dec_ref(v___x_3427_);
v___x_3438_ = lean_uint64_to_usize(v_v_3433_);
v___x_3439_ = lean_box(v___x_3438_);
return v___x_3439_;
}
}
}
v___jp_3440_:
{
uint8_t v___x_3443_; 
v___x_3443_ = lean_is_scalar(v_m_3422_);
if (v___x_3443_ == 0)
{
v___y_3424_ = v___y_3442_;
v___y_3425_ = v___y_3441_;
v___y_3426_ = v_m_3422_;
goto v___jp_3423_;
}
else
{
size_t v___x_3444_; uint64_t v___x_3445_; lean_object* v___x_3446_; 
v___x_3444_ = lean_unbox(v_m_3422_);
lean_dec(v_m_3422_);
v___x_3445_ = lean_usize_to_uint64(v___x_3444_);
v___x_3446_ = l_Lean_Runtime_Big_ofUInt64(v___x_3445_);
v___y_3424_ = v___y_3442_;
v___y_3425_ = v___y_3441_;
v___y_3426_ = v___x_3446_;
goto v___jp_3423_;
}
}
v___jp_3447_:
{
uint8_t v___x_3449_; 
v___x_3449_ = lean_is_scalar(v_e_3421_);
if (v___x_3449_ == 0)
{
v___y_3441_ = v___y_3448_;
v___y_3442_ = v_e_3421_;
goto v___jp_3440_;
}
else
{
size_t v___x_3450_; uint64_t v___x_3451_; lean_object* v___x_3452_; 
v___x_3450_ = lean_unbox(v_e_3421_);
lean_dec(v_e_3421_);
v___x_3451_ = lean_usize_to_uint64(v___x_3450_);
v___x_3452_ = l_Lean_Runtime_Big_ofUInt64(v___x_3451_);
v___y_3441_ = v___y_3448_;
v___y_3442_ = v___x_3452_;
goto v___jp_3440_;
}
}
v___jp_3453_:
{
uint8_t v___x_3454_; 
v___x_3454_ = lean_is_scalar(v_b_3420_);
if (v___x_3454_ == 0)
{
v___y_3448_ = v_b_3420_;
goto v___jp_3447_;
}
else
{
size_t v___x_3455_; uint64_t v___x_3456_; lean_object* v___x_3457_; 
v___x_3455_ = lean_unbox(v_b_3420_);
lean_dec(v_b_3420_);
v___x_3456_ = lean_usize_to_uint64(v___x_3455_);
v___x_3457_ = l_Lean_Runtime_Big_ofUInt64(v___x_3456_);
v___y_3448_ = v___x_3457_;
goto v___jp_3447_;
}
}
v___jp_3458_:
{
uint8_t v___x_3459_; 
v___x_3459_ = lean_is_scalar(v_m_3422_);
if (v___x_3459_ == 0)
{
goto v___jp_3453_;
}
else
{
size_t v___x_3460_; size_t v___x_3461_; uint8_t v___x_3462_; 
v___x_3460_ = lean_unbox(v_m_3422_);
v___x_3461_ = ((size_t)1ULL);
v___x_3462_ = lean_usize_dec_eq(v___x_3460_, v___x_3461_);
if (v___x_3462_ == 0)
{
goto v___jp_3453_;
}
else
{
size_t v___x_3463_; lean_object* v___x_3464_; 
lean_dec(v_m_3422_);
lean_dec(v_e_3421_);
lean_dec(v_b_3420_);
v___x_3463_ = ((size_t)0ULL);
v___x_3464_ = lean_box(v___x_3463_);
return v___x_3464_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object* v_a_3470_, lean_object* v_b_3471_){
_start:
{
lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3489_; uint8_t v___x_3499_; 
v___x_3499_ = lean_is_scalar(v_a_3470_);
if (v___x_3499_ == 0)
{
goto v___jp_3494_;
}
else
{
uint8_t v___x_3500_; 
v___x_3500_ = lean_is_scalar(v_b_3471_);
if (v___x_3500_ == 0)
{
goto v___jp_3494_;
}
else
{
size_t v___x_3501_; size_t v___x_3502_; size_t v___x_3503_; lean_object* v___x_3504_; 
v___x_3501_ = lean_unbox(v_a_3470_);
lean_dec(v_a_3470_);
v___x_3502_ = lean_unbox(v_b_3471_);
lean_dec(v_b_3471_);
v___x_3503_ = l_Lean_Runtime_gcdUSize(v___x_3501_, v___x_3502_);
v___x_3504_ = lean_box(v___x_3503_);
return v___x_3504_;
}
}
v___jp_3472_:
{
lean_object* v___x_3475_; size_t v___x_3476_; size_t v___x_3477_; size_t v___x_3478_; size_t v___x_3479_; uint8_t v___x_3480_; 
v___x_3475_ = l_Lean_Runtime_Big_gcd(v___y_3473_, v___y_3474_);
v___x_3476_ = lean_sarray_size(v___x_3475_);
v___x_3477_ = ((size_t)3ULL);
v___x_3478_ = lean_usize_shift_right(v___x_3476_, v___x_3477_);
v___x_3479_ = ((size_t)1ULL);
v___x_3480_ = lean_usize_dec_le(v___x_3478_, v___x_3479_);
if (v___x_3480_ == 0)
{
return v___x_3475_;
}
else
{
uint64_t v_v_3481_; size_t v___x_3482_; size_t v___x_3483_; uint64_t v___x_3484_; uint8_t v___x_3485_; 
v_v_3481_ = l_Lean_Runtime_Big_low64(v___x_3475_);
v___x_3482_ = ((size_t)18446744073709551615ULL);
v___x_3483_ = lean_usize_shift_right(v___x_3482_, v___x_3479_);
v___x_3484_ = lean_usize_to_uint64(v___x_3483_);
v___x_3485_ = lean_uint64_dec_le(v_v_3481_, v___x_3484_);
if (v___x_3485_ == 0)
{
return v___x_3475_;
}
else
{
size_t v___x_3486_; lean_object* v___x_3487_; 
lean_dec_ref(v___x_3475_);
v___x_3486_ = lean_uint64_to_usize(v_v_3481_);
v___x_3487_ = lean_box(v___x_3486_);
return v___x_3487_;
}
}
}
v___jp_3488_:
{
uint8_t v___x_3490_; 
v___x_3490_ = lean_is_scalar(v_b_3471_);
if (v___x_3490_ == 0)
{
v___y_3473_ = v___y_3489_;
v___y_3474_ = v_b_3471_;
goto v___jp_3472_;
}
else
{
size_t v___x_3491_; uint64_t v___x_3492_; lean_object* v___x_3493_; 
v___x_3491_ = lean_unbox(v_b_3471_);
lean_dec(v_b_3471_);
v___x_3492_ = lean_usize_to_uint64(v___x_3491_);
v___x_3493_ = l_Lean_Runtime_Big_ofUInt64(v___x_3492_);
v___y_3473_ = v___y_3489_;
v___y_3474_ = v___x_3493_;
goto v___jp_3472_;
}
}
v___jp_3494_:
{
uint8_t v___x_3495_; 
v___x_3495_ = lean_is_scalar(v_a_3470_);
if (v___x_3495_ == 0)
{
v___y_3489_ = v_a_3470_;
goto v___jp_3488_;
}
else
{
size_t v___x_3496_; uint64_t v___x_3497_; lean_object* v___x_3498_; 
v___x_3496_ = lean_unbox(v_a_3470_);
lean_dec(v_a_3470_);
v___x_3497_ = lean_usize_to_uint64(v___x_3496_);
v___x_3498_ = l_Lean_Runtime_Big_ofUInt64(v___x_3497_);
v___y_3489_ = v___x_3498_;
goto v___jp_3488_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object* v_a_3505_){
_start:
{
uint8_t v___x_3506_; 
v___x_3506_ = lean_is_scalar(v_a_3505_);
if (v___x_3506_ == 0)
{
size_t v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = l_Lean_Runtime_Big_log2(v_a_3505_);
lean_dec(v_a_3505_);
v___x_3508_ = lean_usize_to_nat(v___x_3507_);
return v___x_3508_;
}
else
{
size_t v___x_3509_; size_t v___x_3510_; lean_object* v___x_3511_; 
v___x_3509_ = lean_unbox(v_a_3505_);
lean_dec(v_a_3505_);
v___x_3510_ = l_Lean_Runtime_log2USize(v___x_3509_);
v___x_3511_ = lean_box(v___x_3510_);
return v___x_3511_;
}
}
}
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object* v_a_3512_){
_start:
{
uint8_t v___x_3513_; 
v___x_3513_ = lean_is_scalar(v_a_3512_);
if (v___x_3513_ == 0)
{
size_t v___x_3514_; 
v___x_3514_ = lean_sarray_size(v_a_3512_);
lean_dec(v_a_3512_);
return v___x_3514_;
}
else
{
lean_object* v___x_3515_; lean_object* v___x_3516_; uint8_t v___x_3517_; 
lean_dec(v_a_3512_);
v___x_3515_ = l_System_Platform_numBits;
v___x_3516_ = lean_unsigned_to_nat(64u);
v___x_3517_ = lean_nat_dec_eq(v___x_3515_, v___x_3516_);
if (v___x_3517_ == 0)
{
size_t v___x_3518_; 
v___x_3518_ = ((size_t)4ULL);
return v___x_3518_;
}
else
{
size_t v___x_3519_; 
v___x_3519_ = ((size_t)8ULL);
return v___x_3519_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natSizeInBytes___boxed(lean_object* v_a_3520_){
_start:
{
size_t v_res_3521_; lean_object* v_r_3522_; 
v_res_3521_ = lean_bignum_nat_size_in_bytes(v_a_3520_);
v_r_3522_ = lean_box_usize(v_res_3521_);
return v_r_3522_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object* v_a_3523_){
_start:
{
uint8_t v___x_3524_; 
v___x_3524_ = lean_is_scalar(v_a_3523_);
if (v___x_3524_ == 0)
{
size_t v___x_3525_; lean_object* v___x_3526_; 
v___x_3525_ = l_Lean_Runtime_Big_trailingZeros(v_a_3523_);
lean_dec(v_a_3523_);
v___x_3526_ = lean_usize_to_nat(v___x_3525_);
return v___x_3526_;
}
else
{
size_t v___x_3527_; size_t v___x_3528_; size_t v___x_3529_; size_t v___x_3530_; size_t v___x_3531_; lean_object* v___x_3532_; 
v___x_3527_ = lean_unbox(v_a_3523_);
lean_dec(v_a_3523_);
v___x_3528_ = ((size_t)0ULL);
v___x_3529_ = lean_usize_sub(v___x_3528_, v___x_3527_);
v___x_3530_ = lean_usize_land(v___x_3527_, v___x_3529_);
v___x_3531_ = l_Lean_Runtime_log2USize(v___x_3530_);
v___x_3532_ = lean_box(v___x_3531_);
return v___x_3532_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object* v_a_3533_){
_start:
{
uint32_t v___y_3535_; uint8_t v___x_3543_; 
v___x_3543_ = lean_is_scalar(v_a_3533_);
if (v___x_3543_ == 0)
{
size_t v___x_3544_; lean_object* v___x_3545_; 
v___x_3544_ = l_Lean_Runtime_Big_trailingZeros(v_a_3533_);
lean_dec(v_a_3533_);
v___x_3545_ = lean_usize_to_nat(v___x_3544_);
return v___x_3545_;
}
else
{
size_t v___x_3546_; uint32_t v_v_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; uint8_t v___x_3550_; 
v___x_3546_ = lean_unbox(v_a_3533_);
lean_dec(v_a_3533_);
v_v_3547_ = lean_usize_to_uint32(v___x_3546_);
v___x_3548_ = l_System_Platform_numBits;
v___x_3549_ = lean_unsigned_to_nat(64u);
v___x_3550_ = lean_nat_dec_eq(v___x_3548_, v___x_3549_);
if (v___x_3550_ == 0)
{
uint32_t v___x_3551_; uint32_t v___x_3552_; uint32_t v___x_3553_; uint8_t v___x_3554_; 
v___x_3551_ = 1073741824;
v___x_3552_ = lean_uint32_land(v_v_3547_, v___x_3551_);
v___x_3553_ = 0;
v___x_3554_ = lean_uint32_dec_eq(v___x_3552_, v___x_3553_);
if (v___x_3554_ == 0)
{
uint32_t v___x_3555_; uint32_t v___x_3556_; 
v___x_3555_ = 2147483648;
v___x_3556_ = lean_uint32_lor(v_v_3547_, v___x_3555_);
v___y_3535_ = v___x_3556_;
goto v___jp_3534_;
}
else
{
v___y_3535_ = v_v_3547_;
goto v___jp_3534_;
}
}
else
{
v___y_3535_ = v_v_3547_;
goto v___jp_3534_;
}
}
v___jp_3534_:
{
uint64_t v_v_3536_; uint64_t v___x_3537_; uint64_t v___x_3538_; uint64_t v___x_3539_; uint64_t v___x_3540_; size_t v___x_3541_; lean_object* v___x_3542_; 
v_v_3536_ = lean_int32_to_int64(v___y_3535_);
v___x_3537_ = 0ULL;
v___x_3538_ = lean_uint64_sub(v___x_3537_, v_v_3536_);
v___x_3539_ = lean_uint64_land(v_v_3536_, v___x_3538_);
v___x_3540_ = lean_uint64_log2(v___x_3539_);
v___x_3541_ = lean_uint64_to_usize(v___x_3540_);
v___x_3542_ = lean_box(v___x_3541_);
return v___x_3542_;
}
}
}
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object* v_a_3557_){
_start:
{
size_t v___x_3558_; size_t v___x_3559_; size_t v___x_3560_; size_t v___x_3561_; uint8_t v___x_3562_; 
v___x_3558_ = lean_sarray_size(v_a_3557_);
v___x_3559_ = ((size_t)3ULL);
v___x_3560_ = lean_usize_shift_right(v___x_3558_, v___x_3559_);
v___x_3561_ = ((size_t)1ULL);
v___x_3562_ = lean_usize_dec_le(v___x_3560_, v___x_3561_);
if (v___x_3562_ == 0)
{
return v_a_3557_;
}
else
{
uint64_t v_v_3563_; size_t v___x_3564_; size_t v___x_3565_; uint64_t v___x_3566_; uint8_t v___x_3567_; 
v_v_3563_ = l_Lean_Runtime_Big_low64(v_a_3557_);
v___x_3564_ = ((size_t)18446744073709551615ULL);
v___x_3565_ = lean_usize_shift_right(v___x_3564_, v___x_3561_);
v___x_3566_ = lean_usize_to_uint64(v___x_3565_);
v___x_3567_ = lean_uint64_dec_le(v_v_3563_, v___x_3566_);
if (v___x_3567_ == 0)
{
return v_a_3557_;
}
else
{
size_t v___x_3568_; lean_object* v___x_3569_; 
lean_dec(v_a_3557_);
v___x_3568_ = lean_uint64_to_usize(v_v_3563_);
v___x_3569_ = lean_box(v___x_3568_);
return v___x_3569_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object* v_a_3570_){
_start:
{
lean_object* v_mag_3572_; lean_object* v_mag_3576_; uint32_t v___y_3580_; uint8_t v___x_3589_; 
v___x_3589_ = lean_is_scalar(v_a_3570_);
if (v___x_3589_ == 0)
{
size_t v___x_3590_; size_t v___x_3591_; size_t v___x_3592_; size_t v___x_3593_; uint8_t v___x_3594_; 
v___x_3590_ = lean_sarray_size(v_a_3570_);
v___x_3591_ = ((size_t)7ULL);
v___x_3592_ = lean_usize_land(v___x_3590_, v___x_3591_);
v___x_3593_ = ((size_t)1ULL);
v___x_3594_ = lean_usize_dec_eq(v___x_3592_, v___x_3593_);
if (v___x_3594_ == 0)
{
v_mag_3576_ = v_a_3570_;
goto v___jp_3575_;
}
else
{
v_mag_3572_ = v_a_3570_;
goto v___jp_3571_;
}
}
else
{
size_t v___x_3595_; uint32_t v_v_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; uint8_t v___x_3599_; 
v___x_3595_ = lean_unbox(v_a_3570_);
lean_dec(v_a_3570_);
v_v_3596_ = lean_usize_to_uint32(v___x_3595_);
v___x_3597_ = l_System_Platform_numBits;
v___x_3598_ = lean_unsigned_to_nat(64u);
v___x_3599_ = lean_nat_dec_eq(v___x_3597_, v___x_3598_);
if (v___x_3599_ == 0)
{
uint32_t v___x_3600_; uint32_t v___x_3601_; uint32_t v___x_3602_; uint8_t v___x_3603_; 
v___x_3600_ = 1073741824;
v___x_3601_ = lean_uint32_land(v_v_3596_, v___x_3600_);
v___x_3602_ = 0;
v___x_3603_ = lean_uint32_dec_eq(v___x_3601_, v___x_3602_);
if (v___x_3603_ == 0)
{
uint32_t v___x_3604_; uint32_t v___x_3605_; 
v___x_3604_ = 2147483648;
v___x_3605_ = lean_uint32_lor(v_v_3596_, v___x_3604_);
v___y_3580_ = v___x_3605_;
goto v___jp_3579_;
}
else
{
v___y_3580_ = v_v_3596_;
goto v___jp_3579_;
}
}
else
{
v___y_3580_ = v_v_3596_;
goto v___jp_3579_;
}
}
v___jp_3571_:
{
uint8_t v___x_3573_; lean_object* v___x_3574_; 
v___x_3573_ = 0;
v___x_3574_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3573_, v_mag_3572_);
return v___x_3574_;
}
v___jp_3575_:
{
uint8_t v___x_3577_; lean_object* v___x_3578_; 
v___x_3577_ = 1;
v___x_3578_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3577_, v_mag_3576_);
return v___x_3578_;
}
v___jp_3579_:
{
uint64_t v___x_3581_; lean_object* v___x_3582_; uint64_t v___x_3583_; uint8_t v___x_3584_; 
v___x_3581_ = lean_int32_to_int64(v___y_3580_);
v___x_3582_ = lean_unsigned_to_nat(0u);
v___x_3583_ = lean_int64_of_nat(v___x_3582_);
v___x_3584_ = lean_int64_dec_lt(v___x_3581_, v___x_3583_);
if (v___x_3584_ == 0)
{
lean_object* v___x_3585_; 
v___x_3585_ = l_Lean_Runtime_Big_ofUInt64(v___x_3581_);
v_mag_3576_ = v___x_3585_;
goto v___jp_3575_;
}
else
{
uint64_t v___x_3586_; uint64_t v___x_3587_; lean_object* v___x_3588_; 
v___x_3586_ = 0ULL;
v___x_3587_ = lean_uint64_sub(v___x_3586_, v___x_3581_);
v___x_3588_ = l_Lean_Runtime_Big_ofUInt64(v___x_3587_);
v_mag_3572_ = v___x_3588_;
goto v___jp_3571_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object* v_a_3606_, lean_object* v_b_3607_){
_start:
{
lean_object* v___y_3609_; uint8_t v___y_3610_; lean_object* v___y_3611_; uint8_t v___y_3612_; lean_object* v___y_3623_; uint8_t v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3629_; uint8_t v___y_3630_; uint8_t v_isNeg_3631_; lean_object* v_mag_3632_; lean_object* v___y_3634_; uint8_t v___y_3635_; uint8_t v_isNeg_3636_; lean_object* v_mag_3637_; lean_object* v___y_3639_; uint8_t v___y_3640_; uint8_t v___y_3641_; uint32_t v___y_3642_; uint8_t v_isNeg_3652_; lean_object* v_mag_3653_; uint8_t v___x_3671_; uint32_t v___y_3673_; 
v___x_3671_ = lean_is_scalar(v_a_3606_);
if (v___x_3671_ == 0)
{
size_t v___x_3682_; size_t v___x_3683_; size_t v___x_3684_; size_t v___x_3685_; uint8_t v___x_3686_; 
v___x_3682_ = lean_sarray_size(v_a_3606_);
v___x_3683_ = ((size_t)7ULL);
v___x_3684_ = lean_usize_land(v___x_3682_, v___x_3683_);
v___x_3685_ = ((size_t)1ULL);
v___x_3686_ = lean_usize_dec_eq(v___x_3684_, v___x_3685_);
v_isNeg_3652_ = v___x_3686_;
v_mag_3653_ = v_a_3606_;
goto v___jp_3651_;
}
else
{
size_t v___x_3687_; uint32_t v_v_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; uint8_t v___x_3691_; 
v___x_3687_ = lean_unbox(v_a_3606_);
lean_dec(v_a_3606_);
v_v_3688_ = lean_usize_to_uint32(v___x_3687_);
v___x_3689_ = l_System_Platform_numBits;
v___x_3690_ = lean_unsigned_to_nat(64u);
v___x_3691_ = lean_nat_dec_eq(v___x_3689_, v___x_3690_);
if (v___x_3691_ == 0)
{
uint32_t v___x_3692_; uint32_t v___x_3693_; uint32_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3692_ = 1073741824;
v___x_3693_ = lean_uint32_land(v_v_3688_, v___x_3692_);
v___x_3694_ = 0;
v___x_3695_ = lean_uint32_dec_eq(v___x_3693_, v___x_3694_);
if (v___x_3695_ == 0)
{
uint32_t v___x_3696_; uint32_t v___x_3697_; 
v___x_3696_ = 2147483648;
v___x_3697_ = lean_uint32_lor(v_v_3688_, v___x_3696_);
v___y_3673_ = v___x_3697_;
goto v___jp_3672_;
}
else
{
v___y_3673_ = v_v_3688_;
goto v___jp_3672_;
}
}
else
{
v___y_3673_ = v_v_3688_;
goto v___jp_3672_;
}
}
v___jp_3608_:
{
uint8_t v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; uint8_t v___x_3617_; 
v___x_3613_ = l_Lean_Runtime_Big_cmp(v___y_3609_, v___y_3611_);
v___x_3614_ = lean_box(v___x_3613_);
v___x_3615_ = lean_obj_tag_nat(v___x_3614_);
lean_dec(v___x_3614_);
v___x_3616_ = lean_unsigned_to_nat(0u);
v___x_3617_ = lean_nat_dec_eq(v___x_3615_, v___x_3616_);
if (v___x_3617_ == 0)
{
lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3618_ = l_Lean_Runtime_Big_sub(v___y_3609_, v___y_3611_);
lean_dec_ref(v___y_3611_);
lean_dec_ref(v___y_3609_);
v___x_3619_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3610_, v___x_3618_);
return v___x_3619_;
}
else
{
lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3620_ = l_Lean_Runtime_Big_sub(v___y_3611_, v___y_3609_);
lean_dec_ref(v___y_3609_);
lean_dec_ref(v___y_3611_);
v___x_3621_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3612_, v___x_3620_);
return v___x_3621_;
}
}
v___jp_3622_:
{
lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3626_ = l_Lean_Runtime_Big_add(v___y_3623_, v___y_3625_);
lean_dec_ref(v___y_3625_);
lean_dec_ref(v___y_3623_);
v___x_3627_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3624_, v___x_3626_);
return v___x_3627_;
}
v___jp_3628_:
{
if (v___y_3630_ == 0)
{
v___y_3623_ = v___y_3629_;
v___y_3624_ = v___y_3630_;
v___y_3625_ = v_mag_3632_;
goto v___jp_3622_;
}
else
{
v___y_3609_ = v___y_3629_;
v___y_3610_ = v___y_3630_;
v___y_3611_ = v_mag_3632_;
v___y_3612_ = v_isNeg_3631_;
goto v___jp_3608_;
}
}
v___jp_3633_:
{
if (v_isNeg_3636_ == 0)
{
v___y_3629_ = v___y_3634_;
v___y_3630_ = v___y_3635_;
v_isNeg_3631_ = v_isNeg_3636_;
v_mag_3632_ = v_mag_3637_;
goto v___jp_3628_;
}
else
{
if (v___y_3635_ == 0)
{
v___y_3609_ = v___y_3634_;
v___y_3610_ = v___y_3635_;
v___y_3611_ = v_mag_3637_;
v___y_3612_ = v_isNeg_3636_;
goto v___jp_3608_;
}
else
{
v___y_3623_ = v___y_3634_;
v___y_3624_ = v___y_3635_;
v___y_3625_ = v_mag_3637_;
goto v___jp_3622_;
}
}
}
v___jp_3638_:
{
uint64_t v___x_3643_; lean_object* v___x_3644_; uint64_t v___x_3645_; uint8_t v___x_3646_; 
v___x_3643_ = lean_int32_to_int64(v___y_3642_);
v___x_3644_ = lean_unsigned_to_nat(0u);
v___x_3645_ = lean_int64_of_nat(v___x_3644_);
v___x_3646_ = lean_int64_dec_lt(v___x_3643_, v___x_3645_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3647_; 
v___x_3647_ = l_Lean_Runtime_Big_ofUInt64(v___x_3643_);
v___y_3629_ = v___y_3639_;
v___y_3630_ = v___y_3641_;
v_isNeg_3631_ = v___x_3646_;
v_mag_3632_ = v___x_3647_;
goto v___jp_3628_;
}
else
{
uint64_t v___x_3648_; uint64_t v___x_3649_; lean_object* v___x_3650_; 
v___x_3648_ = 0ULL;
v___x_3649_ = lean_uint64_sub(v___x_3648_, v___x_3643_);
v___x_3650_ = l_Lean_Runtime_Big_ofUInt64(v___x_3649_);
v___y_3634_ = v___y_3639_;
v___y_3635_ = v___y_3641_;
v_isNeg_3636_ = v___y_3640_;
v_mag_3637_ = v___x_3650_;
goto v___jp_3633_;
}
}
v___jp_3651_:
{
uint8_t v___x_3654_; 
v___x_3654_ = lean_is_scalar(v_b_3607_);
if (v___x_3654_ == 0)
{
size_t v___x_3655_; size_t v___x_3656_; size_t v___x_3657_; size_t v___x_3658_; uint8_t v___x_3659_; 
v___x_3655_ = lean_sarray_size(v_b_3607_);
v___x_3656_ = ((size_t)7ULL);
v___x_3657_ = lean_usize_land(v___x_3655_, v___x_3656_);
v___x_3658_ = ((size_t)1ULL);
v___x_3659_ = lean_usize_dec_eq(v___x_3657_, v___x_3658_);
v___y_3634_ = v_mag_3653_;
v___y_3635_ = v_isNeg_3652_;
v_isNeg_3636_ = v___x_3659_;
v_mag_3637_ = v_b_3607_;
goto v___jp_3633_;
}
else
{
size_t v___x_3660_; uint32_t v_v_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; uint8_t v___x_3664_; 
v___x_3660_ = lean_unbox(v_b_3607_);
lean_dec(v_b_3607_);
v_v_3661_ = lean_usize_to_uint32(v___x_3660_);
v___x_3662_ = l_System_Platform_numBits;
v___x_3663_ = lean_unsigned_to_nat(64u);
v___x_3664_ = lean_nat_dec_eq(v___x_3662_, v___x_3663_);
if (v___x_3664_ == 0)
{
uint32_t v___x_3665_; uint32_t v___x_3666_; uint32_t v___x_3667_; uint8_t v___x_3668_; 
v___x_3665_ = 1073741824;
v___x_3666_ = lean_uint32_land(v_v_3661_, v___x_3665_);
v___x_3667_ = 0;
v___x_3668_ = lean_uint32_dec_eq(v___x_3666_, v___x_3667_);
if (v___x_3668_ == 0)
{
uint32_t v___x_3669_; uint32_t v___x_3670_; 
v___x_3669_ = 2147483648;
v___x_3670_ = lean_uint32_lor(v_v_3661_, v___x_3669_);
v___y_3639_ = v_mag_3653_;
v___y_3640_ = v___x_3654_;
v___y_3641_ = v_isNeg_3652_;
v___y_3642_ = v___x_3670_;
goto v___jp_3638_;
}
else
{
v___y_3639_ = v_mag_3653_;
v___y_3640_ = v___x_3654_;
v___y_3641_ = v_isNeg_3652_;
v___y_3642_ = v_v_3661_;
goto v___jp_3638_;
}
}
else
{
v___y_3639_ = v_mag_3653_;
v___y_3640_ = v___x_3654_;
v___y_3641_ = v_isNeg_3652_;
v___y_3642_ = v_v_3661_;
goto v___jp_3638_;
}
}
}
v___jp_3672_:
{
uint64_t v___x_3674_; lean_object* v___x_3675_; uint64_t v___x_3676_; uint8_t v___x_3677_; 
v___x_3674_ = lean_int32_to_int64(v___y_3673_);
v___x_3675_ = lean_unsigned_to_nat(0u);
v___x_3676_ = lean_int64_of_nat(v___x_3675_);
v___x_3677_ = lean_int64_dec_lt(v___x_3674_, v___x_3676_);
if (v___x_3677_ == 0)
{
lean_object* v___x_3678_; 
v___x_3678_ = l_Lean_Runtime_Big_ofUInt64(v___x_3674_);
v_isNeg_3652_ = v___x_3677_;
v_mag_3653_ = v___x_3678_;
goto v___jp_3651_;
}
else
{
uint64_t v___x_3679_; uint64_t v___x_3680_; lean_object* v___x_3681_; 
v___x_3679_ = 0ULL;
v___x_3680_ = lean_uint64_sub(v___x_3679_, v___x_3674_);
v___x_3681_ = l_Lean_Runtime_Big_ofUInt64(v___x_3680_);
v_isNeg_3652_ = v___x_3671_;
v_mag_3653_ = v___x_3681_;
goto v___jp_3651_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object* v_a_3698_, lean_object* v_b_3699_){
_start:
{
lean_object* v___y_3701_; uint8_t v___y_3702_; uint8_t v___y_3703_; lean_object* v___y_3704_; lean_object* v___y_3715_; uint8_t v___y_3716_; lean_object* v___y_3717_; lean_object* v___y_3721_; uint8_t v___y_3722_; lean_object* v_mag_3723_; lean_object* v___y_3726_; uint8_t v___y_3727_; uint8_t v_isNeg_3728_; lean_object* v_mag_3729_; lean_object* v___y_3732_; uint8_t v___y_3733_; uint8_t v___y_3734_; uint32_t v___y_3735_; uint8_t v_isNeg_3745_; lean_object* v_mag_3746_; uint8_t v___x_3764_; uint32_t v___y_3766_; 
v___x_3764_ = lean_is_scalar(v_a_3698_);
if (v___x_3764_ == 0)
{
size_t v___x_3775_; size_t v___x_3776_; size_t v___x_3777_; size_t v___x_3778_; uint8_t v___x_3779_; 
v___x_3775_ = lean_sarray_size(v_a_3698_);
v___x_3776_ = ((size_t)7ULL);
v___x_3777_ = lean_usize_land(v___x_3775_, v___x_3776_);
v___x_3778_ = ((size_t)1ULL);
v___x_3779_ = lean_usize_dec_eq(v___x_3777_, v___x_3778_);
v_isNeg_3745_ = v___x_3779_;
v_mag_3746_ = v_a_3698_;
goto v___jp_3744_;
}
else
{
size_t v___x_3780_; uint32_t v_v_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; 
v___x_3780_ = lean_unbox(v_a_3698_);
lean_dec(v_a_3698_);
v_v_3781_ = lean_usize_to_uint32(v___x_3780_);
v___x_3782_ = l_System_Platform_numBits;
v___x_3783_ = lean_unsigned_to_nat(64u);
v___x_3784_ = lean_nat_dec_eq(v___x_3782_, v___x_3783_);
if (v___x_3784_ == 0)
{
uint32_t v___x_3785_; uint32_t v___x_3786_; uint32_t v___x_3787_; uint8_t v___x_3788_; 
v___x_3785_ = 1073741824;
v___x_3786_ = lean_uint32_land(v_v_3781_, v___x_3785_);
v___x_3787_ = 0;
v___x_3788_ = lean_uint32_dec_eq(v___x_3786_, v___x_3787_);
if (v___x_3788_ == 0)
{
uint32_t v___x_3789_; uint32_t v___x_3790_; 
v___x_3789_ = 2147483648;
v___x_3790_ = lean_uint32_lor(v_v_3781_, v___x_3789_);
v___y_3766_ = v___x_3790_;
goto v___jp_3765_;
}
else
{
v___y_3766_ = v_v_3781_;
goto v___jp_3765_;
}
}
else
{
v___y_3766_ = v_v_3781_;
goto v___jp_3765_;
}
}
v___jp_3700_:
{
uint8_t v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; uint8_t v___x_3709_; 
v___x_3705_ = l_Lean_Runtime_Big_cmp(v___y_3701_, v___y_3704_);
v___x_3706_ = lean_box(v___x_3705_);
v___x_3707_ = lean_obj_tag_nat(v___x_3706_);
lean_dec(v___x_3706_);
v___x_3708_ = lean_unsigned_to_nat(0u);
v___x_3709_ = lean_nat_dec_eq(v___x_3707_, v___x_3708_);
if (v___x_3709_ == 0)
{
lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3710_ = l_Lean_Runtime_Big_sub(v___y_3701_, v___y_3704_);
lean_dec_ref(v___y_3704_);
lean_dec_ref(v___y_3701_);
v___x_3711_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3702_, v___x_3710_);
return v___x_3711_;
}
else
{
lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3712_ = l_Lean_Runtime_Big_sub(v___y_3704_, v___y_3701_);
lean_dec_ref(v___y_3701_);
lean_dec_ref(v___y_3704_);
v___x_3713_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3703_, v___x_3712_);
return v___x_3713_;
}
}
v___jp_3714_:
{
lean_object* v___x_3718_; lean_object* v___x_3719_; 
v___x_3718_ = l_Lean_Runtime_Big_add(v___y_3715_, v___y_3717_);
lean_dec_ref(v___y_3717_);
lean_dec_ref(v___y_3715_);
v___x_3719_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3716_, v___x_3718_);
return v___x_3719_;
}
v___jp_3720_:
{
if (v___y_3722_ == 0)
{
uint8_t v___x_3724_; 
v___x_3724_ = 1;
v___y_3701_ = v___y_3721_;
v___y_3702_ = v___y_3722_;
v___y_3703_ = v___x_3724_;
v___y_3704_ = v_mag_3723_;
goto v___jp_3700_;
}
else
{
v___y_3715_ = v___y_3721_;
v___y_3716_ = v___y_3722_;
v___y_3717_ = v_mag_3723_;
goto v___jp_3714_;
}
}
v___jp_3725_:
{
if (v_isNeg_3728_ == 0)
{
v___y_3721_ = v___y_3726_;
v___y_3722_ = v___y_3727_;
v_mag_3723_ = v_mag_3729_;
goto v___jp_3720_;
}
else
{
if (v___y_3727_ == 0)
{
v___y_3715_ = v___y_3726_;
v___y_3716_ = v___y_3727_;
v___y_3717_ = v_mag_3729_;
goto v___jp_3714_;
}
else
{
uint8_t v___x_3730_; 
v___x_3730_ = 0;
v___y_3701_ = v___y_3726_;
v___y_3702_ = v___y_3727_;
v___y_3703_ = v___x_3730_;
v___y_3704_ = v_mag_3729_;
goto v___jp_3700_;
}
}
}
v___jp_3731_:
{
uint64_t v___x_3736_; lean_object* v___x_3737_; uint64_t v___x_3738_; uint8_t v___x_3739_; 
v___x_3736_ = lean_int32_to_int64(v___y_3735_);
v___x_3737_ = lean_unsigned_to_nat(0u);
v___x_3738_ = lean_int64_of_nat(v___x_3737_);
v___x_3739_ = lean_int64_dec_lt(v___x_3736_, v___x_3738_);
if (v___x_3739_ == 0)
{
lean_object* v___x_3740_; 
v___x_3740_ = l_Lean_Runtime_Big_ofUInt64(v___x_3736_);
v___y_3721_ = v___y_3732_;
v___y_3722_ = v___y_3733_;
v_mag_3723_ = v___x_3740_;
goto v___jp_3720_;
}
else
{
uint64_t v___x_3741_; uint64_t v___x_3742_; lean_object* v___x_3743_; 
v___x_3741_ = 0ULL;
v___x_3742_ = lean_uint64_sub(v___x_3741_, v___x_3736_);
v___x_3743_ = l_Lean_Runtime_Big_ofUInt64(v___x_3742_);
v___y_3726_ = v___y_3732_;
v___y_3727_ = v___y_3733_;
v_isNeg_3728_ = v___y_3734_;
v_mag_3729_ = v___x_3743_;
goto v___jp_3725_;
}
}
v___jp_3744_:
{
uint8_t v___x_3747_; 
v___x_3747_ = lean_is_scalar(v_b_3699_);
if (v___x_3747_ == 0)
{
size_t v___x_3748_; size_t v___x_3749_; size_t v___x_3750_; size_t v___x_3751_; uint8_t v___x_3752_; 
v___x_3748_ = lean_sarray_size(v_b_3699_);
v___x_3749_ = ((size_t)7ULL);
v___x_3750_ = lean_usize_land(v___x_3748_, v___x_3749_);
v___x_3751_ = ((size_t)1ULL);
v___x_3752_ = lean_usize_dec_eq(v___x_3750_, v___x_3751_);
v___y_3726_ = v_mag_3746_;
v___y_3727_ = v_isNeg_3745_;
v_isNeg_3728_ = v___x_3752_;
v_mag_3729_ = v_b_3699_;
goto v___jp_3725_;
}
else
{
size_t v___x_3753_; uint32_t v_v_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; uint8_t v___x_3757_; 
v___x_3753_ = lean_unbox(v_b_3699_);
lean_dec(v_b_3699_);
v_v_3754_ = lean_usize_to_uint32(v___x_3753_);
v___x_3755_ = l_System_Platform_numBits;
v___x_3756_ = lean_unsigned_to_nat(64u);
v___x_3757_ = lean_nat_dec_eq(v___x_3755_, v___x_3756_);
if (v___x_3757_ == 0)
{
uint32_t v___x_3758_; uint32_t v___x_3759_; uint32_t v___x_3760_; uint8_t v___x_3761_; 
v___x_3758_ = 1073741824;
v___x_3759_ = lean_uint32_land(v_v_3754_, v___x_3758_);
v___x_3760_ = 0;
v___x_3761_ = lean_uint32_dec_eq(v___x_3759_, v___x_3760_);
if (v___x_3761_ == 0)
{
uint32_t v___x_3762_; uint32_t v___x_3763_; 
v___x_3762_ = 2147483648;
v___x_3763_ = lean_uint32_lor(v_v_3754_, v___x_3762_);
v___y_3732_ = v_mag_3746_;
v___y_3733_ = v_isNeg_3745_;
v___y_3734_ = v___x_3747_;
v___y_3735_ = v___x_3763_;
goto v___jp_3731_;
}
else
{
v___y_3732_ = v_mag_3746_;
v___y_3733_ = v_isNeg_3745_;
v___y_3734_ = v___x_3747_;
v___y_3735_ = v_v_3754_;
goto v___jp_3731_;
}
}
else
{
v___y_3732_ = v_mag_3746_;
v___y_3733_ = v_isNeg_3745_;
v___y_3734_ = v___x_3747_;
v___y_3735_ = v_v_3754_;
goto v___jp_3731_;
}
}
}
v___jp_3765_:
{
uint64_t v___x_3767_; lean_object* v___x_3768_; uint64_t v___x_3769_; uint8_t v___x_3770_; 
v___x_3767_ = lean_int32_to_int64(v___y_3766_);
v___x_3768_ = lean_unsigned_to_nat(0u);
v___x_3769_ = lean_int64_of_nat(v___x_3768_);
v___x_3770_ = lean_int64_dec_lt(v___x_3767_, v___x_3769_);
if (v___x_3770_ == 0)
{
lean_object* v___x_3771_; 
v___x_3771_ = l_Lean_Runtime_Big_ofUInt64(v___x_3767_);
v_isNeg_3745_ = v___x_3770_;
v_mag_3746_ = v___x_3771_;
goto v___jp_3744_;
}
else
{
uint64_t v___x_3772_; uint64_t v___x_3773_; lean_object* v___x_3774_; 
v___x_3772_ = 0ULL;
v___x_3773_ = lean_uint64_sub(v___x_3772_, v___x_3767_);
v___x_3774_ = l_Lean_Runtime_Big_ofUInt64(v___x_3773_);
v_isNeg_3745_ = v___x_3764_;
v_mag_3746_ = v___x_3774_;
goto v___jp_3744_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object* v_a_3791_, lean_object* v_b_3792_){
_start:
{
lean_object* v___y_3794_; lean_object* v___y_3798_; lean_object* v___y_3802_; uint8_t v___y_3803_; lean_object* v_mag_3804_; lean_object* v___y_3807_; uint8_t v___y_3808_; uint8_t v_isNeg_3809_; lean_object* v_mag_3810_; uint8_t v___y_3813_; lean_object* v___y_3814_; uint8_t v___y_3815_; uint32_t v___y_3816_; uint8_t v_isNeg_3826_; lean_object* v_mag_3827_; uint8_t v___x_3845_; uint32_t v___y_3847_; 
v___x_3845_ = lean_is_scalar(v_a_3791_);
if (v___x_3845_ == 0)
{
size_t v___x_3856_; size_t v___x_3857_; size_t v___x_3858_; size_t v___x_3859_; uint8_t v___x_3860_; 
v___x_3856_ = lean_sarray_size(v_a_3791_);
v___x_3857_ = ((size_t)7ULL);
v___x_3858_ = lean_usize_land(v___x_3856_, v___x_3857_);
v___x_3859_ = ((size_t)1ULL);
v___x_3860_ = lean_usize_dec_eq(v___x_3858_, v___x_3859_);
v_isNeg_3826_ = v___x_3860_;
v_mag_3827_ = v_a_3791_;
goto v___jp_3825_;
}
else
{
size_t v___x_3861_; uint32_t v_v_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; uint8_t v___x_3865_; 
v___x_3861_ = lean_unbox(v_a_3791_);
lean_dec(v_a_3791_);
v_v_3862_ = lean_usize_to_uint32(v___x_3861_);
v___x_3863_ = l_System_Platform_numBits;
v___x_3864_ = lean_unsigned_to_nat(64u);
v___x_3865_ = lean_nat_dec_eq(v___x_3863_, v___x_3864_);
if (v___x_3865_ == 0)
{
uint32_t v___x_3866_; uint32_t v___x_3867_; uint32_t v___x_3868_; uint8_t v___x_3869_; 
v___x_3866_ = 1073741824;
v___x_3867_ = lean_uint32_land(v_v_3862_, v___x_3866_);
v___x_3868_ = 0;
v___x_3869_ = lean_uint32_dec_eq(v___x_3867_, v___x_3868_);
if (v___x_3869_ == 0)
{
uint32_t v___x_3870_; uint32_t v___x_3871_; 
v___x_3870_ = 2147483648;
v___x_3871_ = lean_uint32_lor(v_v_3862_, v___x_3870_);
v___y_3847_ = v___x_3871_;
goto v___jp_3846_;
}
else
{
v___y_3847_ = v_v_3862_;
goto v___jp_3846_;
}
}
else
{
v___y_3847_ = v_v_3862_;
goto v___jp_3846_;
}
}
v___jp_3793_:
{
uint8_t v___x_3795_; lean_object* v___x_3796_; 
v___x_3795_ = 1;
v___x_3796_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3795_, v___y_3794_);
return v___x_3796_;
}
v___jp_3797_:
{
uint8_t v___x_3799_; lean_object* v___x_3800_; 
v___x_3799_ = 0;
v___x_3800_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3799_, v___y_3798_);
return v___x_3800_;
}
v___jp_3801_:
{
lean_object* v___x_3805_; 
v___x_3805_ = l_Lean_Runtime_Big_mul(v___y_3802_, v_mag_3804_);
lean_dec_ref(v_mag_3804_);
lean_dec_ref(v___y_3802_);
if (v___y_3803_ == 0)
{
v___y_3798_ = v___x_3805_;
goto v___jp_3797_;
}
else
{
v___y_3794_ = v___x_3805_;
goto v___jp_3793_;
}
}
v___jp_3806_:
{
if (v_isNeg_3809_ == 0)
{
v___y_3802_ = v___y_3807_;
v___y_3803_ = v___y_3808_;
v_mag_3804_ = v_mag_3810_;
goto v___jp_3801_;
}
else
{
lean_object* v___x_3811_; 
v___x_3811_ = l_Lean_Runtime_Big_mul(v___y_3807_, v_mag_3810_);
lean_dec_ref(v_mag_3810_);
lean_dec_ref(v___y_3807_);
if (v___y_3808_ == 0)
{
v___y_3794_ = v___x_3811_;
goto v___jp_3793_;
}
else
{
v___y_3798_ = v___x_3811_;
goto v___jp_3797_;
}
}
}
v___jp_3812_:
{
uint64_t v___x_3817_; lean_object* v___x_3818_; uint64_t v___x_3819_; uint8_t v___x_3820_; 
v___x_3817_ = lean_int32_to_int64(v___y_3816_);
v___x_3818_ = lean_unsigned_to_nat(0u);
v___x_3819_ = lean_int64_of_nat(v___x_3818_);
v___x_3820_ = lean_int64_dec_lt(v___x_3817_, v___x_3819_);
if (v___x_3820_ == 0)
{
lean_object* v___x_3821_; 
v___x_3821_ = l_Lean_Runtime_Big_ofUInt64(v___x_3817_);
v___y_3802_ = v___y_3814_;
v___y_3803_ = v___y_3815_;
v_mag_3804_ = v___x_3821_;
goto v___jp_3801_;
}
else
{
uint64_t v___x_3822_; uint64_t v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = 0ULL;
v___x_3823_ = lean_uint64_sub(v___x_3822_, v___x_3817_);
v___x_3824_ = l_Lean_Runtime_Big_ofUInt64(v___x_3823_);
v___y_3807_ = v___y_3814_;
v___y_3808_ = v___y_3815_;
v_isNeg_3809_ = v___y_3813_;
v_mag_3810_ = v___x_3824_;
goto v___jp_3806_;
}
}
v___jp_3825_:
{
uint8_t v___x_3828_; 
v___x_3828_ = lean_is_scalar(v_b_3792_);
if (v___x_3828_ == 0)
{
size_t v___x_3829_; size_t v___x_3830_; size_t v___x_3831_; size_t v___x_3832_; uint8_t v___x_3833_; 
v___x_3829_ = lean_sarray_size(v_b_3792_);
v___x_3830_ = ((size_t)7ULL);
v___x_3831_ = lean_usize_land(v___x_3829_, v___x_3830_);
v___x_3832_ = ((size_t)1ULL);
v___x_3833_ = lean_usize_dec_eq(v___x_3831_, v___x_3832_);
v___y_3807_ = v_mag_3827_;
v___y_3808_ = v_isNeg_3826_;
v_isNeg_3809_ = v___x_3833_;
v_mag_3810_ = v_b_3792_;
goto v___jp_3806_;
}
else
{
size_t v___x_3834_; uint32_t v_v_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; uint8_t v___x_3838_; 
v___x_3834_ = lean_unbox(v_b_3792_);
lean_dec(v_b_3792_);
v_v_3835_ = lean_usize_to_uint32(v___x_3834_);
v___x_3836_ = l_System_Platform_numBits;
v___x_3837_ = lean_unsigned_to_nat(64u);
v___x_3838_ = lean_nat_dec_eq(v___x_3836_, v___x_3837_);
if (v___x_3838_ == 0)
{
uint32_t v___x_3839_; uint32_t v___x_3840_; uint32_t v___x_3841_; uint8_t v___x_3842_; 
v___x_3839_ = 1073741824;
v___x_3840_ = lean_uint32_land(v_v_3835_, v___x_3839_);
v___x_3841_ = 0;
v___x_3842_ = lean_uint32_dec_eq(v___x_3840_, v___x_3841_);
if (v___x_3842_ == 0)
{
uint32_t v___x_3843_; uint32_t v___x_3844_; 
v___x_3843_ = 2147483648;
v___x_3844_ = lean_uint32_lor(v_v_3835_, v___x_3843_);
v___y_3813_ = v___x_3828_;
v___y_3814_ = v_mag_3827_;
v___y_3815_ = v_isNeg_3826_;
v___y_3816_ = v___x_3844_;
goto v___jp_3812_;
}
else
{
v___y_3813_ = v___x_3828_;
v___y_3814_ = v_mag_3827_;
v___y_3815_ = v_isNeg_3826_;
v___y_3816_ = v_v_3835_;
goto v___jp_3812_;
}
}
else
{
v___y_3813_ = v___x_3828_;
v___y_3814_ = v_mag_3827_;
v___y_3815_ = v_isNeg_3826_;
v___y_3816_ = v_v_3835_;
goto v___jp_3812_;
}
}
}
v___jp_3846_:
{
uint64_t v___x_3848_; lean_object* v___x_3849_; uint64_t v___x_3850_; uint8_t v___x_3851_; 
v___x_3848_ = lean_int32_to_int64(v___y_3847_);
v___x_3849_ = lean_unsigned_to_nat(0u);
v___x_3850_ = lean_int64_of_nat(v___x_3849_);
v___x_3851_ = lean_int64_dec_lt(v___x_3848_, v___x_3850_);
if (v___x_3851_ == 0)
{
lean_object* v___x_3852_; 
v___x_3852_ = l_Lean_Runtime_Big_ofUInt64(v___x_3848_);
v_isNeg_3826_ = v___x_3851_;
v_mag_3827_ = v___x_3852_;
goto v___jp_3825_;
}
else
{
uint64_t v___x_3853_; uint64_t v___x_3854_; lean_object* v___x_3855_; 
v___x_3853_ = 0ULL;
v___x_3854_ = lean_uint64_sub(v___x_3853_, v___x_3848_);
v___x_3855_ = l_Lean_Runtime_Big_ofUInt64(v___x_3854_);
v_isNeg_3826_ = v___x_3845_;
v_mag_3827_ = v___x_3855_;
goto v___jp_3825_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object* v_a_3872_, lean_object* v_b_3873_){
_start:
{
lean_object* v___y_3875_; uint8_t v___y_3876_; lean_object* v___y_3880_; lean_object* v___y_3883_; uint8_t v___y_3886_; lean_object* v___y_3887_; lean_object* v_mag_3888_; uint8_t v___y_3891_; lean_object* v___y_3892_; uint8_t v_isNeg_3893_; lean_object* v_mag_3894_; uint8_t v___y_3897_; uint8_t v___y_3898_; lean_object* v___y_3899_; uint32_t v___y_3900_; uint8_t v_isNeg_3910_; lean_object* v_mag_3911_; uint8_t v___x_3929_; uint32_t v___y_3931_; 
v___x_3929_ = lean_is_scalar(v_a_3872_);
if (v___x_3929_ == 0)
{
size_t v___x_3940_; size_t v___x_3941_; size_t v___x_3942_; size_t v___x_3943_; uint8_t v___x_3944_; 
v___x_3940_ = lean_sarray_size(v_a_3872_);
v___x_3941_ = ((size_t)7ULL);
v___x_3942_ = lean_usize_land(v___x_3940_, v___x_3941_);
v___x_3943_ = ((size_t)1ULL);
v___x_3944_ = lean_usize_dec_eq(v___x_3942_, v___x_3943_);
v_isNeg_3910_ = v___x_3944_;
v_mag_3911_ = v_a_3872_;
goto v___jp_3909_;
}
else
{
size_t v___x_3945_; uint32_t v_v_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; uint8_t v___x_3949_; 
v___x_3945_ = lean_unbox(v_a_3872_);
lean_dec(v_a_3872_);
v_v_3946_ = lean_usize_to_uint32(v___x_3945_);
v___x_3947_ = l_System_Platform_numBits;
v___x_3948_ = lean_unsigned_to_nat(64u);
v___x_3949_ = lean_nat_dec_eq(v___x_3947_, v___x_3948_);
if (v___x_3949_ == 0)
{
uint32_t v___x_3950_; uint32_t v___x_3951_; uint32_t v___x_3952_; uint8_t v___x_3953_; 
v___x_3950_ = 1073741824;
v___x_3951_ = lean_uint32_land(v_v_3946_, v___x_3950_);
v___x_3952_ = 0;
v___x_3953_ = lean_uint32_dec_eq(v___x_3951_, v___x_3952_);
if (v___x_3953_ == 0)
{
uint32_t v___x_3954_; uint32_t v___x_3955_; 
v___x_3954_ = 2147483648;
v___x_3955_ = lean_uint32_lor(v_v_3946_, v___x_3954_);
v___y_3931_ = v___x_3955_;
goto v___jp_3930_;
}
else
{
v___y_3931_ = v_v_3946_;
goto v___jp_3930_;
}
}
else
{
v___y_3931_ = v_v_3946_;
goto v___jp_3930_;
}
}
v___jp_3874_:
{
lean_object* v_fst_3877_; lean_object* v___x_3878_; 
v_fst_3877_ = lean_ctor_get(v___y_3875_, 0);
lean_inc(v_fst_3877_);
lean_dec_ref(v___y_3875_);
v___x_3878_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3876_, v_fst_3877_);
return v___x_3878_;
}
v___jp_3879_:
{
uint8_t v___x_3881_; 
v___x_3881_ = 1;
v___y_3875_ = v___y_3880_;
v___y_3876_ = v___x_3881_;
goto v___jp_3874_;
}
v___jp_3882_:
{
uint8_t v___x_3884_; 
v___x_3884_ = 0;
v___y_3875_ = v___y_3883_;
v___y_3876_ = v___x_3884_;
goto v___jp_3874_;
}
v___jp_3885_:
{
lean_object* v___x_3889_; 
v___x_3889_ = l_Lean_Runtime_Big_divMod(v___y_3887_, v_mag_3888_);
if (v___y_3886_ == 0)
{
v___y_3883_ = v___x_3889_;
goto v___jp_3882_;
}
else
{
v___y_3880_ = v___x_3889_;
goto v___jp_3879_;
}
}
v___jp_3890_:
{
if (v_isNeg_3893_ == 0)
{
v___y_3886_ = v___y_3891_;
v___y_3887_ = v___y_3892_;
v_mag_3888_ = v_mag_3894_;
goto v___jp_3885_;
}
else
{
lean_object* v___x_3895_; 
v___x_3895_ = l_Lean_Runtime_Big_divMod(v___y_3892_, v_mag_3894_);
if (v___y_3891_ == 0)
{
v___y_3880_ = v___x_3895_;
goto v___jp_3879_;
}
else
{
v___y_3883_ = v___x_3895_;
goto v___jp_3882_;
}
}
}
v___jp_3896_:
{
uint64_t v___x_3901_; lean_object* v___x_3902_; uint64_t v___x_3903_; uint8_t v___x_3904_; 
v___x_3901_ = lean_int32_to_int64(v___y_3900_);
v___x_3902_ = lean_unsigned_to_nat(0u);
v___x_3903_ = lean_int64_of_nat(v___x_3902_);
v___x_3904_ = lean_int64_dec_lt(v___x_3901_, v___x_3903_);
if (v___x_3904_ == 0)
{
lean_object* v___x_3905_; 
v___x_3905_ = l_Lean_Runtime_Big_ofUInt64(v___x_3901_);
v___y_3886_ = v___y_3898_;
v___y_3887_ = v___y_3899_;
v_mag_3888_ = v___x_3905_;
goto v___jp_3885_;
}
else
{
uint64_t v___x_3906_; uint64_t v___x_3907_; lean_object* v___x_3908_; 
v___x_3906_ = 0ULL;
v___x_3907_ = lean_uint64_sub(v___x_3906_, v___x_3901_);
v___x_3908_ = l_Lean_Runtime_Big_ofUInt64(v___x_3907_);
v___y_3891_ = v___y_3898_;
v___y_3892_ = v___y_3899_;
v_isNeg_3893_ = v___y_3897_;
v_mag_3894_ = v___x_3908_;
goto v___jp_3890_;
}
}
v___jp_3909_:
{
uint8_t v___x_3912_; 
v___x_3912_ = lean_is_scalar(v_b_3873_);
if (v___x_3912_ == 0)
{
size_t v___x_3913_; size_t v___x_3914_; size_t v___x_3915_; size_t v___x_3916_; uint8_t v___x_3917_; 
v___x_3913_ = lean_sarray_size(v_b_3873_);
v___x_3914_ = ((size_t)7ULL);
v___x_3915_ = lean_usize_land(v___x_3913_, v___x_3914_);
v___x_3916_ = ((size_t)1ULL);
v___x_3917_ = lean_usize_dec_eq(v___x_3915_, v___x_3916_);
v___y_3891_ = v_isNeg_3910_;
v___y_3892_ = v_mag_3911_;
v_isNeg_3893_ = v___x_3917_;
v_mag_3894_ = v_b_3873_;
goto v___jp_3890_;
}
else
{
size_t v___x_3918_; uint32_t v_v_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; uint8_t v___x_3922_; 
v___x_3918_ = lean_unbox(v_b_3873_);
lean_dec(v_b_3873_);
v_v_3919_ = lean_usize_to_uint32(v___x_3918_);
v___x_3920_ = l_System_Platform_numBits;
v___x_3921_ = lean_unsigned_to_nat(64u);
v___x_3922_ = lean_nat_dec_eq(v___x_3920_, v___x_3921_);
if (v___x_3922_ == 0)
{
uint32_t v___x_3923_; uint32_t v___x_3924_; uint32_t v___x_3925_; uint8_t v___x_3926_; 
v___x_3923_ = 1073741824;
v___x_3924_ = lean_uint32_land(v_v_3919_, v___x_3923_);
v___x_3925_ = 0;
v___x_3926_ = lean_uint32_dec_eq(v___x_3924_, v___x_3925_);
if (v___x_3926_ == 0)
{
uint32_t v___x_3927_; uint32_t v___x_3928_; 
v___x_3927_ = 2147483648;
v___x_3928_ = lean_uint32_lor(v_v_3919_, v___x_3927_);
v___y_3897_ = v___x_3912_;
v___y_3898_ = v_isNeg_3910_;
v___y_3899_ = v_mag_3911_;
v___y_3900_ = v___x_3928_;
goto v___jp_3896_;
}
else
{
v___y_3897_ = v___x_3912_;
v___y_3898_ = v_isNeg_3910_;
v___y_3899_ = v_mag_3911_;
v___y_3900_ = v_v_3919_;
goto v___jp_3896_;
}
}
else
{
v___y_3897_ = v___x_3912_;
v___y_3898_ = v_isNeg_3910_;
v___y_3899_ = v_mag_3911_;
v___y_3900_ = v_v_3919_;
goto v___jp_3896_;
}
}
}
v___jp_3930_:
{
uint64_t v___x_3932_; lean_object* v___x_3933_; uint64_t v___x_3934_; uint8_t v___x_3935_; 
v___x_3932_ = lean_int32_to_int64(v___y_3931_);
v___x_3933_ = lean_unsigned_to_nat(0u);
v___x_3934_ = lean_int64_of_nat(v___x_3933_);
v___x_3935_ = lean_int64_dec_lt(v___x_3932_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_object* v___x_3936_; 
v___x_3936_ = l_Lean_Runtime_Big_ofUInt64(v___x_3932_);
v_isNeg_3910_ = v___x_3935_;
v_mag_3911_ = v___x_3936_;
goto v___jp_3909_;
}
else
{
uint64_t v___x_3937_; uint64_t v___x_3938_; lean_object* v___x_3939_; 
v___x_3937_ = 0ULL;
v___x_3938_ = lean_uint64_sub(v___x_3937_, v___x_3932_);
v___x_3939_ = l_Lean_Runtime_Big_ofUInt64(v___x_3938_);
v_isNeg_3910_ = v___x_3929_;
v_mag_3911_ = v___x_3939_;
goto v___jp_3909_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object* v_a_3956_, lean_object* v_b_3957_){
_start:
{
lean_object* v___x_3958_; 
v___x_3958_ = lean_bignum_int_big_div(v_a_3956_, v_b_3957_);
return v___x_3958_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object* v_a_3959_, lean_object* v_b_3960_){
_start:
{
uint8_t v___y_3962_; lean_object* v___y_3963_; lean_object* v_mag_3964_; uint8_t v___y_3969_; lean_object* v___y_3970_; uint32_t v___y_3971_; uint8_t v_isNeg_3981_; lean_object* v_mag_3982_; uint8_t v___x_3995_; uint32_t v___y_3997_; 
v___x_3995_ = lean_is_scalar(v_a_3959_);
if (v___x_3995_ == 0)
{
size_t v___x_4006_; size_t v___x_4007_; size_t v___x_4008_; size_t v___x_4009_; uint8_t v___x_4010_; 
v___x_4006_ = lean_sarray_size(v_a_3959_);
v___x_4007_ = ((size_t)7ULL);
v___x_4008_ = lean_usize_land(v___x_4006_, v___x_4007_);
v___x_4009_ = ((size_t)1ULL);
v___x_4010_ = lean_usize_dec_eq(v___x_4008_, v___x_4009_);
v_isNeg_3981_ = v___x_4010_;
v_mag_3982_ = v_a_3959_;
goto v___jp_3980_;
}
else
{
size_t v___x_4011_; uint32_t v_v_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; uint8_t v___x_4015_; 
v___x_4011_ = lean_unbox(v_a_3959_);
lean_dec(v_a_3959_);
v_v_4012_ = lean_usize_to_uint32(v___x_4011_);
v___x_4013_ = l_System_Platform_numBits;
v___x_4014_ = lean_unsigned_to_nat(64u);
v___x_4015_ = lean_nat_dec_eq(v___x_4013_, v___x_4014_);
if (v___x_4015_ == 0)
{
uint32_t v___x_4016_; uint32_t v___x_4017_; uint32_t v___x_4018_; uint8_t v___x_4019_; 
v___x_4016_ = 1073741824;
v___x_4017_ = lean_uint32_land(v_v_4012_, v___x_4016_);
v___x_4018_ = 0;
v___x_4019_ = lean_uint32_dec_eq(v___x_4017_, v___x_4018_);
if (v___x_4019_ == 0)
{
uint32_t v___x_4020_; uint32_t v___x_4021_; 
v___x_4020_ = 2147483648;
v___x_4021_ = lean_uint32_lor(v_v_4012_, v___x_4020_);
v___y_3997_ = v___x_4021_;
goto v___jp_3996_;
}
else
{
v___y_3997_ = v_v_4012_;
goto v___jp_3996_;
}
}
else
{
v___y_3997_ = v_v_4012_;
goto v___jp_3996_;
}
}
v___jp_3961_:
{
lean_object* v___x_3965_; lean_object* v_snd_3966_; lean_object* v___x_3967_; 
v___x_3965_ = l_Lean_Runtime_Big_divMod(v___y_3963_, v_mag_3964_);
v_snd_3966_ = lean_ctor_get(v___x_3965_, 1);
lean_inc(v_snd_3966_);
lean_dec_ref(v___x_3965_);
v___x_3967_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3962_, v_snd_3966_);
return v___x_3967_;
}
v___jp_3968_:
{
uint64_t v___x_3972_; lean_object* v___x_3973_; uint64_t v___x_3974_; uint8_t v___x_3975_; 
v___x_3972_ = lean_int32_to_int64(v___y_3971_);
v___x_3973_ = lean_unsigned_to_nat(0u);
v___x_3974_ = lean_int64_of_nat(v___x_3973_);
v___x_3975_ = lean_int64_dec_lt(v___x_3972_, v___x_3974_);
if (v___x_3975_ == 0)
{
lean_object* v___x_3976_; 
v___x_3976_ = l_Lean_Runtime_Big_ofUInt64(v___x_3972_);
v___y_3962_ = v___y_3969_;
v___y_3963_ = v___y_3970_;
v_mag_3964_ = v___x_3976_;
goto v___jp_3961_;
}
else
{
uint64_t v___x_3977_; uint64_t v___x_3978_; lean_object* v___x_3979_; 
v___x_3977_ = 0ULL;
v___x_3978_ = lean_uint64_sub(v___x_3977_, v___x_3972_);
v___x_3979_ = l_Lean_Runtime_Big_ofUInt64(v___x_3978_);
v___y_3962_ = v___y_3969_;
v___y_3963_ = v___y_3970_;
v_mag_3964_ = v___x_3979_;
goto v___jp_3961_;
}
}
v___jp_3980_:
{
uint8_t v___x_3983_; 
v___x_3983_ = lean_is_scalar(v_b_3960_);
if (v___x_3983_ == 0)
{
v___y_3962_ = v_isNeg_3981_;
v___y_3963_ = v_mag_3982_;
v_mag_3964_ = v_b_3960_;
goto v___jp_3961_;
}
else
{
size_t v___x_3984_; uint32_t v_v_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; uint8_t v___x_3988_; 
v___x_3984_ = lean_unbox(v_b_3960_);
lean_dec(v_b_3960_);
v_v_3985_ = lean_usize_to_uint32(v___x_3984_);
v___x_3986_ = l_System_Platform_numBits;
v___x_3987_ = lean_unsigned_to_nat(64u);
v___x_3988_ = lean_nat_dec_eq(v___x_3986_, v___x_3987_);
if (v___x_3988_ == 0)
{
uint32_t v___x_3989_; uint32_t v___x_3990_; uint32_t v___x_3991_; uint8_t v___x_3992_; 
v___x_3989_ = 1073741824;
v___x_3990_ = lean_uint32_land(v_v_3985_, v___x_3989_);
v___x_3991_ = 0;
v___x_3992_ = lean_uint32_dec_eq(v___x_3990_, v___x_3991_);
if (v___x_3992_ == 0)
{
uint32_t v___x_3993_; uint32_t v___x_3994_; 
v___x_3993_ = 2147483648;
v___x_3994_ = lean_uint32_lor(v_v_3985_, v___x_3993_);
v___y_3969_ = v_isNeg_3981_;
v___y_3970_ = v_mag_3982_;
v___y_3971_ = v___x_3994_;
goto v___jp_3968_;
}
else
{
v___y_3969_ = v_isNeg_3981_;
v___y_3970_ = v_mag_3982_;
v___y_3971_ = v_v_3985_;
goto v___jp_3968_;
}
}
else
{
v___y_3969_ = v_isNeg_3981_;
v___y_3970_ = v_mag_3982_;
v___y_3971_ = v_v_3985_;
goto v___jp_3968_;
}
}
}
v___jp_3996_:
{
uint64_t v___x_3998_; lean_object* v___x_3999_; uint64_t v___x_4000_; uint8_t v___x_4001_; 
v___x_3998_ = lean_int32_to_int64(v___y_3997_);
v___x_3999_ = lean_unsigned_to_nat(0u);
v___x_4000_ = lean_int64_of_nat(v___x_3999_);
v___x_4001_ = lean_int64_dec_lt(v___x_3998_, v___x_4000_);
if (v___x_4001_ == 0)
{
lean_object* v___x_4002_; 
v___x_4002_ = l_Lean_Runtime_Big_ofUInt64(v___x_3998_);
v_isNeg_3981_ = v___x_4001_;
v_mag_3982_ = v___x_4002_;
goto v___jp_3980_;
}
else
{
uint64_t v___x_4003_; uint64_t v___x_4004_; lean_object* v___x_4005_; 
v___x_4003_ = 0ULL;
v___x_4004_ = lean_uint64_sub(v___x_4003_, v___x_3998_);
v___x_4005_ = l_Lean_Runtime_Big_ofUInt64(v___x_4004_);
v_isNeg_3981_ = v___x_3995_;
v_mag_3982_ = v___x_4005_;
goto v___jp_3980_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object* v_a_4022_, lean_object* v_b_4023_){
_start:
{
lean_object* v___y_4025_; uint8_t v___y_4026_; lean_object* v___y_4030_; lean_object* v___y_4033_; uint8_t v___y_4034_; uint8_t v___y_4035_; uint8_t v___y_4036_; lean_object* v___y_4038_; uint8_t v___y_4039_; uint8_t v_isNeg_4040_; lean_object* v_mag_4041_; lean_object* v___y_4060_; uint8_t v___y_4061_; uint8_t v___y_4062_; uint32_t v___y_4063_; uint8_t v_isNeg_4073_; lean_object* v_mag_4074_; uint8_t v___x_4092_; uint32_t v___y_4094_; 
v___x_4092_ = lean_is_scalar(v_a_4022_);
if (v___x_4092_ == 0)
{
size_t v___x_4103_; size_t v___x_4104_; size_t v___x_4105_; size_t v___x_4106_; uint8_t v___x_4107_; 
v___x_4103_ = lean_sarray_size(v_a_4022_);
v___x_4104_ = ((size_t)7ULL);
v___x_4105_ = lean_usize_land(v___x_4103_, v___x_4104_);
v___x_4106_ = ((size_t)1ULL);
v___x_4107_ = lean_usize_dec_eq(v___x_4105_, v___x_4106_);
v_isNeg_4073_ = v___x_4107_;
v_mag_4074_ = v_a_4022_;
goto v___jp_4072_;
}
else
{
size_t v___x_4108_; uint32_t v_v_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; uint8_t v___x_4112_; 
v___x_4108_ = lean_unbox(v_a_4022_);
lean_dec(v_a_4022_);
v_v_4109_ = lean_usize_to_uint32(v___x_4108_);
v___x_4110_ = l_System_Platform_numBits;
v___x_4111_ = lean_unsigned_to_nat(64u);
v___x_4112_ = lean_nat_dec_eq(v___x_4110_, v___x_4111_);
if (v___x_4112_ == 0)
{
uint32_t v___x_4113_; uint32_t v___x_4114_; uint32_t v___x_4115_; uint8_t v___x_4116_; 
v___x_4113_ = 1073741824;
v___x_4114_ = lean_uint32_land(v_v_4109_, v___x_4113_);
v___x_4115_ = 0;
v___x_4116_ = lean_uint32_dec_eq(v___x_4114_, v___x_4115_);
if (v___x_4116_ == 0)
{
uint32_t v___x_4117_; uint32_t v___x_4118_; 
v___x_4117_ = 2147483648;
v___x_4118_ = lean_uint32_lor(v_v_4109_, v___x_4117_);
v___y_4094_ = v___x_4118_;
goto v___jp_4093_;
}
else
{
v___y_4094_ = v_v_4109_;
goto v___jp_4093_;
}
}
else
{
v___y_4094_ = v_v_4109_;
goto v___jp_4093_;
}
}
v___jp_4024_:
{
lean_object* v_fst_4027_; lean_object* v___x_4028_; 
v_fst_4027_ = lean_ctor_get(v___y_4025_, 0);
lean_inc(v_fst_4027_);
lean_dec_ref(v___y_4025_);
v___x_4028_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4026_, v_fst_4027_);
return v___x_4028_;
}
v___jp_4029_:
{
uint8_t v___x_4031_; 
v___x_4031_ = 1;
v___y_4025_ = v___y_4030_;
v___y_4026_ = v___x_4031_;
goto v___jp_4024_;
}
v___jp_4032_:
{
if (v___y_4035_ == 0)
{
if (v___y_4034_ == 0)
{
v___y_4025_ = v___y_4033_;
v___y_4026_ = v___y_4036_;
goto v___jp_4024_;
}
else
{
v___y_4030_ = v___y_4033_;
goto v___jp_4029_;
}
}
else
{
if (v___y_4034_ == 0)
{
v___y_4030_ = v___y_4033_;
goto v___jp_4029_;
}
else
{
v___y_4025_ = v___y_4033_;
v___y_4026_ = v___y_4036_;
goto v___jp_4024_;
}
}
}
v___jp_4037_:
{
size_t v___x_4042_; size_t v___x_4043_; size_t v___x_4044_; size_t v___x_4045_; uint8_t v___x_4046_; 
v___x_4042_ = lean_sarray_size(v_mag_4041_);
v___x_4043_ = ((size_t)3ULL);
v___x_4044_ = lean_usize_shift_right(v___x_4042_, v___x_4043_);
v___x_4045_ = ((size_t)0ULL);
v___x_4046_ = lean_usize_dec_eq(v___x_4044_, v___x_4045_);
if (v___x_4046_ == 0)
{
lean_object* v___x_4047_; 
v___x_4047_ = l_Lean_Runtime_Big_divMod(v___y_4038_, v_mag_4041_);
if (v___y_4039_ == 0)
{
v___y_4033_ = v___x_4047_;
v___y_4034_ = v___y_4039_;
v___y_4035_ = v_isNeg_4040_;
v___y_4036_ = v___x_4046_;
goto v___jp_4032_;
}
else
{
lean_object* v_fst_4048_; lean_object* v_snd_4049_; size_t v___x_4050_; size_t v___x_4051_; uint8_t v___x_4052_; 
v_fst_4048_ = lean_ctor_get(v___x_4047_, 0);
v_snd_4049_ = lean_ctor_get(v___x_4047_, 1);
v___x_4050_ = lean_sarray_size(v_snd_4049_);
v___x_4051_ = lean_usize_shift_right(v___x_4050_, v___x_4043_);
v___x_4052_ = lean_usize_dec_eq(v___x_4051_, v___x_4045_);
if (v___x_4052_ == 0)
{
uint64_t v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; 
lean_inc(v_fst_4048_);
lean_dec_ref(v___x_4047_);
v___x_4053_ = 1ULL;
v___x_4054_ = l_Lean_Runtime_Big_ofUInt64(v___x_4053_);
v___x_4055_ = l_Lean_Runtime_Big_add(v_fst_4048_, v___x_4054_);
lean_dec_ref(v___x_4054_);
lean_dec(v_fst_4048_);
if (v_isNeg_4040_ == 0)
{
lean_object* v___x_4056_; 
v___x_4056_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4039_, v___x_4055_);
return v___x_4056_;
}
else
{
lean_object* v___x_4057_; 
v___x_4057_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4046_, v___x_4055_);
return v___x_4057_;
}
}
else
{
v___y_4033_ = v___x_4047_;
v___y_4034_ = v___y_4039_;
v___y_4035_ = v_isNeg_4040_;
v___y_4036_ = v___x_4046_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4058_; 
lean_dec_ref(v___y_4038_);
v___x_4058_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v_isNeg_4040_, v_mag_4041_);
return v___x_4058_;
}
}
v___jp_4059_:
{
uint64_t v___x_4064_; lean_object* v___x_4065_; uint64_t v___x_4066_; uint8_t v___x_4067_; 
v___x_4064_ = lean_int32_to_int64(v___y_4063_);
v___x_4065_ = lean_unsigned_to_nat(0u);
v___x_4066_ = lean_int64_of_nat(v___x_4065_);
v___x_4067_ = lean_int64_dec_lt(v___x_4064_, v___x_4066_);
if (v___x_4067_ == 0)
{
lean_object* v___x_4068_; 
v___x_4068_ = l_Lean_Runtime_Big_ofUInt64(v___x_4064_);
v___y_4038_ = v___y_4060_;
v___y_4039_ = v___y_4062_;
v_isNeg_4040_ = v___x_4067_;
v_mag_4041_ = v___x_4068_;
goto v___jp_4037_;
}
else
{
uint64_t v___x_4069_; uint64_t v___x_4070_; lean_object* v___x_4071_; 
v___x_4069_ = 0ULL;
v___x_4070_ = lean_uint64_sub(v___x_4069_, v___x_4064_);
v___x_4071_ = l_Lean_Runtime_Big_ofUInt64(v___x_4070_);
v___y_4038_ = v___y_4060_;
v___y_4039_ = v___y_4062_;
v_isNeg_4040_ = v___y_4061_;
v_mag_4041_ = v___x_4071_;
goto v___jp_4037_;
}
}
v___jp_4072_:
{
uint8_t v___x_4075_; 
v___x_4075_ = lean_is_scalar(v_b_4023_);
if (v___x_4075_ == 0)
{
size_t v___x_4076_; size_t v___x_4077_; size_t v___x_4078_; size_t v___x_4079_; uint8_t v___x_4080_; 
v___x_4076_ = lean_sarray_size(v_b_4023_);
v___x_4077_ = ((size_t)7ULL);
v___x_4078_ = lean_usize_land(v___x_4076_, v___x_4077_);
v___x_4079_ = ((size_t)1ULL);
v___x_4080_ = lean_usize_dec_eq(v___x_4078_, v___x_4079_);
v___y_4038_ = v_mag_4074_;
v___y_4039_ = v_isNeg_4073_;
v_isNeg_4040_ = v___x_4080_;
v_mag_4041_ = v_b_4023_;
goto v___jp_4037_;
}
else
{
size_t v___x_4081_; uint32_t v_v_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; uint8_t v___x_4085_; 
v___x_4081_ = lean_unbox(v_b_4023_);
lean_dec(v_b_4023_);
v_v_4082_ = lean_usize_to_uint32(v___x_4081_);
v___x_4083_ = l_System_Platform_numBits;
v___x_4084_ = lean_unsigned_to_nat(64u);
v___x_4085_ = lean_nat_dec_eq(v___x_4083_, v___x_4084_);
if (v___x_4085_ == 0)
{
uint32_t v___x_4086_; uint32_t v___x_4087_; uint32_t v___x_4088_; uint8_t v___x_4089_; 
v___x_4086_ = 1073741824;
v___x_4087_ = lean_uint32_land(v_v_4082_, v___x_4086_);
v___x_4088_ = 0;
v___x_4089_ = lean_uint32_dec_eq(v___x_4087_, v___x_4088_);
if (v___x_4089_ == 0)
{
uint32_t v___x_4090_; uint32_t v___x_4091_; 
v___x_4090_ = 2147483648;
v___x_4091_ = lean_uint32_lor(v_v_4082_, v___x_4090_);
v___y_4060_ = v_mag_4074_;
v___y_4061_ = v___x_4075_;
v___y_4062_ = v_isNeg_4073_;
v___y_4063_ = v___x_4091_;
goto v___jp_4059_;
}
else
{
v___y_4060_ = v_mag_4074_;
v___y_4061_ = v___x_4075_;
v___y_4062_ = v_isNeg_4073_;
v___y_4063_ = v_v_4082_;
goto v___jp_4059_;
}
}
else
{
v___y_4060_ = v_mag_4074_;
v___y_4061_ = v___x_4075_;
v___y_4062_ = v_isNeg_4073_;
v___y_4063_ = v_v_4082_;
goto v___jp_4059_;
}
}
}
v___jp_4093_:
{
uint64_t v___x_4095_; lean_object* v___x_4096_; uint64_t v___x_4097_; uint8_t v___x_4098_; 
v___x_4095_ = lean_int32_to_int64(v___y_4094_);
v___x_4096_ = lean_unsigned_to_nat(0u);
v___x_4097_ = lean_int64_of_nat(v___x_4096_);
v___x_4098_ = lean_int64_dec_lt(v___x_4095_, v___x_4097_);
if (v___x_4098_ == 0)
{
lean_object* v___x_4099_; 
v___x_4099_ = l_Lean_Runtime_Big_ofUInt64(v___x_4095_);
v_isNeg_4073_ = v___x_4098_;
v_mag_4074_ = v___x_4099_;
goto v___jp_4072_;
}
else
{
uint64_t v___x_4100_; uint64_t v___x_4101_; lean_object* v___x_4102_; 
v___x_4100_ = 0ULL;
v___x_4101_ = lean_uint64_sub(v___x_4100_, v___x_4095_);
v___x_4102_ = l_Lean_Runtime_Big_ofUInt64(v___x_4101_);
v_isNeg_4073_ = v___x_4092_;
v_mag_4074_ = v___x_4102_;
goto v___jp_4072_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object* v_a_4119_, lean_object* v_b_4120_){
_start:
{
lean_object* v___y_4122_; uint8_t v___y_4123_; lean_object* v_mag_4124_; lean_object* v___y_4142_; uint8_t v___y_4143_; uint32_t v___y_4144_; uint8_t v_isNeg_4154_; lean_object* v_mag_4155_; uint8_t v___x_4168_; uint32_t v___y_4170_; 
v___x_4168_ = lean_is_scalar(v_a_4119_);
if (v___x_4168_ == 0)
{
size_t v___x_4179_; size_t v___x_4180_; size_t v___x_4181_; size_t v___x_4182_; uint8_t v___x_4183_; 
v___x_4179_ = lean_sarray_size(v_a_4119_);
v___x_4180_ = ((size_t)7ULL);
v___x_4181_ = lean_usize_land(v___x_4179_, v___x_4180_);
v___x_4182_ = ((size_t)1ULL);
v___x_4183_ = lean_usize_dec_eq(v___x_4181_, v___x_4182_);
v_isNeg_4154_ = v___x_4183_;
v_mag_4155_ = v_a_4119_;
goto v___jp_4153_;
}
else
{
size_t v___x_4184_; uint32_t v_v_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; uint8_t v___x_4188_; 
v___x_4184_ = lean_unbox(v_a_4119_);
lean_dec(v_a_4119_);
v_v_4185_ = lean_usize_to_uint32(v___x_4184_);
v___x_4186_ = l_System_Platform_numBits;
v___x_4187_ = lean_unsigned_to_nat(64u);
v___x_4188_ = lean_nat_dec_eq(v___x_4186_, v___x_4187_);
if (v___x_4188_ == 0)
{
uint32_t v___x_4189_; uint32_t v___x_4190_; uint32_t v___x_4191_; uint8_t v___x_4192_; 
v___x_4189_ = 1073741824;
v___x_4190_ = lean_uint32_land(v_v_4185_, v___x_4189_);
v___x_4191_ = 0;
v___x_4192_ = lean_uint32_dec_eq(v___x_4190_, v___x_4191_);
if (v___x_4192_ == 0)
{
uint32_t v___x_4193_; uint32_t v___x_4194_; 
v___x_4193_ = 2147483648;
v___x_4194_ = lean_uint32_lor(v_v_4185_, v___x_4193_);
v___y_4170_ = v___x_4194_;
goto v___jp_4169_;
}
else
{
v___y_4170_ = v_v_4185_;
goto v___jp_4169_;
}
}
else
{
v___y_4170_ = v_v_4185_;
goto v___jp_4169_;
}
}
v___jp_4121_:
{
size_t v___x_4125_; size_t v___x_4126_; size_t v___x_4127_; size_t v___x_4128_; uint8_t v___x_4129_; 
v___x_4125_ = lean_sarray_size(v_mag_4124_);
v___x_4126_ = ((size_t)3ULL);
v___x_4127_ = lean_usize_shift_right(v___x_4125_, v___x_4126_);
v___x_4128_ = ((size_t)0ULL);
v___x_4129_ = lean_usize_dec_eq(v___x_4127_, v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; 
lean_inc_ref(v_mag_4124_);
v___x_4130_ = l_Lean_Runtime_Big_divMod(v___y_4122_, v_mag_4124_);
if (v___y_4123_ == 0)
{
lean_object* v_snd_4131_; lean_object* v___x_4132_; 
lean_dec_ref(v_mag_4124_);
v_snd_4131_ = lean_ctor_get(v___x_4130_, 1);
lean_inc(v_snd_4131_);
lean_dec_ref(v___x_4130_);
v___x_4132_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4129_, v_snd_4131_);
return v___x_4132_;
}
else
{
lean_object* v_snd_4133_; size_t v___x_4134_; size_t v___x_4135_; uint8_t v___x_4136_; 
v_snd_4133_ = lean_ctor_get(v___x_4130_, 1);
lean_inc(v_snd_4133_);
lean_dec_ref(v___x_4130_);
v___x_4134_ = lean_sarray_size(v_snd_4133_);
v___x_4135_ = lean_usize_shift_right(v___x_4134_, v___x_4126_);
v___x_4136_ = lean_usize_dec_eq(v___x_4135_, v___x_4128_);
if (v___x_4136_ == 0)
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
v___x_4137_ = l_Lean_Runtime_Big_sub(v_mag_4124_, v_snd_4133_);
lean_dec(v_snd_4133_);
lean_dec_ref(v_mag_4124_);
v___x_4138_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4129_, v___x_4137_);
return v___x_4138_;
}
else
{
lean_object* v___x_4139_; 
lean_dec_ref(v_mag_4124_);
v___x_4139_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4129_, v_snd_4133_);
return v___x_4139_;
}
}
}
else
{
lean_object* v___x_4140_; 
lean_dec_ref(v_mag_4124_);
v___x_4140_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4123_, v___y_4122_);
return v___x_4140_;
}
}
v___jp_4141_:
{
uint64_t v___x_4145_; lean_object* v___x_4146_; uint64_t v___x_4147_; uint8_t v___x_4148_; 
v___x_4145_ = lean_int32_to_int64(v___y_4144_);
v___x_4146_ = lean_unsigned_to_nat(0u);
v___x_4147_ = lean_int64_of_nat(v___x_4146_);
v___x_4148_ = lean_int64_dec_lt(v___x_4145_, v___x_4147_);
if (v___x_4148_ == 0)
{
lean_object* v___x_4149_; 
v___x_4149_ = l_Lean_Runtime_Big_ofUInt64(v___x_4145_);
v___y_4122_ = v___y_4142_;
v___y_4123_ = v___y_4143_;
v_mag_4124_ = v___x_4149_;
goto v___jp_4121_;
}
else
{
uint64_t v___x_4150_; uint64_t v___x_4151_; lean_object* v___x_4152_; 
v___x_4150_ = 0ULL;
v___x_4151_ = lean_uint64_sub(v___x_4150_, v___x_4145_);
v___x_4152_ = l_Lean_Runtime_Big_ofUInt64(v___x_4151_);
v___y_4122_ = v___y_4142_;
v___y_4123_ = v___y_4143_;
v_mag_4124_ = v___x_4152_;
goto v___jp_4121_;
}
}
v___jp_4153_:
{
uint8_t v___x_4156_; 
v___x_4156_ = lean_is_scalar(v_b_4120_);
if (v___x_4156_ == 0)
{
v___y_4122_ = v_mag_4155_;
v___y_4123_ = v_isNeg_4154_;
v_mag_4124_ = v_b_4120_;
goto v___jp_4121_;
}
else
{
size_t v___x_4157_; uint32_t v_v_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; uint8_t v___x_4161_; 
v___x_4157_ = lean_unbox(v_b_4120_);
lean_dec(v_b_4120_);
v_v_4158_ = lean_usize_to_uint32(v___x_4157_);
v___x_4159_ = l_System_Platform_numBits;
v___x_4160_ = lean_unsigned_to_nat(64u);
v___x_4161_ = lean_nat_dec_eq(v___x_4159_, v___x_4160_);
if (v___x_4161_ == 0)
{
uint32_t v___x_4162_; uint32_t v___x_4163_; uint32_t v___x_4164_; uint8_t v___x_4165_; 
v___x_4162_ = 1073741824;
v___x_4163_ = lean_uint32_land(v_v_4158_, v___x_4162_);
v___x_4164_ = 0;
v___x_4165_ = lean_uint32_dec_eq(v___x_4163_, v___x_4164_);
if (v___x_4165_ == 0)
{
uint32_t v___x_4166_; uint32_t v___x_4167_; 
v___x_4166_ = 2147483648;
v___x_4167_ = lean_uint32_lor(v_v_4158_, v___x_4166_);
v___y_4142_ = v_mag_4155_;
v___y_4143_ = v_isNeg_4154_;
v___y_4144_ = v___x_4167_;
goto v___jp_4141_;
}
else
{
v___y_4142_ = v_mag_4155_;
v___y_4143_ = v_isNeg_4154_;
v___y_4144_ = v_v_4158_;
goto v___jp_4141_;
}
}
else
{
v___y_4142_ = v_mag_4155_;
v___y_4143_ = v_isNeg_4154_;
v___y_4144_ = v_v_4158_;
goto v___jp_4141_;
}
}
}
v___jp_4169_:
{
uint64_t v___x_4171_; lean_object* v___x_4172_; uint64_t v___x_4173_; uint8_t v___x_4174_; 
v___x_4171_ = lean_int32_to_int64(v___y_4170_);
v___x_4172_ = lean_unsigned_to_nat(0u);
v___x_4173_ = lean_int64_of_nat(v___x_4172_);
v___x_4174_ = lean_int64_dec_lt(v___x_4171_, v___x_4173_);
if (v___x_4174_ == 0)
{
lean_object* v___x_4175_; 
v___x_4175_ = l_Lean_Runtime_Big_ofUInt64(v___x_4171_);
v_isNeg_4154_ = v___x_4174_;
v_mag_4155_ = v___x_4175_;
goto v___jp_4153_;
}
else
{
uint64_t v___x_4176_; uint64_t v___x_4177_; lean_object* v___x_4178_; 
v___x_4176_ = 0ULL;
v___x_4177_ = lean_uint64_sub(v___x_4176_, v___x_4171_);
v___x_4178_ = l_Lean_Runtime_Big_ofUInt64(v___x_4177_);
v_isNeg_4154_ = v___x_4168_;
v_mag_4155_ = v___x_4178_;
goto v___jp_4153_;
}
}
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object* v_a_4195_, lean_object* v_b_4196_){
_start:
{
uint8_t v___y_4198_; uint8_t v___y_4204_; lean_object* v___y_4208_; lean_object* v___y_4209_; uint8_t v___y_4210_; lean_object* v___y_4221_; uint8_t v___y_4222_; lean_object* v_mag_4223_; lean_object* v___y_4226_; uint8_t v___y_4227_; uint8_t v_isNeg_4228_; lean_object* v_mag_4229_; lean_object* v___y_4232_; uint8_t v___y_4233_; uint8_t v___y_4234_; uint32_t v___y_4235_; uint8_t v_isNeg_4245_; lean_object* v_mag_4246_; uint8_t v___x_4264_; uint32_t v___y_4266_; 
v___x_4264_ = lean_is_scalar(v_a_4195_);
if (v___x_4264_ == 0)
{
size_t v___x_4275_; size_t v___x_4276_; size_t v___x_4277_; size_t v___x_4278_; uint8_t v___x_4279_; 
v___x_4275_ = lean_sarray_size(v_a_4195_);
v___x_4276_ = ((size_t)7ULL);
v___x_4277_ = lean_usize_land(v___x_4275_, v___x_4276_);
v___x_4278_ = ((size_t)1ULL);
v___x_4279_ = lean_usize_dec_eq(v___x_4277_, v___x_4278_);
v_isNeg_4245_ = v___x_4279_;
v_mag_4246_ = v_a_4195_;
goto v___jp_4244_;
}
else
{
size_t v___x_4280_; uint32_t v_v_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; uint8_t v___x_4284_; 
v___x_4280_ = lean_unbox(v_a_4195_);
lean_dec(v_a_4195_);
v_v_4281_ = lean_usize_to_uint32(v___x_4280_);
v___x_4282_ = l_System_Platform_numBits;
v___x_4283_ = lean_unsigned_to_nat(64u);
v___x_4284_ = lean_nat_dec_eq(v___x_4282_, v___x_4283_);
if (v___x_4284_ == 0)
{
uint32_t v___x_4285_; uint32_t v___x_4286_; uint32_t v___x_4287_; uint8_t v___x_4288_; 
v___x_4285_ = 1073741824;
v___x_4286_ = lean_uint32_land(v_v_4281_, v___x_4285_);
v___x_4287_ = 0;
v___x_4288_ = lean_uint32_dec_eq(v___x_4286_, v___x_4287_);
if (v___x_4288_ == 0)
{
uint32_t v___x_4289_; uint32_t v___x_4290_; 
v___x_4289_ = 2147483648;
v___x_4290_ = lean_uint32_lor(v_v_4281_, v___x_4289_);
v___y_4266_ = v___x_4290_;
goto v___jp_4265_;
}
else
{
v___y_4266_ = v_v_4281_;
goto v___jp_4265_;
}
}
else
{
v___y_4266_ = v_v_4281_;
goto v___jp_4265_;
}
}
v___jp_4197_:
{
lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; uint8_t v___x_4202_; 
v___x_4199_ = lean_box(v___y_4198_);
v___x_4200_ = lean_obj_tag_nat(v___x_4199_);
lean_dec(v___x_4199_);
v___x_4201_ = lean_unsigned_to_nat(1u);
v___x_4202_ = lean_nat_dec_eq(v___x_4200_, v___x_4201_);
return v___x_4202_;
}
v___jp_4203_:
{
if (v___y_4204_ == 0)
{
uint8_t v___x_4205_; 
v___x_4205_ = 2;
v___y_4198_ = v___x_4205_;
goto v___jp_4197_;
}
else
{
uint8_t v___x_4206_; 
v___x_4206_ = 0;
v___y_4198_ = v___x_4206_;
goto v___jp_4197_;
}
}
v___jp_4207_:
{
size_t v___x_4211_; size_t v___x_4212_; size_t v___x_4213_; size_t v___x_4214_; uint8_t v___x_4215_; 
v___x_4211_ = lean_sarray_size(v___y_4209_);
lean_dec_ref(v___y_4209_);
v___x_4212_ = ((size_t)3ULL);
v___x_4213_ = lean_usize_shift_right(v___x_4211_, v___x_4212_);
v___x_4214_ = ((size_t)0ULL);
v___x_4215_ = lean_usize_dec_eq(v___x_4213_, v___x_4214_);
if (v___x_4215_ == 0)
{
lean_dec_ref(v___y_4208_);
v___y_4204_ = v___y_4210_;
goto v___jp_4203_;
}
else
{
size_t v___x_4216_; size_t v___x_4217_; uint8_t v___x_4218_; 
v___x_4216_ = lean_sarray_size(v___y_4208_);
lean_dec_ref(v___y_4208_);
v___x_4217_ = lean_usize_shift_right(v___x_4216_, v___x_4212_);
v___x_4218_ = lean_usize_dec_eq(v___x_4217_, v___x_4214_);
if (v___x_4218_ == 0)
{
v___y_4204_ = v___y_4210_;
goto v___jp_4203_;
}
else
{
uint8_t v___x_4219_; 
v___x_4219_ = 1;
v___y_4198_ = v___x_4219_;
goto v___jp_4197_;
}
}
}
v___jp_4220_:
{
if (v___y_4222_ == 0)
{
uint8_t v___x_4224_; 
v___x_4224_ = l_Lean_Runtime_Big_cmp(v___y_4221_, v_mag_4223_);
lean_dec_ref(v_mag_4223_);
lean_dec_ref(v___y_4221_);
v___y_4198_ = v___x_4224_;
goto v___jp_4197_;
}
else
{
v___y_4208_ = v_mag_4223_;
v___y_4209_ = v___y_4221_;
v___y_4210_ = v___y_4222_;
goto v___jp_4207_;
}
}
v___jp_4225_:
{
if (v_isNeg_4228_ == 0)
{
v___y_4221_ = v___y_4226_;
v___y_4222_ = v___y_4227_;
v_mag_4223_ = v_mag_4229_;
goto v___jp_4220_;
}
else
{
if (v___y_4227_ == 0)
{
v___y_4208_ = v_mag_4229_;
v___y_4209_ = v___y_4226_;
v___y_4210_ = v___y_4227_;
goto v___jp_4207_;
}
else
{
uint8_t v___x_4230_; 
v___x_4230_ = l_Lean_Runtime_Big_cmp(v_mag_4229_, v___y_4226_);
lean_dec_ref(v___y_4226_);
lean_dec_ref(v_mag_4229_);
v___y_4198_ = v___x_4230_;
goto v___jp_4197_;
}
}
}
v___jp_4231_:
{
uint64_t v___x_4236_; lean_object* v___x_4237_; uint64_t v___x_4238_; uint8_t v___x_4239_; 
v___x_4236_ = lean_int32_to_int64(v___y_4235_);
v___x_4237_ = lean_unsigned_to_nat(0u);
v___x_4238_ = lean_int64_of_nat(v___x_4237_);
v___x_4239_ = lean_int64_dec_lt(v___x_4236_, v___x_4238_);
if (v___x_4239_ == 0)
{
lean_object* v___x_4240_; 
v___x_4240_ = l_Lean_Runtime_Big_ofUInt64(v___x_4236_);
v___y_4221_ = v___y_4232_;
v___y_4222_ = v___y_4234_;
v_mag_4223_ = v___x_4240_;
goto v___jp_4220_;
}
else
{
uint64_t v___x_4241_; uint64_t v___x_4242_; lean_object* v___x_4243_; 
v___x_4241_ = 0ULL;
v___x_4242_ = lean_uint64_sub(v___x_4241_, v___x_4236_);
v___x_4243_ = l_Lean_Runtime_Big_ofUInt64(v___x_4242_);
v___y_4226_ = v___y_4232_;
v___y_4227_ = v___y_4234_;
v_isNeg_4228_ = v___y_4233_;
v_mag_4229_ = v___x_4243_;
goto v___jp_4225_;
}
}
v___jp_4244_:
{
uint8_t v___x_4247_; 
v___x_4247_ = lean_is_scalar(v_b_4196_);
if (v___x_4247_ == 0)
{
size_t v___x_4248_; size_t v___x_4249_; size_t v___x_4250_; size_t v___x_4251_; uint8_t v___x_4252_; 
v___x_4248_ = lean_sarray_size(v_b_4196_);
v___x_4249_ = ((size_t)7ULL);
v___x_4250_ = lean_usize_land(v___x_4248_, v___x_4249_);
v___x_4251_ = ((size_t)1ULL);
v___x_4252_ = lean_usize_dec_eq(v___x_4250_, v___x_4251_);
v___y_4226_ = v_mag_4246_;
v___y_4227_ = v_isNeg_4245_;
v_isNeg_4228_ = v___x_4252_;
v_mag_4229_ = v_b_4196_;
goto v___jp_4225_;
}
else
{
size_t v___x_4253_; uint32_t v_v_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; uint8_t v___x_4257_; 
v___x_4253_ = lean_unbox(v_b_4196_);
lean_dec(v_b_4196_);
v_v_4254_ = lean_usize_to_uint32(v___x_4253_);
v___x_4255_ = l_System_Platform_numBits;
v___x_4256_ = lean_unsigned_to_nat(64u);
v___x_4257_ = lean_nat_dec_eq(v___x_4255_, v___x_4256_);
if (v___x_4257_ == 0)
{
uint32_t v___x_4258_; uint32_t v___x_4259_; uint32_t v___x_4260_; uint8_t v___x_4261_; 
v___x_4258_ = 1073741824;
v___x_4259_ = lean_uint32_land(v_v_4254_, v___x_4258_);
v___x_4260_ = 0;
v___x_4261_ = lean_uint32_dec_eq(v___x_4259_, v___x_4260_);
if (v___x_4261_ == 0)
{
uint32_t v___x_4262_; uint32_t v___x_4263_; 
v___x_4262_ = 2147483648;
v___x_4263_ = lean_uint32_lor(v_v_4254_, v___x_4262_);
v___y_4232_ = v_mag_4246_;
v___y_4233_ = v___x_4247_;
v___y_4234_ = v_isNeg_4245_;
v___y_4235_ = v___x_4263_;
goto v___jp_4231_;
}
else
{
v___y_4232_ = v_mag_4246_;
v___y_4233_ = v___x_4247_;
v___y_4234_ = v_isNeg_4245_;
v___y_4235_ = v_v_4254_;
goto v___jp_4231_;
}
}
else
{
v___y_4232_ = v_mag_4246_;
v___y_4233_ = v___x_4247_;
v___y_4234_ = v_isNeg_4245_;
v___y_4235_ = v_v_4254_;
goto v___jp_4231_;
}
}
}
v___jp_4265_:
{
uint64_t v___x_4267_; lean_object* v___x_4268_; uint64_t v___x_4269_; uint8_t v___x_4270_; 
v___x_4267_ = lean_int32_to_int64(v___y_4266_);
v___x_4268_ = lean_unsigned_to_nat(0u);
v___x_4269_ = lean_int64_of_nat(v___x_4268_);
v___x_4270_ = lean_int64_dec_lt(v___x_4267_, v___x_4269_);
if (v___x_4270_ == 0)
{
lean_object* v___x_4271_; 
v___x_4271_ = l_Lean_Runtime_Big_ofUInt64(v___x_4267_);
v_isNeg_4245_ = v___x_4270_;
v_mag_4246_ = v___x_4271_;
goto v___jp_4244_;
}
else
{
uint64_t v___x_4272_; uint64_t v___x_4273_; lean_object* v___x_4274_; 
v___x_4272_ = 0ULL;
v___x_4273_ = lean_uint64_sub(v___x_4272_, v___x_4267_);
v___x_4274_ = l_Lean_Runtime_Big_ofUInt64(v___x_4273_);
v_isNeg_4245_ = v___x_4264_;
v_mag_4246_ = v___x_4274_;
goto v___jp_4244_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intEq___boxed(lean_object* v_a_4291_, lean_object* v_b_4292_){
_start:
{
uint8_t v_res_4293_; lean_object* v_r_4294_; 
v_res_4293_ = lean_bignum_int_big_eq(v_a_4291_, v_b_4292_);
v_r_4294_ = lean_box(v_res_4293_);
return v_r_4294_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object* v_a_4295_, lean_object* v_b_4296_){
_start:
{
uint8_t v___y_4298_; uint8_t v___y_4306_; uint8_t v___y_4310_; lean_object* v___y_4311_; lean_object* v___y_4312_; uint8_t v___y_4323_; lean_object* v___y_4324_; lean_object* v_mag_4325_; uint8_t v___y_4328_; lean_object* v___y_4329_; uint8_t v_isNeg_4330_; lean_object* v_mag_4331_; uint8_t v___y_4334_; uint8_t v___y_4335_; lean_object* v___y_4336_; uint32_t v___y_4337_; uint8_t v_isNeg_4347_; lean_object* v_mag_4348_; uint8_t v___x_4366_; uint32_t v___y_4368_; 
v___x_4366_ = lean_is_scalar(v_a_4295_);
if (v___x_4366_ == 0)
{
size_t v___x_4377_; size_t v___x_4378_; size_t v___x_4379_; size_t v___x_4380_; uint8_t v___x_4381_; 
v___x_4377_ = lean_sarray_size(v_a_4295_);
v___x_4378_ = ((size_t)7ULL);
v___x_4379_ = lean_usize_land(v___x_4377_, v___x_4378_);
v___x_4380_ = ((size_t)1ULL);
v___x_4381_ = lean_usize_dec_eq(v___x_4379_, v___x_4380_);
v_isNeg_4347_ = v___x_4381_;
v_mag_4348_ = v_a_4295_;
goto v___jp_4346_;
}
else
{
size_t v___x_4382_; uint32_t v_v_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; uint8_t v___x_4386_; 
v___x_4382_ = lean_unbox(v_a_4295_);
lean_dec(v_a_4295_);
v_v_4383_ = lean_usize_to_uint32(v___x_4382_);
v___x_4384_ = l_System_Platform_numBits;
v___x_4385_ = lean_unsigned_to_nat(64u);
v___x_4386_ = lean_nat_dec_eq(v___x_4384_, v___x_4385_);
if (v___x_4386_ == 0)
{
uint32_t v___x_4387_; uint32_t v___x_4388_; uint32_t v___x_4389_; uint8_t v___x_4390_; 
v___x_4387_ = 1073741824;
v___x_4388_ = lean_uint32_land(v_v_4383_, v___x_4387_);
v___x_4389_ = 0;
v___x_4390_ = lean_uint32_dec_eq(v___x_4388_, v___x_4389_);
if (v___x_4390_ == 0)
{
uint32_t v___x_4391_; uint32_t v___x_4392_; 
v___x_4391_ = 2147483648;
v___x_4392_ = lean_uint32_lor(v_v_4383_, v___x_4391_);
v___y_4368_ = v___x_4392_;
goto v___jp_4367_;
}
else
{
v___y_4368_ = v_v_4383_;
goto v___jp_4367_;
}
}
else
{
v___y_4368_ = v_v_4383_;
goto v___jp_4367_;
}
}
v___jp_4297_:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; uint8_t v___x_4302_; 
v___x_4299_ = lean_box(v___y_4298_);
v___x_4300_ = lean_obj_tag_nat(v___x_4299_);
lean_dec(v___x_4299_);
v___x_4301_ = lean_unsigned_to_nat(2u);
v___x_4302_ = lean_nat_dec_eq(v___x_4300_, v___x_4301_);
if (v___x_4302_ == 0)
{
uint8_t v___x_4303_; 
v___x_4303_ = 1;
return v___x_4303_;
}
else
{
uint8_t v___x_4304_; 
v___x_4304_ = 0;
return v___x_4304_;
}
}
v___jp_4305_:
{
if (v___y_4306_ == 0)
{
uint8_t v___x_4307_; 
v___x_4307_ = 2;
v___y_4298_ = v___x_4307_;
goto v___jp_4297_;
}
else
{
uint8_t v___x_4308_; 
v___x_4308_ = 0;
v___y_4298_ = v___x_4308_;
goto v___jp_4297_;
}
}
v___jp_4309_:
{
size_t v___x_4313_; size_t v___x_4314_; size_t v___x_4315_; size_t v___x_4316_; uint8_t v___x_4317_; 
v___x_4313_ = lean_sarray_size(v___y_4312_);
lean_dec_ref(v___y_4312_);
v___x_4314_ = ((size_t)3ULL);
v___x_4315_ = lean_usize_shift_right(v___x_4313_, v___x_4314_);
v___x_4316_ = ((size_t)0ULL);
v___x_4317_ = lean_usize_dec_eq(v___x_4315_, v___x_4316_);
if (v___x_4317_ == 0)
{
lean_dec_ref(v___y_4311_);
v___y_4306_ = v___y_4310_;
goto v___jp_4305_;
}
else
{
size_t v___x_4318_; size_t v___x_4319_; uint8_t v___x_4320_; 
v___x_4318_ = lean_sarray_size(v___y_4311_);
lean_dec_ref(v___y_4311_);
v___x_4319_ = lean_usize_shift_right(v___x_4318_, v___x_4314_);
v___x_4320_ = lean_usize_dec_eq(v___x_4319_, v___x_4316_);
if (v___x_4320_ == 0)
{
v___y_4306_ = v___y_4310_;
goto v___jp_4305_;
}
else
{
uint8_t v___x_4321_; 
v___x_4321_ = 1;
v___y_4298_ = v___x_4321_;
goto v___jp_4297_;
}
}
}
v___jp_4322_:
{
if (v___y_4323_ == 0)
{
uint8_t v___x_4326_; 
v___x_4326_ = l_Lean_Runtime_Big_cmp(v___y_4324_, v_mag_4325_);
lean_dec_ref(v_mag_4325_);
lean_dec_ref(v___y_4324_);
v___y_4298_ = v___x_4326_;
goto v___jp_4297_;
}
else
{
v___y_4310_ = v___y_4323_;
v___y_4311_ = v_mag_4325_;
v___y_4312_ = v___y_4324_;
goto v___jp_4309_;
}
}
v___jp_4327_:
{
if (v_isNeg_4330_ == 0)
{
v___y_4323_ = v___y_4328_;
v___y_4324_ = v___y_4329_;
v_mag_4325_ = v_mag_4331_;
goto v___jp_4322_;
}
else
{
if (v___y_4328_ == 0)
{
v___y_4310_ = v___y_4328_;
v___y_4311_ = v_mag_4331_;
v___y_4312_ = v___y_4329_;
goto v___jp_4309_;
}
else
{
uint8_t v___x_4332_; 
v___x_4332_ = l_Lean_Runtime_Big_cmp(v_mag_4331_, v___y_4329_);
lean_dec_ref(v___y_4329_);
lean_dec_ref(v_mag_4331_);
v___y_4298_ = v___x_4332_;
goto v___jp_4297_;
}
}
}
v___jp_4333_:
{
uint64_t v___x_4338_; lean_object* v___x_4339_; uint64_t v___x_4340_; uint8_t v___x_4341_; 
v___x_4338_ = lean_int32_to_int64(v___y_4337_);
v___x_4339_ = lean_unsigned_to_nat(0u);
v___x_4340_ = lean_int64_of_nat(v___x_4339_);
v___x_4341_ = lean_int64_dec_lt(v___x_4338_, v___x_4340_);
if (v___x_4341_ == 0)
{
lean_object* v___x_4342_; 
v___x_4342_ = l_Lean_Runtime_Big_ofUInt64(v___x_4338_);
v___y_4323_ = v___y_4335_;
v___y_4324_ = v___y_4336_;
v_mag_4325_ = v___x_4342_;
goto v___jp_4322_;
}
else
{
uint64_t v___x_4343_; uint64_t v___x_4344_; lean_object* v___x_4345_; 
v___x_4343_ = 0ULL;
v___x_4344_ = lean_uint64_sub(v___x_4343_, v___x_4338_);
v___x_4345_ = l_Lean_Runtime_Big_ofUInt64(v___x_4344_);
v___y_4328_ = v___y_4335_;
v___y_4329_ = v___y_4336_;
v_isNeg_4330_ = v___y_4334_;
v_mag_4331_ = v___x_4345_;
goto v___jp_4327_;
}
}
v___jp_4346_:
{
uint8_t v___x_4349_; 
v___x_4349_ = lean_is_scalar(v_b_4296_);
if (v___x_4349_ == 0)
{
size_t v___x_4350_; size_t v___x_4351_; size_t v___x_4352_; size_t v___x_4353_; uint8_t v___x_4354_; 
v___x_4350_ = lean_sarray_size(v_b_4296_);
v___x_4351_ = ((size_t)7ULL);
v___x_4352_ = lean_usize_land(v___x_4350_, v___x_4351_);
v___x_4353_ = ((size_t)1ULL);
v___x_4354_ = lean_usize_dec_eq(v___x_4352_, v___x_4353_);
v___y_4328_ = v_isNeg_4347_;
v___y_4329_ = v_mag_4348_;
v_isNeg_4330_ = v___x_4354_;
v_mag_4331_ = v_b_4296_;
goto v___jp_4327_;
}
else
{
size_t v___x_4355_; uint32_t v_v_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4355_ = lean_unbox(v_b_4296_);
lean_dec(v_b_4296_);
v_v_4356_ = lean_usize_to_uint32(v___x_4355_);
v___x_4357_ = l_System_Platform_numBits;
v___x_4358_ = lean_unsigned_to_nat(64u);
v___x_4359_ = lean_nat_dec_eq(v___x_4357_, v___x_4358_);
if (v___x_4359_ == 0)
{
uint32_t v___x_4360_; uint32_t v___x_4361_; uint32_t v___x_4362_; uint8_t v___x_4363_; 
v___x_4360_ = 1073741824;
v___x_4361_ = lean_uint32_land(v_v_4356_, v___x_4360_);
v___x_4362_ = 0;
v___x_4363_ = lean_uint32_dec_eq(v___x_4361_, v___x_4362_);
if (v___x_4363_ == 0)
{
uint32_t v___x_4364_; uint32_t v___x_4365_; 
v___x_4364_ = 2147483648;
v___x_4365_ = lean_uint32_lor(v_v_4356_, v___x_4364_);
v___y_4334_ = v___x_4349_;
v___y_4335_ = v_isNeg_4347_;
v___y_4336_ = v_mag_4348_;
v___y_4337_ = v___x_4365_;
goto v___jp_4333_;
}
else
{
v___y_4334_ = v___x_4349_;
v___y_4335_ = v_isNeg_4347_;
v___y_4336_ = v_mag_4348_;
v___y_4337_ = v_v_4356_;
goto v___jp_4333_;
}
}
else
{
v___y_4334_ = v___x_4349_;
v___y_4335_ = v_isNeg_4347_;
v___y_4336_ = v_mag_4348_;
v___y_4337_ = v_v_4356_;
goto v___jp_4333_;
}
}
}
v___jp_4367_:
{
uint64_t v___x_4369_; lean_object* v___x_4370_; uint64_t v___x_4371_; uint8_t v___x_4372_; 
v___x_4369_ = lean_int32_to_int64(v___y_4368_);
v___x_4370_ = lean_unsigned_to_nat(0u);
v___x_4371_ = lean_int64_of_nat(v___x_4370_);
v___x_4372_ = lean_int64_dec_lt(v___x_4369_, v___x_4371_);
if (v___x_4372_ == 0)
{
lean_object* v___x_4373_; 
v___x_4373_ = l_Lean_Runtime_Big_ofUInt64(v___x_4369_);
v_isNeg_4347_ = v___x_4372_;
v_mag_4348_ = v___x_4373_;
goto v___jp_4346_;
}
else
{
uint64_t v___x_4374_; uint64_t v___x_4375_; lean_object* v___x_4376_; 
v___x_4374_ = 0ULL;
v___x_4375_ = lean_uint64_sub(v___x_4374_, v___x_4369_);
v___x_4376_ = l_Lean_Runtime_Big_ofUInt64(v___x_4375_);
v_isNeg_4347_ = v___x_4366_;
v_mag_4348_ = v___x_4376_;
goto v___jp_4346_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intLe___boxed(lean_object* v_a_4393_, lean_object* v_b_4394_){
_start:
{
uint8_t v_res_4395_; lean_object* v_r_4396_; 
v_res_4395_ = lean_bignum_int_big_le(v_a_4393_, v_b_4394_);
v_r_4396_ = lean_box(v_res_4395_);
return v_r_4396_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object* v_a_4397_, lean_object* v_b_4398_){
_start:
{
uint8_t v___y_4400_; uint8_t v___y_4406_; lean_object* v___y_4410_; lean_object* v___y_4411_; uint8_t v___y_4412_; lean_object* v___y_4423_; uint8_t v___y_4424_; lean_object* v_mag_4425_; lean_object* v___y_4428_; uint8_t v___y_4429_; uint8_t v_isNeg_4430_; lean_object* v_mag_4431_; lean_object* v___y_4434_; uint8_t v___y_4435_; uint8_t v___y_4436_; uint32_t v___y_4437_; uint8_t v_isNeg_4447_; lean_object* v_mag_4448_; uint8_t v___x_4466_; uint32_t v___y_4468_; 
v___x_4466_ = lean_is_scalar(v_a_4397_);
if (v___x_4466_ == 0)
{
size_t v___x_4477_; size_t v___x_4478_; size_t v___x_4479_; size_t v___x_4480_; uint8_t v___x_4481_; 
v___x_4477_ = lean_sarray_size(v_a_4397_);
v___x_4478_ = ((size_t)7ULL);
v___x_4479_ = lean_usize_land(v___x_4477_, v___x_4478_);
v___x_4480_ = ((size_t)1ULL);
v___x_4481_ = lean_usize_dec_eq(v___x_4479_, v___x_4480_);
v_isNeg_4447_ = v___x_4481_;
v_mag_4448_ = v_a_4397_;
goto v___jp_4446_;
}
else
{
size_t v___x_4482_; uint32_t v_v_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; uint8_t v___x_4486_; 
v___x_4482_ = lean_unbox(v_a_4397_);
lean_dec(v_a_4397_);
v_v_4483_ = lean_usize_to_uint32(v___x_4482_);
v___x_4484_ = l_System_Platform_numBits;
v___x_4485_ = lean_unsigned_to_nat(64u);
v___x_4486_ = lean_nat_dec_eq(v___x_4484_, v___x_4485_);
if (v___x_4486_ == 0)
{
uint32_t v___x_4487_; uint32_t v___x_4488_; uint32_t v___x_4489_; uint8_t v___x_4490_; 
v___x_4487_ = 1073741824;
v___x_4488_ = lean_uint32_land(v_v_4483_, v___x_4487_);
v___x_4489_ = 0;
v___x_4490_ = lean_uint32_dec_eq(v___x_4488_, v___x_4489_);
if (v___x_4490_ == 0)
{
uint32_t v___x_4491_; uint32_t v___x_4492_; 
v___x_4491_ = 2147483648;
v___x_4492_ = lean_uint32_lor(v_v_4483_, v___x_4491_);
v___y_4468_ = v___x_4492_;
goto v___jp_4467_;
}
else
{
v___y_4468_ = v_v_4483_;
goto v___jp_4467_;
}
}
else
{
v___y_4468_ = v_v_4483_;
goto v___jp_4467_;
}
}
v___jp_4399_:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; uint8_t v___x_4404_; 
v___x_4401_ = lean_box(v___y_4400_);
v___x_4402_ = lean_obj_tag_nat(v___x_4401_);
lean_dec(v___x_4401_);
v___x_4403_ = lean_unsigned_to_nat(0u);
v___x_4404_ = lean_nat_dec_eq(v___x_4402_, v___x_4403_);
return v___x_4404_;
}
v___jp_4405_:
{
if (v___y_4406_ == 0)
{
uint8_t v___x_4407_; 
v___x_4407_ = 2;
v___y_4400_ = v___x_4407_;
goto v___jp_4399_;
}
else
{
uint8_t v___x_4408_; 
v___x_4408_ = 0;
v___y_4400_ = v___x_4408_;
goto v___jp_4399_;
}
}
v___jp_4409_:
{
size_t v___x_4413_; size_t v___x_4414_; size_t v___x_4415_; size_t v___x_4416_; uint8_t v___x_4417_; 
v___x_4413_ = lean_sarray_size(v___y_4410_);
lean_dec_ref(v___y_4410_);
v___x_4414_ = ((size_t)3ULL);
v___x_4415_ = lean_usize_shift_right(v___x_4413_, v___x_4414_);
v___x_4416_ = ((size_t)0ULL);
v___x_4417_ = lean_usize_dec_eq(v___x_4415_, v___x_4416_);
if (v___x_4417_ == 0)
{
lean_dec_ref(v___y_4411_);
v___y_4406_ = v___y_4412_;
goto v___jp_4405_;
}
else
{
size_t v___x_4418_; size_t v___x_4419_; uint8_t v___x_4420_; 
v___x_4418_ = lean_sarray_size(v___y_4411_);
lean_dec_ref(v___y_4411_);
v___x_4419_ = lean_usize_shift_right(v___x_4418_, v___x_4414_);
v___x_4420_ = lean_usize_dec_eq(v___x_4419_, v___x_4416_);
if (v___x_4420_ == 0)
{
v___y_4406_ = v___y_4412_;
goto v___jp_4405_;
}
else
{
uint8_t v___x_4421_; 
v___x_4421_ = 1;
v___y_4400_ = v___x_4421_;
goto v___jp_4399_;
}
}
}
v___jp_4422_:
{
if (v___y_4424_ == 0)
{
uint8_t v___x_4426_; 
v___x_4426_ = l_Lean_Runtime_Big_cmp(v___y_4423_, v_mag_4425_);
lean_dec_ref(v_mag_4425_);
lean_dec_ref(v___y_4423_);
v___y_4400_ = v___x_4426_;
goto v___jp_4399_;
}
else
{
v___y_4410_ = v___y_4423_;
v___y_4411_ = v_mag_4425_;
v___y_4412_ = v___y_4424_;
goto v___jp_4409_;
}
}
v___jp_4427_:
{
if (v_isNeg_4430_ == 0)
{
v___y_4423_ = v___y_4428_;
v___y_4424_ = v___y_4429_;
v_mag_4425_ = v_mag_4431_;
goto v___jp_4422_;
}
else
{
if (v___y_4429_ == 0)
{
v___y_4410_ = v___y_4428_;
v___y_4411_ = v_mag_4431_;
v___y_4412_ = v___y_4429_;
goto v___jp_4409_;
}
else
{
uint8_t v___x_4432_; 
v___x_4432_ = l_Lean_Runtime_Big_cmp(v_mag_4431_, v___y_4428_);
lean_dec_ref(v___y_4428_);
lean_dec_ref(v_mag_4431_);
v___y_4400_ = v___x_4432_;
goto v___jp_4399_;
}
}
}
v___jp_4433_:
{
uint64_t v___x_4438_; lean_object* v___x_4439_; uint64_t v___x_4440_; uint8_t v___x_4441_; 
v___x_4438_ = lean_int32_to_int64(v___y_4437_);
v___x_4439_ = lean_unsigned_to_nat(0u);
v___x_4440_ = lean_int64_of_nat(v___x_4439_);
v___x_4441_ = lean_int64_dec_lt(v___x_4438_, v___x_4440_);
if (v___x_4441_ == 0)
{
lean_object* v___x_4442_; 
v___x_4442_ = l_Lean_Runtime_Big_ofUInt64(v___x_4438_);
v___y_4423_ = v___y_4434_;
v___y_4424_ = v___y_4436_;
v_mag_4425_ = v___x_4442_;
goto v___jp_4422_;
}
else
{
uint64_t v___x_4443_; uint64_t v___x_4444_; lean_object* v___x_4445_; 
v___x_4443_ = 0ULL;
v___x_4444_ = lean_uint64_sub(v___x_4443_, v___x_4438_);
v___x_4445_ = l_Lean_Runtime_Big_ofUInt64(v___x_4444_);
v___y_4428_ = v___y_4434_;
v___y_4429_ = v___y_4436_;
v_isNeg_4430_ = v___y_4435_;
v_mag_4431_ = v___x_4445_;
goto v___jp_4427_;
}
}
v___jp_4446_:
{
uint8_t v___x_4449_; 
v___x_4449_ = lean_is_scalar(v_b_4398_);
if (v___x_4449_ == 0)
{
size_t v___x_4450_; size_t v___x_4451_; size_t v___x_4452_; size_t v___x_4453_; uint8_t v___x_4454_; 
v___x_4450_ = lean_sarray_size(v_b_4398_);
v___x_4451_ = ((size_t)7ULL);
v___x_4452_ = lean_usize_land(v___x_4450_, v___x_4451_);
v___x_4453_ = ((size_t)1ULL);
v___x_4454_ = lean_usize_dec_eq(v___x_4452_, v___x_4453_);
v___y_4428_ = v_mag_4448_;
v___y_4429_ = v_isNeg_4447_;
v_isNeg_4430_ = v___x_4454_;
v_mag_4431_ = v_b_4398_;
goto v___jp_4427_;
}
else
{
size_t v___x_4455_; uint32_t v_v_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4455_ = lean_unbox(v_b_4398_);
lean_dec(v_b_4398_);
v_v_4456_ = lean_usize_to_uint32(v___x_4455_);
v___x_4457_ = l_System_Platform_numBits;
v___x_4458_ = lean_unsigned_to_nat(64u);
v___x_4459_ = lean_nat_dec_eq(v___x_4457_, v___x_4458_);
if (v___x_4459_ == 0)
{
uint32_t v___x_4460_; uint32_t v___x_4461_; uint32_t v___x_4462_; uint8_t v___x_4463_; 
v___x_4460_ = 1073741824;
v___x_4461_ = lean_uint32_land(v_v_4456_, v___x_4460_);
v___x_4462_ = 0;
v___x_4463_ = lean_uint32_dec_eq(v___x_4461_, v___x_4462_);
if (v___x_4463_ == 0)
{
uint32_t v___x_4464_; uint32_t v___x_4465_; 
v___x_4464_ = 2147483648;
v___x_4465_ = lean_uint32_lor(v_v_4456_, v___x_4464_);
v___y_4434_ = v_mag_4448_;
v___y_4435_ = v___x_4449_;
v___y_4436_ = v_isNeg_4447_;
v___y_4437_ = v___x_4465_;
goto v___jp_4433_;
}
else
{
v___y_4434_ = v_mag_4448_;
v___y_4435_ = v___x_4449_;
v___y_4436_ = v_isNeg_4447_;
v___y_4437_ = v_v_4456_;
goto v___jp_4433_;
}
}
else
{
v___y_4434_ = v_mag_4448_;
v___y_4435_ = v___x_4449_;
v___y_4436_ = v_isNeg_4447_;
v___y_4437_ = v_v_4456_;
goto v___jp_4433_;
}
}
}
v___jp_4467_:
{
uint64_t v___x_4469_; lean_object* v___x_4470_; uint64_t v___x_4471_; uint8_t v___x_4472_; 
v___x_4469_ = lean_int32_to_int64(v___y_4468_);
v___x_4470_ = lean_unsigned_to_nat(0u);
v___x_4471_ = lean_int64_of_nat(v___x_4470_);
v___x_4472_ = lean_int64_dec_lt(v___x_4469_, v___x_4471_);
if (v___x_4472_ == 0)
{
lean_object* v___x_4473_; 
v___x_4473_ = l_Lean_Runtime_Big_ofUInt64(v___x_4469_);
v_isNeg_4447_ = v___x_4472_;
v_mag_4448_ = v___x_4473_;
goto v___jp_4446_;
}
else
{
uint64_t v___x_4474_; uint64_t v___x_4475_; lean_object* v___x_4476_; 
v___x_4474_ = 0ULL;
v___x_4475_ = lean_uint64_sub(v___x_4474_, v___x_4469_);
v___x_4476_ = l_Lean_Runtime_Big_ofUInt64(v___x_4475_);
v_isNeg_4447_ = v___x_4466_;
v_mag_4448_ = v___x_4476_;
goto v___jp_4446_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intLt___boxed(lean_object* v_a_4493_, lean_object* v_b_4494_){
_start:
{
uint8_t v_res_4495_; lean_object* v_r_4496_; 
v_res_4495_ = lean_bignum_int_big_lt(v_a_4493_, v_b_4494_);
v_r_4496_ = lean_box(v_res_4495_);
return v_r_4496_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object* v_a_4497_){
_start:
{
uint8_t v___x_4498_; uint32_t v___y_4500_; 
v___x_4498_ = lean_is_scalar(v_a_4497_);
if (v___x_4498_ == 0)
{
size_t v___x_4506_; size_t v___x_4507_; size_t v___x_4508_; size_t v___x_4509_; uint8_t v___x_4510_; 
v___x_4506_ = lean_sarray_size(v_a_4497_);
lean_dec(v_a_4497_);
v___x_4507_ = ((size_t)7ULL);
v___x_4508_ = lean_usize_land(v___x_4506_, v___x_4507_);
v___x_4509_ = ((size_t)1ULL);
v___x_4510_ = lean_usize_dec_eq(v___x_4508_, v___x_4509_);
if (v___x_4510_ == 0)
{
uint8_t v___x_4511_; 
v___x_4511_ = 1;
return v___x_4511_;
}
else
{
return v___x_4498_;
}
}
else
{
size_t v___x_4512_; uint32_t v_v_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; uint8_t v___x_4516_; 
v___x_4512_ = lean_unbox(v_a_4497_);
lean_dec(v_a_4497_);
v_v_4513_ = lean_usize_to_uint32(v___x_4512_);
v___x_4514_ = l_System_Platform_numBits;
v___x_4515_ = lean_unsigned_to_nat(64u);
v___x_4516_ = lean_nat_dec_eq(v___x_4514_, v___x_4515_);
if (v___x_4516_ == 0)
{
uint32_t v___x_4517_; uint32_t v___x_4518_; uint32_t v___x_4519_; uint8_t v___x_4520_; 
v___x_4517_ = 1073741824;
v___x_4518_ = lean_uint32_land(v_v_4513_, v___x_4517_);
v___x_4519_ = 0;
v___x_4520_ = lean_uint32_dec_eq(v___x_4518_, v___x_4519_);
if (v___x_4520_ == 0)
{
uint32_t v___x_4521_; uint32_t v___x_4522_; 
v___x_4521_ = 2147483648;
v___x_4522_ = lean_uint32_lor(v_v_4513_, v___x_4521_);
v___y_4500_ = v___x_4522_;
goto v___jp_4499_;
}
else
{
v___y_4500_ = v_v_4513_;
goto v___jp_4499_;
}
}
else
{
v___y_4500_ = v_v_4513_;
goto v___jp_4499_;
}
}
v___jp_4499_:
{
uint64_t v___x_4501_; lean_object* v___x_4502_; uint64_t v___x_4503_; uint8_t v___x_4504_; 
v___x_4501_ = lean_int32_to_int64(v___y_4500_);
v___x_4502_ = lean_unsigned_to_nat(0u);
v___x_4503_ = lean_int64_of_nat(v___x_4502_);
v___x_4504_ = lean_int64_dec_lt(v___x_4501_, v___x_4503_);
if (v___x_4504_ == 0)
{
return v___x_4498_;
}
else
{
uint8_t v___x_4505_; 
v___x_4505_ = 0;
return v___x_4505_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intNonneg___boxed(lean_object* v_a_4523_){
_start:
{
uint8_t v_res_4524_; lean_object* v_r_4525_; 
v_res_4524_ = lean_bignum_int_big_nonneg(v_a_4523_);
v_r_4525_ = lean_box(v_res_4524_);
return v_r_4525_;
}
}
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object* v_a_4526_){
_start:
{
lean_object* v___y_4528_; uint8_t v___x_4531_; 
v___x_4531_ = lean_is_scalar(v_a_4526_);
if (v___x_4531_ == 0)
{
v___y_4528_ = v_a_4526_;
goto v___jp_4527_;
}
else
{
size_t v___x_4532_; uint64_t v___x_4533_; lean_object* v___x_4534_; 
v___x_4532_ = lean_unbox(v_a_4526_);
lean_dec(v_a_4526_);
v___x_4533_ = lean_usize_to_uint64(v___x_4532_);
v___x_4534_ = l_Lean_Runtime_Big_ofUInt64(v___x_4533_);
v___y_4528_ = v___x_4534_;
goto v___jp_4527_;
}
v___jp_4527_:
{
uint64_t v___x_4529_; uint8_t v___x_4530_; 
v___x_4529_ = l_Lean_Runtime_Big_low64(v___y_4528_);
lean_dec_ref(v___y_4528_);
v___x_4530_ = lean_uint64_to_uint8(v___x_4529_);
return v___x_4530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint8OfBigNat___boxed(lean_object* v_a_4535_){
_start:
{
uint8_t v_res_4536_; lean_object* v_r_4537_; 
v_res_4536_ = lean_bignum_uint8_of_big_nat(v_a_4535_);
v_r_4537_ = lean_box(v_res_4536_);
return v_r_4537_;
}
}
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object* v_a_4538_){
_start:
{
lean_object* v___y_4540_; uint8_t v___x_4543_; 
v___x_4543_ = lean_is_scalar(v_a_4538_);
if (v___x_4543_ == 0)
{
v___y_4540_ = v_a_4538_;
goto v___jp_4539_;
}
else
{
size_t v___x_4544_; uint64_t v___x_4545_; lean_object* v___x_4546_; 
v___x_4544_ = lean_unbox(v_a_4538_);
lean_dec(v_a_4538_);
v___x_4545_ = lean_usize_to_uint64(v___x_4544_);
v___x_4546_ = l_Lean_Runtime_Big_ofUInt64(v___x_4545_);
v___y_4540_ = v___x_4546_;
goto v___jp_4539_;
}
v___jp_4539_:
{
uint64_t v___x_4541_; uint16_t v___x_4542_; 
v___x_4541_ = l_Lean_Runtime_Big_low64(v___y_4540_);
lean_dec_ref(v___y_4540_);
v___x_4542_ = lean_uint64_to_uint16(v___x_4541_);
return v___x_4542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint16OfBigNat___boxed(lean_object* v_a_4547_){
_start:
{
uint16_t v_res_4548_; lean_object* v_r_4549_; 
v_res_4548_ = lean_bignum_uint16_of_big_nat(v_a_4547_);
v_r_4549_ = lean_box(v_res_4548_);
return v_r_4549_;
}
}
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object* v_a_4550_){
_start:
{
lean_object* v___y_4552_; uint8_t v___x_4555_; 
v___x_4555_ = lean_is_scalar(v_a_4550_);
if (v___x_4555_ == 0)
{
v___y_4552_ = v_a_4550_;
goto v___jp_4551_;
}
else
{
size_t v___x_4556_; uint64_t v___x_4557_; lean_object* v___x_4558_; 
v___x_4556_ = lean_unbox(v_a_4550_);
lean_dec(v_a_4550_);
v___x_4557_ = lean_usize_to_uint64(v___x_4556_);
v___x_4558_ = l_Lean_Runtime_Big_ofUInt64(v___x_4557_);
v___y_4552_ = v___x_4558_;
goto v___jp_4551_;
}
v___jp_4551_:
{
uint64_t v___x_4553_; uint32_t v___x_4554_; 
v___x_4553_ = l_Lean_Runtime_Big_low64(v___y_4552_);
lean_dec_ref(v___y_4552_);
v___x_4554_ = lean_uint64_to_uint32(v___x_4553_);
return v___x_4554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint32OfBigNat___boxed(lean_object* v_a_4559_){
_start:
{
uint32_t v_res_4560_; lean_object* v_r_4561_; 
v_res_4560_ = lean_bignum_uint32_of_big_nat(v_a_4559_);
v_r_4561_ = lean_box_uint32(v_res_4560_);
return v_r_4561_;
}
}
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object* v_a_4562_){
_start:
{
uint8_t v___x_4563_; 
v___x_4563_ = lean_is_scalar(v_a_4562_);
if (v___x_4563_ == 0)
{
uint64_t v___x_4564_; 
v___x_4564_ = l_Lean_Runtime_Big_low64(v_a_4562_);
lean_dec(v_a_4562_);
return v___x_4564_;
}
else
{
size_t v___x_4565_; uint64_t v___x_4566_; lean_object* v___x_4567_; uint64_t v___x_4568_; 
v___x_4565_ = lean_unbox(v_a_4562_);
lean_dec(v_a_4562_);
v___x_4566_ = lean_usize_to_uint64(v___x_4565_);
v___x_4567_ = l_Lean_Runtime_Big_ofUInt64(v___x_4566_);
v___x_4568_ = l_Lean_Runtime_Big_low64(v___x_4567_);
lean_dec_ref(v___x_4567_);
return v___x_4568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint64OfBigNat___boxed(lean_object* v_a_4569_){
_start:
{
uint64_t v_res_4570_; lean_object* v_r_4571_; 
v_res_4570_ = lean_bignum_uint64_of_big_nat(v_a_4569_);
v_r_4571_ = lean_box_uint64(v_res_4570_);
return v_r_4571_;
}
}
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object* v_a_4572_){
_start:
{
lean_object* v___y_4574_; uint8_t v___x_4577_; 
v___x_4577_ = lean_is_scalar(v_a_4572_);
if (v___x_4577_ == 0)
{
v___y_4574_ = v_a_4572_;
goto v___jp_4573_;
}
else
{
size_t v___x_4578_; uint64_t v___x_4579_; lean_object* v___x_4580_; 
v___x_4578_ = lean_unbox(v_a_4572_);
lean_dec(v_a_4572_);
v___x_4579_ = lean_usize_to_uint64(v___x_4578_);
v___x_4580_ = l_Lean_Runtime_Big_ofUInt64(v___x_4579_);
v___y_4574_ = v___x_4580_;
goto v___jp_4573_;
}
v___jp_4573_:
{
uint64_t v___x_4575_; size_t v___x_4576_; 
v___x_4575_ = l_Lean_Runtime_Big_low64(v___y_4574_);
lean_dec_ref(v___y_4574_);
v___x_4576_ = lean_uint64_to_usize(v___x_4575_);
return v___x_4576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_usizeOfBigNat___boxed(lean_object* v_a_4581_){
_start:
{
size_t v_res_4582_; lean_object* v_r_4583_; 
v_res_4582_ = lean_bignum_usize_of_big_nat(v_a_4581_);
v_r_4583_ = lean_box_usize(v_res_4582_);
return v_r_4583_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object* v_a_4584_){
_start:
{
lean_object* v_mag_4586_; uint32_t v___y_4592_; uint8_t v___x_4603_; 
v___x_4603_ = lean_is_scalar(v_a_4584_);
if (v___x_4603_ == 0)
{
size_t v___x_4604_; size_t v___x_4605_; size_t v___x_4606_; size_t v___x_4607_; uint8_t v___x_4608_; 
v___x_4604_ = lean_sarray_size(v_a_4584_);
v___x_4605_ = ((size_t)7ULL);
v___x_4606_ = lean_usize_land(v___x_4604_, v___x_4605_);
v___x_4607_ = ((size_t)1ULL);
v___x_4608_ = lean_usize_dec_eq(v___x_4606_, v___x_4607_);
if (v___x_4608_ == 0)
{
uint64_t v___x_4609_; uint8_t v___x_4610_; 
v___x_4609_ = l_Lean_Runtime_Big_low64(v_a_4584_);
lean_dec(v_a_4584_);
v___x_4610_ = lean_uint64_to_uint8(v___x_4609_);
return v___x_4610_;
}
else
{
v_mag_4586_ = v_a_4584_;
goto v___jp_4585_;
}
}
else
{
size_t v___x_4611_; uint32_t v_v_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; uint8_t v___x_4615_; 
v___x_4611_ = lean_unbox(v_a_4584_);
lean_dec(v_a_4584_);
v_v_4612_ = lean_usize_to_uint32(v___x_4611_);
v___x_4613_ = l_System_Platform_numBits;
v___x_4614_ = lean_unsigned_to_nat(64u);
v___x_4615_ = lean_nat_dec_eq(v___x_4613_, v___x_4614_);
if (v___x_4615_ == 0)
{
uint32_t v___x_4616_; uint32_t v___x_4617_; uint32_t v___x_4618_; uint8_t v___x_4619_; 
v___x_4616_ = 1073741824;
v___x_4617_ = lean_uint32_land(v_v_4612_, v___x_4616_);
v___x_4618_ = 0;
v___x_4619_ = lean_uint32_dec_eq(v___x_4617_, v___x_4618_);
if (v___x_4619_ == 0)
{
uint32_t v___x_4620_; uint32_t v___x_4621_; 
v___x_4620_ = 2147483648;
v___x_4621_ = lean_uint32_lor(v_v_4612_, v___x_4620_);
v___y_4592_ = v___x_4621_;
goto v___jp_4591_;
}
else
{
v___y_4592_ = v_v_4612_;
goto v___jp_4591_;
}
}
else
{
v___y_4592_ = v_v_4612_;
goto v___jp_4591_;
}
}
v___jp_4585_:
{
uint64_t v___x_4587_; uint64_t v___x_4588_; uint64_t v___x_4589_; uint8_t v___x_4590_; 
v___x_4587_ = 0ULL;
v___x_4588_ = l_Lean_Runtime_Big_low64(v_mag_4586_);
lean_dec_ref(v_mag_4586_);
v___x_4589_ = lean_uint64_sub(v___x_4587_, v___x_4588_);
v___x_4590_ = lean_uint64_to_uint8(v___x_4589_);
return v___x_4590_;
}
v___jp_4591_:
{
uint64_t v___x_4593_; lean_object* v___x_4594_; uint64_t v___x_4595_; uint8_t v___x_4596_; 
v___x_4593_ = lean_int32_to_int64(v___y_4592_);
v___x_4594_ = lean_unsigned_to_nat(0u);
v___x_4595_ = lean_int64_of_nat(v___x_4594_);
v___x_4596_ = lean_int64_dec_lt(v___x_4593_, v___x_4595_);
if (v___x_4596_ == 0)
{
lean_object* v___x_4597_; uint64_t v___x_4598_; uint8_t v___x_4599_; 
v___x_4597_ = l_Lean_Runtime_Big_ofUInt64(v___x_4593_);
v___x_4598_ = l_Lean_Runtime_Big_low64(v___x_4597_);
lean_dec_ref(v___x_4597_);
v___x_4599_ = lean_uint64_to_uint8(v___x_4598_);
return v___x_4599_;
}
else
{
uint64_t v___x_4600_; uint64_t v___x_4601_; lean_object* v___x_4602_; 
v___x_4600_ = 0ULL;
v___x_4601_ = lean_uint64_sub(v___x_4600_, v___x_4593_);
v___x_4602_ = l_Lean_Runtime_Big_ofUInt64(v___x_4601_);
v_mag_4586_ = v___x_4602_;
goto v___jp_4585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int8OfBigInt___boxed(lean_object* v_a_4622_){
_start:
{
uint8_t v_res_4623_; lean_object* v_r_4624_; 
v_res_4623_ = lean_bignum_int8_of_big_int(v_a_4622_);
v_r_4624_ = lean_box(v_res_4623_);
return v_r_4624_;
}
}
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object* v_a_4625_){
_start:
{
lean_object* v_mag_4627_; uint32_t v___y_4633_; uint8_t v___x_4644_; 
v___x_4644_ = lean_is_scalar(v_a_4625_);
if (v___x_4644_ == 0)
{
size_t v___x_4645_; size_t v___x_4646_; size_t v___x_4647_; size_t v___x_4648_; uint8_t v___x_4649_; 
v___x_4645_ = lean_sarray_size(v_a_4625_);
v___x_4646_ = ((size_t)7ULL);
v___x_4647_ = lean_usize_land(v___x_4645_, v___x_4646_);
v___x_4648_ = ((size_t)1ULL);
v___x_4649_ = lean_usize_dec_eq(v___x_4647_, v___x_4648_);
if (v___x_4649_ == 0)
{
uint64_t v___x_4650_; uint16_t v___x_4651_; 
v___x_4650_ = l_Lean_Runtime_Big_low64(v_a_4625_);
lean_dec(v_a_4625_);
v___x_4651_ = lean_uint64_to_uint16(v___x_4650_);
return v___x_4651_;
}
else
{
v_mag_4627_ = v_a_4625_;
goto v___jp_4626_;
}
}
else
{
size_t v___x_4652_; uint32_t v_v_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; uint8_t v___x_4656_; 
v___x_4652_ = lean_unbox(v_a_4625_);
lean_dec(v_a_4625_);
v_v_4653_ = lean_usize_to_uint32(v___x_4652_);
v___x_4654_ = l_System_Platform_numBits;
v___x_4655_ = lean_unsigned_to_nat(64u);
v___x_4656_ = lean_nat_dec_eq(v___x_4654_, v___x_4655_);
if (v___x_4656_ == 0)
{
uint32_t v___x_4657_; uint32_t v___x_4658_; uint32_t v___x_4659_; uint8_t v___x_4660_; 
v___x_4657_ = 1073741824;
v___x_4658_ = lean_uint32_land(v_v_4653_, v___x_4657_);
v___x_4659_ = 0;
v___x_4660_ = lean_uint32_dec_eq(v___x_4658_, v___x_4659_);
if (v___x_4660_ == 0)
{
uint32_t v___x_4661_; uint32_t v___x_4662_; 
v___x_4661_ = 2147483648;
v___x_4662_ = lean_uint32_lor(v_v_4653_, v___x_4661_);
v___y_4633_ = v___x_4662_;
goto v___jp_4632_;
}
else
{
v___y_4633_ = v_v_4653_;
goto v___jp_4632_;
}
}
else
{
v___y_4633_ = v_v_4653_;
goto v___jp_4632_;
}
}
v___jp_4626_:
{
uint64_t v___x_4628_; uint64_t v___x_4629_; uint64_t v___x_4630_; uint16_t v___x_4631_; 
v___x_4628_ = 0ULL;
v___x_4629_ = l_Lean_Runtime_Big_low64(v_mag_4627_);
lean_dec_ref(v_mag_4627_);
v___x_4630_ = lean_uint64_sub(v___x_4628_, v___x_4629_);
v___x_4631_ = lean_uint64_to_uint16(v___x_4630_);
return v___x_4631_;
}
v___jp_4632_:
{
uint64_t v___x_4634_; lean_object* v___x_4635_; uint64_t v___x_4636_; uint8_t v___x_4637_; 
v___x_4634_ = lean_int32_to_int64(v___y_4633_);
v___x_4635_ = lean_unsigned_to_nat(0u);
v___x_4636_ = lean_int64_of_nat(v___x_4635_);
v___x_4637_ = lean_int64_dec_lt(v___x_4634_, v___x_4636_);
if (v___x_4637_ == 0)
{
lean_object* v___x_4638_; uint64_t v___x_4639_; uint16_t v___x_4640_; 
v___x_4638_ = l_Lean_Runtime_Big_ofUInt64(v___x_4634_);
v___x_4639_ = l_Lean_Runtime_Big_low64(v___x_4638_);
lean_dec_ref(v___x_4638_);
v___x_4640_ = lean_uint64_to_uint16(v___x_4639_);
return v___x_4640_;
}
else
{
uint64_t v___x_4641_; uint64_t v___x_4642_; lean_object* v___x_4643_; 
v___x_4641_ = 0ULL;
v___x_4642_ = lean_uint64_sub(v___x_4641_, v___x_4634_);
v___x_4643_ = l_Lean_Runtime_Big_ofUInt64(v___x_4642_);
v_mag_4627_ = v___x_4643_;
goto v___jp_4626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int16OfBigInt___boxed(lean_object* v_a_4663_){
_start:
{
uint16_t v_res_4664_; lean_object* v_r_4665_; 
v_res_4664_ = lean_bignum_int16_of_big_int(v_a_4663_);
v_r_4665_ = lean_box(v_res_4664_);
return v_r_4665_;
}
}
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object* v_a_4666_){
_start:
{
lean_object* v_mag_4668_; uint32_t v___y_4674_; uint8_t v___x_4685_; 
v___x_4685_ = lean_is_scalar(v_a_4666_);
if (v___x_4685_ == 0)
{
size_t v___x_4686_; size_t v___x_4687_; size_t v___x_4688_; size_t v___x_4689_; uint8_t v___x_4690_; 
v___x_4686_ = lean_sarray_size(v_a_4666_);
v___x_4687_ = ((size_t)7ULL);
v___x_4688_ = lean_usize_land(v___x_4686_, v___x_4687_);
v___x_4689_ = ((size_t)1ULL);
v___x_4690_ = lean_usize_dec_eq(v___x_4688_, v___x_4689_);
if (v___x_4690_ == 0)
{
uint64_t v___x_4691_; uint32_t v___x_4692_; 
v___x_4691_ = l_Lean_Runtime_Big_low64(v_a_4666_);
lean_dec(v_a_4666_);
v___x_4692_ = lean_uint64_to_uint32(v___x_4691_);
return v___x_4692_;
}
else
{
v_mag_4668_ = v_a_4666_;
goto v___jp_4667_;
}
}
else
{
size_t v___x_4693_; uint32_t v_v_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; uint8_t v___x_4697_; 
v___x_4693_ = lean_unbox(v_a_4666_);
lean_dec(v_a_4666_);
v_v_4694_ = lean_usize_to_uint32(v___x_4693_);
v___x_4695_ = l_System_Platform_numBits;
v___x_4696_ = lean_unsigned_to_nat(64u);
v___x_4697_ = lean_nat_dec_eq(v___x_4695_, v___x_4696_);
if (v___x_4697_ == 0)
{
uint32_t v___x_4698_; uint32_t v___x_4699_; uint32_t v___x_4700_; uint8_t v___x_4701_; 
v___x_4698_ = 1073741824;
v___x_4699_ = lean_uint32_land(v_v_4694_, v___x_4698_);
v___x_4700_ = 0;
v___x_4701_ = lean_uint32_dec_eq(v___x_4699_, v___x_4700_);
if (v___x_4701_ == 0)
{
uint32_t v___x_4702_; uint32_t v___x_4703_; 
v___x_4702_ = 2147483648;
v___x_4703_ = lean_uint32_lor(v_v_4694_, v___x_4702_);
v___y_4674_ = v___x_4703_;
goto v___jp_4673_;
}
else
{
v___y_4674_ = v_v_4694_;
goto v___jp_4673_;
}
}
else
{
v___y_4674_ = v_v_4694_;
goto v___jp_4673_;
}
}
v___jp_4667_:
{
uint64_t v___x_4669_; uint64_t v___x_4670_; uint64_t v___x_4671_; uint32_t v___x_4672_; 
v___x_4669_ = 0ULL;
v___x_4670_ = l_Lean_Runtime_Big_low64(v_mag_4668_);
lean_dec_ref(v_mag_4668_);
v___x_4671_ = lean_uint64_sub(v___x_4669_, v___x_4670_);
v___x_4672_ = lean_uint64_to_uint32(v___x_4671_);
return v___x_4672_;
}
v___jp_4673_:
{
uint64_t v___x_4675_; lean_object* v___x_4676_; uint64_t v___x_4677_; uint8_t v___x_4678_; 
v___x_4675_ = lean_int32_to_int64(v___y_4674_);
v___x_4676_ = lean_unsigned_to_nat(0u);
v___x_4677_ = lean_int64_of_nat(v___x_4676_);
v___x_4678_ = lean_int64_dec_lt(v___x_4675_, v___x_4677_);
if (v___x_4678_ == 0)
{
lean_object* v___x_4679_; uint64_t v___x_4680_; uint32_t v___x_4681_; 
v___x_4679_ = l_Lean_Runtime_Big_ofUInt64(v___x_4675_);
v___x_4680_ = l_Lean_Runtime_Big_low64(v___x_4679_);
lean_dec_ref(v___x_4679_);
v___x_4681_ = lean_uint64_to_uint32(v___x_4680_);
return v___x_4681_;
}
else
{
uint64_t v___x_4682_; uint64_t v___x_4683_; lean_object* v___x_4684_; 
v___x_4682_ = 0ULL;
v___x_4683_ = lean_uint64_sub(v___x_4682_, v___x_4675_);
v___x_4684_ = l_Lean_Runtime_Big_ofUInt64(v___x_4683_);
v_mag_4668_ = v___x_4684_;
goto v___jp_4667_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int32OfBigInt___boxed(lean_object* v_a_4704_){
_start:
{
uint32_t v_res_4705_; lean_object* v_r_4706_; 
v_res_4705_ = lean_bignum_int32_of_big_int(v_a_4704_);
v_r_4706_ = lean_box_uint32(v_res_4705_);
return v_r_4706_;
}
}
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object* v_a_4707_){
_start:
{
lean_object* v_mag_4709_; uint32_t v___y_4714_; uint8_t v___x_4724_; 
v___x_4724_ = lean_is_scalar(v_a_4707_);
if (v___x_4724_ == 0)
{
size_t v___x_4725_; size_t v___x_4726_; size_t v___x_4727_; size_t v___x_4728_; uint8_t v___x_4729_; 
v___x_4725_ = lean_sarray_size(v_a_4707_);
v___x_4726_ = ((size_t)7ULL);
v___x_4727_ = lean_usize_land(v___x_4725_, v___x_4726_);
v___x_4728_ = ((size_t)1ULL);
v___x_4729_ = lean_usize_dec_eq(v___x_4727_, v___x_4728_);
if (v___x_4729_ == 0)
{
uint64_t v___x_4730_; 
v___x_4730_ = l_Lean_Runtime_Big_low64(v_a_4707_);
lean_dec(v_a_4707_);
return v___x_4730_;
}
else
{
v_mag_4709_ = v_a_4707_;
goto v___jp_4708_;
}
}
else
{
size_t v___x_4731_; uint32_t v_v_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4731_ = lean_unbox(v_a_4707_);
lean_dec(v_a_4707_);
v_v_4732_ = lean_usize_to_uint32(v___x_4731_);
v___x_4733_ = l_System_Platform_numBits;
v___x_4734_ = lean_unsigned_to_nat(64u);
v___x_4735_ = lean_nat_dec_eq(v___x_4733_, v___x_4734_);
if (v___x_4735_ == 0)
{
uint32_t v___x_4736_; uint32_t v___x_4737_; uint32_t v___x_4738_; uint8_t v___x_4739_; 
v___x_4736_ = 1073741824;
v___x_4737_ = lean_uint32_land(v_v_4732_, v___x_4736_);
v___x_4738_ = 0;
v___x_4739_ = lean_uint32_dec_eq(v___x_4737_, v___x_4738_);
if (v___x_4739_ == 0)
{
uint32_t v___x_4740_; uint32_t v___x_4741_; 
v___x_4740_ = 2147483648;
v___x_4741_ = lean_uint32_lor(v_v_4732_, v___x_4740_);
v___y_4714_ = v___x_4741_;
goto v___jp_4713_;
}
else
{
v___y_4714_ = v_v_4732_;
goto v___jp_4713_;
}
}
else
{
v___y_4714_ = v_v_4732_;
goto v___jp_4713_;
}
}
v___jp_4708_:
{
uint64_t v___x_4710_; uint64_t v___x_4711_; uint64_t v___x_4712_; 
v___x_4710_ = 0ULL;
v___x_4711_ = l_Lean_Runtime_Big_low64(v_mag_4709_);
lean_dec_ref(v_mag_4709_);
v___x_4712_ = lean_uint64_sub(v___x_4710_, v___x_4711_);
return v___x_4712_;
}
v___jp_4713_:
{
uint64_t v___x_4715_; lean_object* v___x_4716_; uint64_t v___x_4717_; uint8_t v___x_4718_; 
v___x_4715_ = lean_int32_to_int64(v___y_4714_);
v___x_4716_ = lean_unsigned_to_nat(0u);
v___x_4717_ = lean_int64_of_nat(v___x_4716_);
v___x_4718_ = lean_int64_dec_lt(v___x_4715_, v___x_4717_);
if (v___x_4718_ == 0)
{
lean_object* v___x_4719_; uint64_t v___x_4720_; 
v___x_4719_ = l_Lean_Runtime_Big_ofUInt64(v___x_4715_);
v___x_4720_ = l_Lean_Runtime_Big_low64(v___x_4719_);
lean_dec_ref(v___x_4719_);
return v___x_4720_;
}
else
{
uint64_t v___x_4721_; uint64_t v___x_4722_; lean_object* v___x_4723_; 
v___x_4721_ = 0ULL;
v___x_4722_ = lean_uint64_sub(v___x_4721_, v___x_4715_);
v___x_4723_ = l_Lean_Runtime_Big_ofUInt64(v___x_4722_);
v_mag_4709_ = v___x_4723_;
goto v___jp_4708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int64OfBigInt___boxed(lean_object* v_a_4742_){
_start:
{
uint64_t v_res_4743_; lean_object* v_r_4744_; 
v_res_4743_ = lean_bignum_int64_of_big_int(v_a_4742_);
v_r_4744_ = lean_box_uint64(v_res_4743_);
return v_r_4744_;
}
}
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object* v_a_4745_){
_start:
{
lean_object* v_mag_4747_; uint32_t v___y_4753_; uint8_t v___x_4764_; 
v___x_4764_ = lean_is_scalar(v_a_4745_);
if (v___x_4764_ == 0)
{
size_t v___x_4765_; size_t v___x_4766_; size_t v___x_4767_; size_t v___x_4768_; uint8_t v___x_4769_; 
v___x_4765_ = lean_sarray_size(v_a_4745_);
v___x_4766_ = ((size_t)7ULL);
v___x_4767_ = lean_usize_land(v___x_4765_, v___x_4766_);
v___x_4768_ = ((size_t)1ULL);
v___x_4769_ = lean_usize_dec_eq(v___x_4767_, v___x_4768_);
if (v___x_4769_ == 0)
{
uint64_t v___x_4770_; size_t v___x_4771_; 
v___x_4770_ = l_Lean_Runtime_Big_low64(v_a_4745_);
lean_dec(v_a_4745_);
v___x_4771_ = lean_uint64_to_usize(v___x_4770_);
return v___x_4771_;
}
else
{
v_mag_4747_ = v_a_4745_;
goto v___jp_4746_;
}
}
else
{
size_t v___x_4772_; uint32_t v_v_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4772_ = lean_unbox(v_a_4745_);
lean_dec(v_a_4745_);
v_v_4773_ = lean_usize_to_uint32(v___x_4772_);
v___x_4774_ = l_System_Platform_numBits;
v___x_4775_ = lean_unsigned_to_nat(64u);
v___x_4776_ = lean_nat_dec_eq(v___x_4774_, v___x_4775_);
if (v___x_4776_ == 0)
{
uint32_t v___x_4777_; uint32_t v___x_4778_; uint32_t v___x_4779_; uint8_t v___x_4780_; 
v___x_4777_ = 1073741824;
v___x_4778_ = lean_uint32_land(v_v_4773_, v___x_4777_);
v___x_4779_ = 0;
v___x_4780_ = lean_uint32_dec_eq(v___x_4778_, v___x_4779_);
if (v___x_4780_ == 0)
{
uint32_t v___x_4781_; uint32_t v___x_4782_; 
v___x_4781_ = 2147483648;
v___x_4782_ = lean_uint32_lor(v_v_4773_, v___x_4781_);
v___y_4753_ = v___x_4782_;
goto v___jp_4752_;
}
else
{
v___y_4753_ = v_v_4773_;
goto v___jp_4752_;
}
}
else
{
v___y_4753_ = v_v_4773_;
goto v___jp_4752_;
}
}
v___jp_4746_:
{
uint64_t v___x_4748_; uint64_t v___x_4749_; uint64_t v___x_4750_; size_t v___x_4751_; 
v___x_4748_ = 0ULL;
v___x_4749_ = l_Lean_Runtime_Big_low64(v_mag_4747_);
lean_dec_ref(v_mag_4747_);
v___x_4750_ = lean_uint64_sub(v___x_4748_, v___x_4749_);
v___x_4751_ = lean_uint64_to_usize(v___x_4750_);
return v___x_4751_;
}
v___jp_4752_:
{
uint64_t v___x_4754_; lean_object* v___x_4755_; uint64_t v___x_4756_; uint8_t v___x_4757_; 
v___x_4754_ = lean_int32_to_int64(v___y_4753_);
v___x_4755_ = lean_unsigned_to_nat(0u);
v___x_4756_ = lean_int64_of_nat(v___x_4755_);
v___x_4757_ = lean_int64_dec_lt(v___x_4754_, v___x_4756_);
if (v___x_4757_ == 0)
{
lean_object* v___x_4758_; uint64_t v___x_4759_; size_t v___x_4760_; 
v___x_4758_ = l_Lean_Runtime_Big_ofUInt64(v___x_4754_);
v___x_4759_ = l_Lean_Runtime_Big_low64(v___x_4758_);
lean_dec_ref(v___x_4758_);
v___x_4760_ = lean_uint64_to_usize(v___x_4759_);
return v___x_4760_;
}
else
{
uint64_t v___x_4761_; uint64_t v___x_4762_; lean_object* v___x_4763_; 
v___x_4761_ = 0ULL;
v___x_4762_ = lean_uint64_sub(v___x_4761_, v___x_4754_);
v___x_4763_ = l_Lean_Runtime_Big_ofUInt64(v___x_4762_);
v_mag_4747_ = v___x_4763_;
goto v___jp_4746_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_isizeOfBigInt___boxed(lean_object* v_a_4783_){
_start:
{
size_t v_res_4784_; lean_object* v_r_4785_; 
v_res_4784_ = lean_bignum_isize_of_big_int(v_a_4783_);
v_r_4785_ = lean_box_usize(v_res_4784_);
return v_r_4785_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Big(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_BigRuntime(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Big(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Runtime_maxSmallNat = _init_l_Lean_Runtime_maxSmallNat();
l_Lean_Runtime_smallIntBound = _init_l_Lean_Runtime_smallIntBound();
l_Lean_Runtime_uintMax = _init_l_Lean_Runtime_uintMax();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_BigRuntime(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Big(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_BigRuntime(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Big(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_BigRuntime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_BigRuntime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_BigRuntime(builtin);
}
#ifdef __cplusplus
}
#endif
