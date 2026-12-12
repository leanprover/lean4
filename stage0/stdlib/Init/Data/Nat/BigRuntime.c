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
lean_object* l_Lean_Runtime_Big_divMod(lean_object*, lean_object*);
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
lean_object* l_Lean_Runtime_Big_shiftRight(lean_object*, size_t);
lean_object* l_Lean_Runtime_Big_mul(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_add(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_sub(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_gcd(lean_object*, lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* l_Lean_Runtime_Big_lor(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_toDecimal(lean_object*);
uint64_t lean_uint64_land(uint64_t, uint64_t);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_land(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* lean_nat_big_to_decimal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natToDecimal___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigSizeTToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigInt64ToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_bigIntToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object*);
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_succ(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natSucc___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natAdd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natSub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_natOverflowMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natDiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natDivExact___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natMod___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLand___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_lor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natXor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_shiftl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natShiftLeft___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_big_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natShiftRight___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natPow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_powmod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natPowMod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_gcd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natGcd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_log2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natLog2___boxed(lean_object*);
LEAN_EXPORT size_t lean_nat_size_in_bytes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natSizeInBytes___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_nat_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_natTrailingZeros___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_int_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intTrailingZeros___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object*);
LEAN_EXPORT lean_object* lean_int_big_neg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intNeg___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_int_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intAdd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intSub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intDiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intDivExact___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intMod___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intEDiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_int_big_emod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intEMod___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_int_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_int_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_int_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_int_big_nonneg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_intNonneg___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_uint8_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint8OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint16_t lean_uint16_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint16OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_uint32_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint32OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_uint64_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_uint64OfBigNat___boxed(lean_object*);
LEAN_EXPORT size_t lean_usize_of_big_nat(lean_object*);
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
v___x_1327_ = lean_usize_mul(v___y_1323_, v___x_1326_);
v___x_1328_ = l_Lean_Runtime_Big_shiftLeft(v___x_1325_, v___x_1327_);
lean_dec_ref(v___x_1325_);
v___x_1329_ = lean_sarray_size(v___x_1328_);
v___x_1330_ = lean_usize_shift_right(v___x_1329_, v___y_1322_);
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
v___y_1322_ = v___x_1365_;
v___y_1323_ = v___x_1370_;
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
v___y_1322_ = v___x_1365_;
v___y_1323_ = v___x_1370_;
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
v___x_1403_ = l_Lean_Runtime_Big_powMod(v___y_1400_, v___y_1401_, v___y_1402_);
lean_dec_ref(v___y_1401_);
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
v___y_1400_ = v___y_1420_;
v___y_1401_ = v___y_1421_;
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
v___y_1400_ = v___y_1420_;
v___y_1401_ = v___y_1421_;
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
lean_object* v___y_1629_; uint8_t v___y_1630_; uint8_t v_isNeg_1631_; lean_object* v_mag_1632_; uint8_t v___y_1640_; lean_object* v___y_1641_; uint8_t v___y_1642_; uint32_t v___y_1643_; lean_object* v_isScalarInt_1652_; lean_object* v_unboxInt_1653_; lean_object* v_intToBig_1654_; uint8_t v_isNeg_1656_; lean_object* v_mag_1657_; lean_object* v___x_1681_; uint32_t v___y_1683_; uint8_t v___x_1693_; 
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
v___y_1629_ = v___y_1641_;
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
v___y_1629_ = v___y_1641_;
v___y_1630_ = v___y_1642_;
v_isNeg_1631_ = v___y_1640_;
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
v___y_1640_ = v___x_1678_;
v___y_1641_ = v_mag_1657_;
v___y_1642_ = v_isNeg_1656_;
v___y_1643_ = v___x_1677_;
goto v___jp_1639_;
}
else
{
uint8_t v___x_1679_; 
v___x_1679_ = lean_unbox(v___x_1658_);
v___y_1640_ = v___x_1679_;
v___y_1641_ = v_mag_1657_;
v___y_1642_ = v_isNeg_1656_;
v___y_1643_ = v_v_1668_;
goto v___jp_1639_;
}
}
else
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_unbox(v___x_1658_);
v___y_1640_ = v___x_1680_;
v___y_1641_ = v_mag_1657_;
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
uint8_t v___y_1759_; lean_object* v___y_1763_; uint8_t v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1776_; uint8_t v___y_1777_; lean_object* v_mag_1778_; lean_object* v___y_1781_; uint8_t v___y_1782_; uint8_t v_isNeg_1783_; lean_object* v_mag_1784_; uint8_t v___y_1787_; lean_object* v___y_1788_; uint8_t v___y_1789_; uint32_t v___y_1790_; lean_object* v_isScalarInt_1799_; lean_object* v_unboxInt_1800_; lean_object* v_intToBig_1801_; uint8_t v_isNeg_1803_; lean_object* v_mag_1804_; lean_object* v___x_1828_; uint32_t v___y_1830_; uint8_t v___x_1840_; 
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
lean_dec_ref(v___y_1765_);
v___y_1759_ = v___y_1764_;
goto v___jp_1758_;
}
else
{
size_t v___x_1771_; size_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = lean_sarray_size(v___y_1765_);
lean_dec_ref(v___y_1765_);
v___x_1772_ = lean_usize_shift_right(v___x_1771_, v___x_1767_);
v___x_1773_ = lean_usize_dec_eq(v___x_1772_, v___x_1769_);
if (v___x_1773_ == 0)
{
v___y_1759_ = v___y_1764_;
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
v___y_1764_ = v___y_1777_;
v___y_1765_ = v_mag_1778_;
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
v___y_1764_ = v___y_1782_;
v___y_1765_ = v_mag_1784_;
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
v___y_1776_ = v___y_1788_;
v___y_1777_ = v___y_1789_;
v_mag_1778_ = v___x_1795_;
goto v___jp_1775_;
}
else
{
uint64_t v___x_1796_; uint64_t v___x_1797_; lean_object* v___x_1798_; 
v___x_1796_ = 0ULL;
v___x_1797_ = lean_uint64_sub(v___x_1796_, v___x_1791_);
v___x_1798_ = l_Lean_Runtime_Big_ofUInt64(v___x_1797_);
v___y_1781_ = v___y_1788_;
v___y_1782_ = v___y_1789_;
v_isNeg_1783_ = v___y_1787_;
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
v___y_1787_ = v___x_1825_;
v___y_1788_ = v_mag_1804_;
v___y_1789_ = v_isNeg_1803_;
v___y_1790_ = v___x_1824_;
goto v___jp_1786_;
}
else
{
uint8_t v___x_1826_; 
v___x_1826_ = lean_unbox(v___x_1805_);
v___y_1787_ = v___x_1826_;
v___y_1788_ = v_mag_1804_;
v___y_1789_ = v_isNeg_1803_;
v___y_1790_ = v_v_1815_;
goto v___jp_1786_;
}
}
else
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_unbox(v___x_1805_);
v___y_1787_ = v___x_1827_;
v___y_1788_ = v_mag_1804_;
v___y_1789_ = v_isNeg_1803_;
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
uint8_t v___y_1868_; uint8_t v___y_1874_; lean_object* v___y_1878_; uint8_t v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1891_; uint8_t v___y_1892_; lean_object* v_mag_1893_; lean_object* v___y_1896_; uint8_t v___y_1897_; uint8_t v_isNeg_1898_; lean_object* v_mag_1899_; lean_object* v___y_1902_; uint8_t v___y_1903_; uint8_t v___y_1904_; uint32_t v___y_1905_; lean_object* v_isScalarInt_1914_; lean_object* v_unboxInt_1915_; lean_object* v_intToBig_1916_; uint8_t v_isNeg_1918_; lean_object* v_mag_1919_; lean_object* v___x_1943_; uint32_t v___y_1945_; uint8_t v___x_1955_; 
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
v___x_1881_ = lean_sarray_size(v___y_1878_);
lean_dec_ref(v___y_1878_);
v___x_1882_ = ((size_t)3ULL);
v___x_1883_ = lean_usize_shift_right(v___x_1881_, v___x_1882_);
v___x_1884_ = ((size_t)0ULL);
v___x_1885_ = lean_usize_dec_eq(v___x_1883_, v___x_1884_);
if (v___x_1885_ == 0)
{
lean_dec_ref(v___y_1880_);
v___y_1874_ = v___y_1879_;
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
v___y_1874_ = v___y_1879_;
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
if (v___y_1892_ == 0)
{
uint8_t v___x_1894_; 
v___x_1894_ = l_Lean_Runtime_Big_cmp(v___y_1891_, v_mag_1893_);
lean_dec_ref(v_mag_1893_);
lean_dec_ref(v___y_1891_);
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
if (v___y_1897_ == 0)
{
v___y_1878_ = v___y_1896_;
v___y_1879_ = v___y_1897_;
v___y_1880_ = v_mag_1899_;
goto v___jp_1877_;
}
else
{
uint8_t v___x_1900_; 
v___x_1900_ = l_Lean_Runtime_Big_cmp(v_mag_1899_, v___y_1896_);
lean_dec_ref(v___y_1896_);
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
v___y_1891_ = v___y_1902_;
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
v___y_1896_ = v___y_1902_;
v___y_1897_ = v___y_1904_;
v_isNeg_1898_ = v___y_1903_;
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
v___y_1896_ = v_mag_1919_;
v___y_1897_ = v_isNeg_1918_;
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
v___y_1902_ = v_mag_1919_;
v___y_1903_ = v___x_1940_;
v___y_1904_ = v_isNeg_1918_;
v___y_1905_ = v___x_1939_;
goto v___jp_1901_;
}
else
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_unbox(v___x_1920_);
v___y_1902_ = v_mag_1919_;
v___y_1903_ = v___x_1941_;
v___y_1904_ = v_isNeg_1918_;
v___y_1905_ = v_v_1930_;
goto v___jp_1901_;
}
}
else
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v___x_1920_);
v___y_1902_ = v_mag_1919_;
v___y_1903_ = v___x_1942_;
v___y_1904_ = v_isNeg_1918_;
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
uint8_t v___y_1983_; uint8_t v___y_1991_; uint8_t v___y_1995_; lean_object* v___y_1996_; lean_object* v___y_1997_; uint8_t v___y_2008_; lean_object* v___y_2009_; lean_object* v_mag_2010_; uint8_t v___y_2013_; lean_object* v___y_2014_; uint8_t v_isNeg_2015_; lean_object* v_mag_2016_; uint8_t v___y_2019_; uint8_t v___y_2020_; lean_object* v___y_2021_; uint32_t v___y_2022_; lean_object* v_isScalarInt_2031_; lean_object* v_unboxInt_2032_; lean_object* v_intToBig_2033_; uint8_t v_isNeg_2035_; lean_object* v_mag_2036_; lean_object* v___x_2060_; uint32_t v___y_2062_; uint8_t v___x_2072_; 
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
lean_dec_ref(v___y_1997_);
v___y_1991_ = v___y_1995_;
goto v___jp_1990_;
}
else
{
size_t v___x_2003_; size_t v___x_2004_; uint8_t v___x_2005_; 
v___x_2003_ = lean_sarray_size(v___y_1997_);
lean_dec_ref(v___y_1997_);
v___x_2004_ = lean_usize_shift_right(v___x_2003_, v___x_1999_);
v___x_2005_ = lean_usize_dec_eq(v___x_2004_, v___x_2001_);
if (v___x_2005_ == 0)
{
v___y_1991_ = v___y_1995_;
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
if (v___y_2008_ == 0)
{
uint8_t v___x_2011_; 
v___x_2011_ = l_Lean_Runtime_Big_cmp(v___y_2009_, v_mag_2010_);
lean_dec_ref(v_mag_2010_);
lean_dec_ref(v___y_2009_);
v___y_1983_ = v___x_2011_;
goto v___jp_1982_;
}
else
{
v___y_1995_ = v___y_2008_;
v___y_1996_ = v___y_2009_;
v___y_1997_ = v_mag_2010_;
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
if (v___y_2013_ == 0)
{
v___y_1995_ = v___y_2013_;
v___y_1996_ = v___y_2014_;
v___y_1997_ = v_mag_2016_;
goto v___jp_1994_;
}
else
{
uint8_t v___x_2017_; 
v___x_2017_ = l_Lean_Runtime_Big_cmp(v_mag_2016_, v___y_2014_);
lean_dec_ref(v___y_2014_);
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
v___y_2008_ = v___y_2020_;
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
v___y_2013_ = v___y_2020_;
v___y_2014_ = v___y_2021_;
v_isNeg_2015_ = v___y_2019_;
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
v___y_2013_ = v_isNeg_2035_;
v___y_2014_ = v_mag_2036_;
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
v___y_2019_ = v___x_2057_;
v___y_2020_ = v_isNeg_2035_;
v___y_2021_ = v_mag_2036_;
v___y_2022_ = v___x_2056_;
goto v___jp_2018_;
}
else
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_unbox(v___x_2037_);
v___y_2019_ = v___x_2058_;
v___y_2020_ = v_isNeg_2035_;
v___y_2021_ = v_mag_2036_;
v___y_2022_ = v_v_2047_;
goto v___jp_2018_;
}
}
else
{
uint8_t v___x_2059_; 
v___x_2059_ = lean_unbox(v___x_2037_);
v___y_2019_ = v___x_2059_;
v___y_2020_ = v_isNeg_2035_;
v___y_2021_ = v_mag_2036_;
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
uint8_t v___y_2100_; uint8_t v___y_2106_; lean_object* v___y_2110_; uint8_t v___y_2111_; lean_object* v___y_2112_; uint8_t v___y_2123_; lean_object* v___y_2124_; lean_object* v_mag_2125_; uint8_t v___y_2128_; lean_object* v___y_2129_; uint8_t v_isNeg_2130_; lean_object* v_mag_2131_; uint8_t v___y_2134_; lean_object* v___y_2135_; uint8_t v___y_2136_; uint32_t v___y_2137_; lean_object* v_isScalarInt_2146_; lean_object* v_unboxInt_2147_; lean_object* v_intToBig_2148_; uint8_t v_isNeg_2150_; lean_object* v_mag_2151_; lean_object* v___x_2175_; uint32_t v___y_2177_; uint8_t v___x_2187_; 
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
v___x_2113_ = lean_sarray_size(v___y_2112_);
lean_dec_ref(v___y_2112_);
v___x_2114_ = ((size_t)3ULL);
v___x_2115_ = lean_usize_shift_right(v___x_2113_, v___x_2114_);
v___x_2116_ = ((size_t)0ULL);
v___x_2117_ = lean_usize_dec_eq(v___x_2115_, v___x_2116_);
if (v___x_2117_ == 0)
{
lean_dec_ref(v___y_2110_);
v___y_2106_ = v___y_2111_;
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
v___y_2106_ = v___y_2111_;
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
if (v___y_2123_ == 0)
{
uint8_t v___x_2126_; 
v___x_2126_ = l_Lean_Runtime_Big_cmp(v___y_2124_, v_mag_2125_);
lean_dec_ref(v_mag_2125_);
lean_dec_ref(v___y_2124_);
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
if (v___y_2128_ == 0)
{
v___y_2110_ = v_mag_2131_;
v___y_2111_ = v___y_2128_;
v___y_2112_ = v___y_2129_;
goto v___jp_2109_;
}
else
{
uint8_t v___x_2132_; 
v___x_2132_ = l_Lean_Runtime_Big_cmp(v_mag_2131_, v___y_2129_);
lean_dec_ref(v___y_2129_);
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
v___y_2123_ = v___y_2134_;
v___y_2124_ = v___y_2135_;
v_mag_2125_ = v___x_2142_;
goto v___jp_2122_;
}
else
{
uint64_t v___x_2143_; uint64_t v___x_2144_; lean_object* v___x_2145_; 
v___x_2143_ = 0ULL;
v___x_2144_ = lean_uint64_sub(v___x_2143_, v___x_2138_);
v___x_2145_ = l_Lean_Runtime_Big_ofUInt64(v___x_2144_);
v___y_2128_ = v___y_2134_;
v___y_2129_ = v___y_2135_;
v_isNeg_2130_ = v___y_2136_;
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
v___y_2128_ = v_isNeg_2150_;
v___y_2129_ = v_mag_2151_;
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
v___y_2134_ = v_isNeg_2150_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v___x_2172_;
v___y_2137_ = v___x_2171_;
goto v___jp_2133_;
}
else
{
uint8_t v___x_2173_; 
v___x_2173_ = lean_unbox(v___x_2152_);
v___y_2134_ = v_isNeg_2150_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v___x_2173_;
v___y_2137_ = v_v_2162_;
goto v___jp_2133_;
}
}
else
{
uint8_t v___x_2174_; 
v___x_2174_ = lean_unbox(v___x_2152_);
v___y_2134_ = v_isNeg_2150_;
v___y_2135_ = v_mag_2151_;
v___y_2136_ = v___x_2174_;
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
LEAN_EXPORT lean_object* lean_nat_big_to_decimal(lean_object* v_n_2779_){
_start:
{
uint8_t v___x_2780_; 
v___x_2780_ = lean_is_scalar(v_n_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; 
lean_inc(v_n_2779_);
v___x_2781_ = l_Lean_Runtime_Big_toDecimal(v_n_2779_);
return v___x_2781_;
}
else
{
size_t v___x_2782_; uint64_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2782_ = lean_unbox(v_n_2779_);
v___x_2783_ = lean_usize_to_uint64(v___x_2782_);
v___x_2784_ = l_Lean_Runtime_Big_ofUInt64(v___x_2783_);
v___x_2785_ = l_Lean_Runtime_Big_toDecimal(v___x_2784_);
return v___x_2785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natToDecimal___boxed(lean_object* v_n_2786_){
_start:
{
lean_object* v_res_2787_; 
v_res_2787_ = lean_nat_big_to_decimal(v_n_2786_);
lean_dec(v_n_2786_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t v_n_2788_){
_start:
{
uint8_t v___x_2789_; uint64_t v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2789_ = 0;
v___x_2790_ = lean_usize_to_uint64(v_n_2788_);
v___x_2791_ = l_Lean_Runtime_Big_ofUInt64(v___x_2790_);
v___x_2792_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2789_, v___x_2791_);
return v___x_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigSizeTToInt___boxed(lean_object* v_n_2793_){
_start:
{
size_t v_n_boxed_2794_; lean_object* v_res_2795_; 
v_n_boxed_2794_ = lean_unbox_usize(v_n_2793_);
lean_dec(v_n_2793_);
v_res_2795_ = lean_big_size_t_to_int(v_n_boxed_2794_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t v_n_2796_){
_start:
{
lean_object* v___x_2797_; uint64_t v___x_2798_; uint8_t v___x_2799_; 
v___x_2797_ = lean_unsigned_to_nat(0u);
v___x_2798_ = lean_int64_of_nat(v___x_2797_);
v___x_2799_ = lean_int64_dec_lt(v_n_2796_, v___x_2798_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2800_ = l_Lean_Runtime_Big_ofUInt64(v_n_2796_);
v___x_2801_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2799_, v___x_2800_);
return v___x_2801_;
}
else
{
uint64_t v___x_2802_; uint64_t v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2802_ = 0ULL;
v___x_2803_ = lean_uint64_sub(v___x_2802_, v_n_2796_);
v___x_2804_ = l_Lean_Runtime_Big_ofUInt64(v___x_2803_);
v___x_2805_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_2799_, v___x_2804_);
return v___x_2805_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigInt64ToInt___boxed(lean_object* v_n_2806_){
_start:
{
uint64_t v_n_boxed_2807_; lean_object* v_res_2808_; 
v_n_boxed_2807_ = lean_unbox_uint64(v_n_2806_);
lean_dec_ref(v_n_2806_);
v_res_2808_ = lean_bignum_big_int64_to_int(v_n_boxed_2807_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t v_n_2809_){
_start:
{
uint64_t v___x_2810_; lean_object* v___x_2811_; 
v___x_2810_ = lean_int32_to_int64(v_n_2809_);
v___x_2811_ = lean_bignum_big_int64_to_int(v___x_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_bigIntToInt___boxed(lean_object* v_n_2812_){
_start:
{
uint32_t v_n_boxed_2813_; lean_object* v_res_2814_; 
v_n_boxed_2813_ = lean_unbox_uint32(v_n_2812_);
lean_dec(v_n_2812_);
v_res_2814_ = lean_bignum_big_int_to_int(v_n_boxed_2813_);
return v_res_2814_;
}
}
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object* v_s_2815_){
_start:
{
lean_object* v_str_2816_; lean_object* v_startInclusive_2817_; lean_object* v_endExclusive_2818_; uint8_t v___x_2819_; uint8_t v___x_2820_; lean_object* v___x_2821_; uint64_t v___x_2822_; lean_object* v___x_2823_; 
v_str_2816_ = lean_ctor_get(v_s_2815_, 0);
lean_inc_ref(v_str_2816_);
v_startInclusive_2817_ = lean_ctor_get(v_s_2815_, 1);
lean_inc_n(v_startInclusive_2817_, 2);
v_endExclusive_2818_ = lean_ctor_get(v_s_2815_, 2);
lean_inc(v_endExclusive_2818_);
lean_dec_ref(v_s_2815_);
v___x_2819_ = 1;
v___x_2820_ = 0;
v___x_2821_ = lean_unsigned_to_nat(0u);
v___x_2822_ = 0ULL;
v___x_2823_ = l_Lean_Runtime_scanDigits(v_str_2816_, v___x_2819_, v_endExclusive_2818_, v_startInclusive_2817_, v___x_2820_, v___x_2821_, v___x_2822_);
if (lean_obj_tag(v___x_2823_) == 0)
{
lean_object* v___x_2824_; 
lean_dec(v_endExclusive_2818_);
lean_dec(v_startInclusive_2817_);
lean_dec_ref(v_str_2816_);
v___x_2824_ = lean_box(0);
return v___x_2824_;
}
else
{
lean_object* v_val_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2875_; 
v_val_2825_ = lean_ctor_get(v___x_2823_, 0);
v_isSharedCheck_2875_ = !lean_is_exclusive(v___x_2823_);
if (v_isSharedCheck_2875_ == 0)
{
v___x_2827_ = v___x_2823_;
v_isShared_2828_ = v_isSharedCheck_2875_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_val_2825_);
lean_dec(v___x_2823_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2875_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v_fst_2829_; lean_object* v_snd_2830_; lean_object* v___x_2831_; uint8_t v___x_2832_; 
v_fst_2829_ = lean_ctor_get(v_val_2825_, 0);
lean_inc(v_fst_2829_);
v_snd_2830_ = lean_ctor_get(v_val_2825_, 1);
lean_inc(v_snd_2830_);
lean_dec(v_val_2825_);
v___x_2831_ = lean_unsigned_to_nat(19u);
v___x_2832_ = lean_nat_dec_le(v_fst_2829_, v___x_2831_);
if (v___x_2832_ == 0)
{
lean_object* v___x_2833_; lean_object* v_b_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; size_t v___x_2837_; size_t v___x_2838_; size_t v___x_2839_; size_t v___x_2840_; uint8_t v___x_2841_; 
lean_dec(v_snd_2830_);
v___x_2833_ = lean_mk_empty_byte_array(v_fst_2829_);
lean_dec(v_fst_2829_);
v_b_2834_ = l_Lean_Runtime_collectDigits(v_str_2816_, v_endExclusive_2818_, v_startInclusive_2817_, v___x_2833_);
lean_dec(v_endExclusive_2818_);
lean_dec_ref(v_str_2816_);
v___x_2835_ = lean_byte_array_size(v_b_2834_);
v___x_2836_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2834_, v___x_2821_, v___x_2835_);
lean_dec_ref(v_b_2834_);
v___x_2837_ = lean_sarray_size(v___x_2836_);
v___x_2838_ = ((size_t)3ULL);
v___x_2839_ = lean_usize_shift_right(v___x_2837_, v___x_2838_);
v___x_2840_ = ((size_t)1ULL);
v___x_2841_ = lean_usize_dec_le(v___x_2839_, v___x_2840_);
if (v___x_2841_ == 0)
{
lean_object* v___x_2843_; 
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2836_);
v___x_2843_ = v___x_2827_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v___x_2836_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
else
{
uint64_t v_v_2845_; size_t v___x_2846_; size_t v___x_2847_; uint64_t v___x_2848_; uint8_t v___x_2849_; 
v_v_2845_ = l_Lean_Runtime_Big_low64(v___x_2836_);
v___x_2846_ = ((size_t)18446744073709551615ULL);
v___x_2847_ = lean_usize_shift_right(v___x_2846_, v___x_2840_);
v___x_2848_ = lean_usize_to_uint64(v___x_2847_);
v___x_2849_ = lean_uint64_dec_le(v_v_2845_, v___x_2848_);
if (v___x_2849_ == 0)
{
lean_object* v___x_2851_; 
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2836_);
v___x_2851_ = v___x_2827_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v___x_2836_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
else
{
size_t v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
lean_dec_ref(v___x_2836_);
v___x_2853_ = lean_uint64_to_usize(v_v_2845_);
v___x_2854_ = lean_box(v___x_2853_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2854_);
v___x_2856_ = v___x_2827_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v___x_2854_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
return v___x_2856_;
}
}
}
}
else
{
size_t v___x_2858_; size_t v___x_2859_; size_t v___x_2860_; uint64_t v___x_2861_; uint64_t v___x_2862_; uint8_t v___x_2863_; 
lean_dec(v_fst_2829_);
lean_dec(v_endExclusive_2818_);
lean_dec(v_startInclusive_2817_);
lean_dec_ref(v_str_2816_);
v___x_2858_ = ((size_t)1ULL);
v___x_2859_ = ((size_t)18446744073709551615ULL);
v___x_2860_ = lean_usize_shift_right(v___x_2859_, v___x_2858_);
v___x_2861_ = lean_usize_to_uint64(v___x_2860_);
v___x_2862_ = lean_unbox_uint64(v_snd_2830_);
v___x_2863_ = lean_uint64_dec_le(v___x_2862_, v___x_2861_);
if (v___x_2863_ == 0)
{
uint64_t v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2867_; 
v___x_2864_ = lean_unbox_uint64(v_snd_2830_);
lean_dec(v_snd_2830_);
v___x_2865_ = l_Lean_Runtime_Big_ofUInt64(v___x_2864_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2865_);
v___x_2867_ = v___x_2827_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2865_);
v___x_2867_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
return v___x_2867_;
}
}
else
{
uint64_t v___x_2869_; size_t v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
v___x_2869_ = lean_unbox_uint64(v_snd_2830_);
lean_dec(v_snd_2830_);
v___x_2870_ = lean_uint64_to_usize(v___x_2869_);
v___x_2871_ = lean_box(v___x_2870_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2871_);
v___x_2873_ = v___x_2827_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object* v_s_2876_){
_start:
{
uint8_t v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; uint64_t v___x_2880_; lean_object* v___x_2881_; 
v___x_2877_ = 0;
v___x_2878_ = lean_unsigned_to_nat(0u);
v___x_2879_ = lean_string_utf8_byte_size(v_s_2876_);
v___x_2880_ = 0ULL;
v___x_2881_ = l_Lean_Runtime_scanDigits(v_s_2876_, v___x_2877_, v___x_2879_, v___x_2878_, v___x_2877_, v___x_2878_, v___x_2880_);
if (lean_obj_tag(v___x_2881_) == 0)
{
lean_object* v___x_2882_; 
lean_dec_ref(v_s_2876_);
v___x_2882_ = lean_box(0);
return v___x_2882_;
}
else
{
lean_object* v_val_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2933_; 
v_val_2883_ = lean_ctor_get(v___x_2881_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v___x_2881_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2885_ = v___x_2881_;
v_isShared_2886_ = v_isSharedCheck_2933_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_val_2883_);
lean_dec(v___x_2881_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2933_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v_fst_2887_; lean_object* v_snd_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
v_fst_2887_ = lean_ctor_get(v_val_2883_, 0);
lean_inc(v_fst_2887_);
v_snd_2888_ = lean_ctor_get(v_val_2883_, 1);
lean_inc(v_snd_2888_);
lean_dec(v_val_2883_);
v___x_2889_ = lean_unsigned_to_nat(19u);
v___x_2890_ = lean_nat_dec_le(v_fst_2887_, v___x_2889_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; lean_object* v_b_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; size_t v___x_2895_; size_t v___x_2896_; size_t v___x_2897_; size_t v___x_2898_; uint8_t v___x_2899_; 
lean_dec(v_snd_2888_);
v___x_2891_ = lean_mk_empty_byte_array(v_fst_2887_);
lean_dec(v_fst_2887_);
v_b_2892_ = l_Lean_Runtime_collectDigits(v_s_2876_, v___x_2879_, v___x_2878_, v___x_2891_);
lean_dec_ref(v_s_2876_);
v___x_2893_ = lean_byte_array_size(v_b_2892_);
v___x_2894_ = l_Lean_Runtime_Big_ofDigitsDC(v_b_2892_, v___x_2878_, v___x_2893_);
lean_dec_ref(v_b_2892_);
v___x_2895_ = lean_sarray_size(v___x_2894_);
v___x_2896_ = ((size_t)3ULL);
v___x_2897_ = lean_usize_shift_right(v___x_2895_, v___x_2896_);
v___x_2898_ = ((size_t)1ULL);
v___x_2899_ = lean_usize_dec_le(v___x_2897_, v___x_2898_);
if (v___x_2899_ == 0)
{
lean_object* v___x_2901_; 
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2894_);
v___x_2901_ = v___x_2885_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v___x_2894_);
v___x_2901_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
return v___x_2901_;
}
}
else
{
uint64_t v_v_2903_; size_t v___x_2904_; size_t v___x_2905_; uint64_t v___x_2906_; uint8_t v___x_2907_; 
v_v_2903_ = l_Lean_Runtime_Big_low64(v___x_2894_);
v___x_2904_ = ((size_t)18446744073709551615ULL);
v___x_2905_ = lean_usize_shift_right(v___x_2904_, v___x_2898_);
v___x_2906_ = lean_usize_to_uint64(v___x_2905_);
v___x_2907_ = lean_uint64_dec_le(v_v_2903_, v___x_2906_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2909_; 
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2894_);
v___x_2909_ = v___x_2885_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2894_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
else
{
size_t v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2914_; 
lean_dec_ref(v___x_2894_);
v___x_2911_ = lean_uint64_to_usize(v_v_2903_);
v___x_2912_ = lean_box(v___x_2911_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2912_);
v___x_2914_ = v___x_2885_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v___x_2912_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
return v___x_2914_;
}
}
}
}
else
{
size_t v___x_2916_; size_t v___x_2917_; size_t v___x_2918_; uint64_t v___x_2919_; uint64_t v___x_2920_; uint8_t v___x_2921_; 
lean_dec(v_fst_2887_);
lean_dec_ref(v_s_2876_);
v___x_2916_ = ((size_t)1ULL);
v___x_2917_ = ((size_t)18446744073709551615ULL);
v___x_2918_ = lean_usize_shift_right(v___x_2917_, v___x_2916_);
v___x_2919_ = lean_usize_to_uint64(v___x_2918_);
v___x_2920_ = lean_unbox_uint64(v_snd_2888_);
v___x_2921_ = lean_uint64_dec_le(v___x_2920_, v___x_2919_);
if (v___x_2921_ == 0)
{
uint64_t v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2925_; 
v___x_2922_ = lean_unbox_uint64(v_snd_2888_);
lean_dec(v_snd_2888_);
v___x_2923_ = l_Lean_Runtime_Big_ofUInt64(v___x_2922_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2923_);
v___x_2925_ = v___x_2885_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v___x_2923_);
v___x_2925_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
return v___x_2925_;
}
}
else
{
uint64_t v___x_2927_; size_t v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2927_ = lean_unbox_uint64(v_snd_2888_);
lean_dec(v_snd_2888_);
v___x_2928_ = lean_uint64_to_usize(v___x_2927_);
v___x_2929_ = lean_box(v___x_2928_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2929_);
v___x_2931_ = v___x_2885_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2929_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_nat_big_succ(lean_object* v_a_2934_){
_start:
{
lean_object* v___y_2936_; uint8_t v___x_2952_; 
v___x_2952_ = lean_is_scalar(v_a_2934_);
if (v___x_2952_ == 0)
{
lean_inc(v_a_2934_);
v___y_2936_ = v_a_2934_;
goto v___jp_2935_;
}
else
{
size_t v___x_2953_; uint64_t v___x_2954_; lean_object* v___x_2955_; 
v___x_2953_ = lean_unbox(v_a_2934_);
v___x_2954_ = lean_usize_to_uint64(v___x_2953_);
v___x_2955_ = l_Lean_Runtime_Big_ofUInt64(v___x_2954_);
v___y_2936_ = v___x_2955_;
goto v___jp_2935_;
}
v___jp_2935_:
{
uint64_t v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; size_t v___x_2940_; size_t v___x_2941_; size_t v___x_2942_; size_t v___x_2943_; uint8_t v___x_2944_; 
v___x_2937_ = 1ULL;
v___x_2938_ = l_Lean_Runtime_Big_ofUInt64(v___x_2937_);
v___x_2939_ = l_Lean_Runtime_Big_add(v___y_2936_, v___x_2938_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___y_2936_);
v___x_2940_ = lean_sarray_size(v___x_2939_);
v___x_2941_ = ((size_t)3ULL);
v___x_2942_ = lean_usize_shift_right(v___x_2940_, v___x_2941_);
v___x_2943_ = ((size_t)1ULL);
v___x_2944_ = lean_usize_dec_le(v___x_2942_, v___x_2943_);
if (v___x_2944_ == 0)
{
return v___x_2939_;
}
else
{
uint64_t v_v_2945_; size_t v___x_2946_; size_t v___x_2947_; uint64_t v___x_2948_; uint8_t v___x_2949_; 
v_v_2945_ = l_Lean_Runtime_Big_low64(v___x_2939_);
v___x_2946_ = ((size_t)18446744073709551615ULL);
v___x_2947_ = lean_usize_shift_right(v___x_2946_, v___x_2943_);
v___x_2948_ = lean_usize_to_uint64(v___x_2947_);
v___x_2949_ = lean_uint64_dec_le(v_v_2945_, v___x_2948_);
if (v___x_2949_ == 0)
{
return v___x_2939_;
}
else
{
size_t v___x_2950_; lean_object* v___x_2951_; 
lean_dec_ref(v___x_2939_);
v___x_2950_ = lean_uint64_to_usize(v_v_2945_);
v___x_2951_ = lean_box(v___x_2950_);
return v___x_2951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natSucc___boxed(lean_object* v_a_2956_){
_start:
{
lean_object* v_res_2957_; 
v_res_2957_ = lean_nat_big_succ(v_a_2956_);
lean_dec(v_a_2956_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_add(lean_object* v_a_2958_, lean_object* v_b_2959_){
_start:
{
lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2977_; uint8_t v___x_2982_; 
v___x_2982_ = lean_is_scalar(v_a_2958_);
if (v___x_2982_ == 0)
{
lean_inc(v_a_2958_);
v___y_2977_ = v_a_2958_;
goto v___jp_2976_;
}
else
{
size_t v___x_2983_; uint64_t v___x_2984_; lean_object* v___x_2985_; 
v___x_2983_ = lean_unbox(v_a_2958_);
v___x_2984_ = lean_usize_to_uint64(v___x_2983_);
v___x_2985_ = l_Lean_Runtime_Big_ofUInt64(v___x_2984_);
v___y_2977_ = v___x_2985_;
goto v___jp_2976_;
}
v___jp_2960_:
{
lean_object* v___x_2963_; size_t v___x_2964_; size_t v___x_2965_; size_t v___x_2966_; size_t v___x_2967_; uint8_t v___x_2968_; 
v___x_2963_ = l_Lean_Runtime_Big_add(v___y_2961_, v___y_2962_);
lean_dec_ref(v___y_2962_);
lean_dec_ref(v___y_2961_);
v___x_2964_ = lean_sarray_size(v___x_2963_);
v___x_2965_ = ((size_t)3ULL);
v___x_2966_ = lean_usize_shift_right(v___x_2964_, v___x_2965_);
v___x_2967_ = ((size_t)1ULL);
v___x_2968_ = lean_usize_dec_le(v___x_2966_, v___x_2967_);
if (v___x_2968_ == 0)
{
return v___x_2963_;
}
else
{
uint64_t v_v_2969_; size_t v___x_2970_; size_t v___x_2971_; uint64_t v___x_2972_; uint8_t v___x_2973_; 
v_v_2969_ = l_Lean_Runtime_Big_low64(v___x_2963_);
v___x_2970_ = ((size_t)18446744073709551615ULL);
v___x_2971_ = lean_usize_shift_right(v___x_2970_, v___x_2967_);
v___x_2972_ = lean_usize_to_uint64(v___x_2971_);
v___x_2973_ = lean_uint64_dec_le(v_v_2969_, v___x_2972_);
if (v___x_2973_ == 0)
{
return v___x_2963_;
}
else
{
size_t v___x_2974_; lean_object* v___x_2975_; 
lean_dec_ref(v___x_2963_);
v___x_2974_ = lean_uint64_to_usize(v_v_2969_);
v___x_2975_ = lean_box(v___x_2974_);
return v___x_2975_;
}
}
}
v___jp_2976_:
{
uint8_t v___x_2978_; 
v___x_2978_ = lean_is_scalar(v_b_2959_);
if (v___x_2978_ == 0)
{
lean_inc(v_b_2959_);
v___y_2961_ = v___y_2977_;
v___y_2962_ = v_b_2959_;
goto v___jp_2960_;
}
else
{
size_t v___x_2979_; uint64_t v___x_2980_; lean_object* v___x_2981_; 
v___x_2979_ = lean_unbox(v_b_2959_);
v___x_2980_ = lean_usize_to_uint64(v___x_2979_);
v___x_2981_ = l_Lean_Runtime_Big_ofUInt64(v___x_2980_);
v___y_2961_ = v___y_2977_;
v___y_2962_ = v___x_2981_;
goto v___jp_2960_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natAdd___boxed(lean_object* v_a_2986_, lean_object* v_b_2987_){
_start:
{
lean_object* v_res_2988_; 
v_res_2988_ = lean_nat_big_add(v_a_2986_, v_b_2987_);
lean_dec(v_b_2987_);
lean_dec(v_a_2986_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_sub(lean_object* v_a_2989_, lean_object* v_b_2990_){
_start:
{
lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_3008_; uint8_t v___x_3013_; 
v___x_3013_ = lean_is_scalar(v_a_2989_);
if (v___x_3013_ == 0)
{
lean_inc(v_a_2989_);
v___y_3008_ = v_a_2989_;
goto v___jp_3007_;
}
else
{
size_t v___x_3014_; uint64_t v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = lean_unbox(v_a_2989_);
v___x_3015_ = lean_usize_to_uint64(v___x_3014_);
v___x_3016_ = l_Lean_Runtime_Big_ofUInt64(v___x_3015_);
v___y_3008_ = v___x_3016_;
goto v___jp_3007_;
}
v___jp_2991_:
{
lean_object* v___x_2994_; size_t v___x_2995_; size_t v___x_2996_; size_t v___x_2997_; size_t v___x_2998_; uint8_t v___x_2999_; 
v___x_2994_ = l_Lean_Runtime_Big_sub(v___y_2992_, v___y_2993_);
lean_dec_ref(v___y_2993_);
lean_dec_ref(v___y_2992_);
v___x_2995_ = lean_sarray_size(v___x_2994_);
v___x_2996_ = ((size_t)3ULL);
v___x_2997_ = lean_usize_shift_right(v___x_2995_, v___x_2996_);
v___x_2998_ = ((size_t)1ULL);
v___x_2999_ = lean_usize_dec_le(v___x_2997_, v___x_2998_);
if (v___x_2999_ == 0)
{
return v___x_2994_;
}
else
{
uint64_t v_v_3000_; size_t v___x_3001_; size_t v___x_3002_; uint64_t v___x_3003_; uint8_t v___x_3004_; 
v_v_3000_ = l_Lean_Runtime_Big_low64(v___x_2994_);
v___x_3001_ = ((size_t)18446744073709551615ULL);
v___x_3002_ = lean_usize_shift_right(v___x_3001_, v___x_2998_);
v___x_3003_ = lean_usize_to_uint64(v___x_3002_);
v___x_3004_ = lean_uint64_dec_le(v_v_3000_, v___x_3003_);
if (v___x_3004_ == 0)
{
return v___x_2994_;
}
else
{
size_t v___x_3005_; lean_object* v___x_3006_; 
lean_dec_ref(v___x_2994_);
v___x_3005_ = lean_uint64_to_usize(v_v_3000_);
v___x_3006_ = lean_box(v___x_3005_);
return v___x_3006_;
}
}
}
v___jp_3007_:
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_is_scalar(v_b_2990_);
if (v___x_3009_ == 0)
{
lean_inc(v_b_2990_);
v___y_2992_ = v___y_3008_;
v___y_2993_ = v_b_2990_;
goto v___jp_2991_;
}
else
{
size_t v___x_3010_; uint64_t v___x_3011_; lean_object* v___x_3012_; 
v___x_3010_ = lean_unbox(v_b_2990_);
v___x_3011_ = lean_usize_to_uint64(v___x_3010_);
v___x_3012_ = l_Lean_Runtime_Big_ofUInt64(v___x_3011_);
v___y_2992_ = v___y_3008_;
v___y_2993_ = v___x_3012_;
goto v___jp_2991_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natSub___boxed(lean_object* v_a_3017_, lean_object* v_b_3018_){
_start:
{
lean_object* v_res_3019_; 
v_res_3019_ = lean_nat_big_sub(v_a_3017_, v_b_3018_);
lean_dec(v_b_3018_);
lean_dec(v_a_3017_);
return v_res_3019_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_mul(lean_object* v_a_3020_, lean_object* v_b_3021_){
_start:
{
lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3039_; uint8_t v___x_3044_; 
v___x_3044_ = lean_is_scalar(v_a_3020_);
if (v___x_3044_ == 0)
{
lean_inc(v_a_3020_);
v___y_3039_ = v_a_3020_;
goto v___jp_3038_;
}
else
{
size_t v___x_3045_; uint64_t v___x_3046_; lean_object* v___x_3047_; 
v___x_3045_ = lean_unbox(v_a_3020_);
v___x_3046_ = lean_usize_to_uint64(v___x_3045_);
v___x_3047_ = l_Lean_Runtime_Big_ofUInt64(v___x_3046_);
v___y_3039_ = v___x_3047_;
goto v___jp_3038_;
}
v___jp_3022_:
{
lean_object* v___x_3025_; size_t v___x_3026_; size_t v___x_3027_; size_t v___x_3028_; size_t v___x_3029_; uint8_t v___x_3030_; 
v___x_3025_ = l_Lean_Runtime_Big_mul(v___y_3023_, v___y_3024_);
lean_dec_ref(v___y_3024_);
lean_dec_ref(v___y_3023_);
v___x_3026_ = lean_sarray_size(v___x_3025_);
v___x_3027_ = ((size_t)3ULL);
v___x_3028_ = lean_usize_shift_right(v___x_3026_, v___x_3027_);
v___x_3029_ = ((size_t)1ULL);
v___x_3030_ = lean_usize_dec_le(v___x_3028_, v___x_3029_);
if (v___x_3030_ == 0)
{
return v___x_3025_;
}
else
{
uint64_t v_v_3031_; size_t v___x_3032_; size_t v___x_3033_; uint64_t v___x_3034_; uint8_t v___x_3035_; 
v_v_3031_ = l_Lean_Runtime_Big_low64(v___x_3025_);
v___x_3032_ = ((size_t)18446744073709551615ULL);
v___x_3033_ = lean_usize_shift_right(v___x_3032_, v___x_3029_);
v___x_3034_ = lean_usize_to_uint64(v___x_3033_);
v___x_3035_ = lean_uint64_dec_le(v_v_3031_, v___x_3034_);
if (v___x_3035_ == 0)
{
return v___x_3025_;
}
else
{
size_t v___x_3036_; lean_object* v___x_3037_; 
lean_dec_ref(v___x_3025_);
v___x_3036_ = lean_uint64_to_usize(v_v_3031_);
v___x_3037_ = lean_box(v___x_3036_);
return v___x_3037_;
}
}
}
v___jp_3038_:
{
uint8_t v___x_3040_; 
v___x_3040_ = lean_is_scalar(v_b_3021_);
if (v___x_3040_ == 0)
{
lean_inc(v_b_3021_);
v___y_3023_ = v___y_3039_;
v___y_3024_ = v_b_3021_;
goto v___jp_3022_;
}
else
{
size_t v___x_3041_; uint64_t v___x_3042_; lean_object* v___x_3043_; 
v___x_3041_ = lean_unbox(v_b_3021_);
v___x_3042_ = lean_usize_to_uint64(v___x_3041_);
v___x_3043_ = l_Lean_Runtime_Big_ofUInt64(v___x_3042_);
v___y_3023_ = v___y_3039_;
v___y_3024_ = v___x_3043_;
goto v___jp_3022_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natMul___boxed(lean_object* v_a_3048_, lean_object* v_b_3049_){
_start:
{
lean_object* v_res_3050_; 
v_res_3050_ = lean_nat_big_mul(v_a_3048_, v_b_3049_);
lean_dec(v_b_3049_);
lean_dec(v_a_3048_);
return v_res_3050_;
}
}
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t v_a_3051_, size_t v_b_3052_){
_start:
{
uint64_t v___x_3053_; lean_object* v___x_3054_; uint64_t v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; size_t v___x_3058_; size_t v___x_3059_; size_t v___x_3060_; size_t v___x_3061_; uint8_t v___x_3062_; 
v___x_3053_ = lean_usize_to_uint64(v_a_3051_);
v___x_3054_ = l_Lean_Runtime_Big_ofUInt64(v___x_3053_);
v___x_3055_ = lean_usize_to_uint64(v_b_3052_);
v___x_3056_ = l_Lean_Runtime_Big_ofUInt64(v___x_3055_);
v___x_3057_ = l_Lean_Runtime_Big_mul(v___x_3054_, v___x_3056_);
lean_dec_ref(v___x_3056_);
lean_dec_ref(v___x_3054_);
v___x_3058_ = lean_sarray_size(v___x_3057_);
v___x_3059_ = ((size_t)3ULL);
v___x_3060_ = lean_usize_shift_right(v___x_3058_, v___x_3059_);
v___x_3061_ = ((size_t)1ULL);
v___x_3062_ = lean_usize_dec_le(v___x_3060_, v___x_3061_);
if (v___x_3062_ == 0)
{
return v___x_3057_;
}
else
{
uint64_t v_v_3063_; size_t v___x_3064_; size_t v___x_3065_; uint64_t v___x_3066_; uint8_t v___x_3067_; 
v_v_3063_ = l_Lean_Runtime_Big_low64(v___x_3057_);
v___x_3064_ = ((size_t)18446744073709551615ULL);
v___x_3065_ = lean_usize_shift_right(v___x_3064_, v___x_3061_);
v___x_3066_ = lean_usize_to_uint64(v___x_3065_);
v___x_3067_ = lean_uint64_dec_le(v_v_3063_, v___x_3066_);
if (v___x_3067_ == 0)
{
return v___x_3057_;
}
else
{
size_t v___x_3068_; lean_object* v___x_3069_; 
lean_dec_ref(v___x_3057_);
v___x_3068_ = lean_uint64_to_usize(v_v_3063_);
v___x_3069_ = lean_box(v___x_3068_);
return v___x_3069_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natOverflowMul___boxed(lean_object* v_a_3070_, lean_object* v_b_3071_){
_start:
{
size_t v_a_boxed_3072_; size_t v_b_boxed_3073_; lean_object* v_res_3074_; 
v_a_boxed_3072_ = lean_unbox_usize(v_a_3070_);
lean_dec(v_a_3070_);
v_b_boxed_3073_ = lean_unbox_usize(v_b_3071_);
lean_dec(v_b_3071_);
v_res_3074_ = lean_nat_overflow_mul(v_a_boxed_3072_, v_b_boxed_3073_);
return v_res_3074_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_div(lean_object* v_a_3075_, lean_object* v_b_3076_){
_start:
{
lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3095_; uint8_t v___x_3105_; 
v___x_3105_ = lean_is_scalar(v_b_3076_);
if (v___x_3105_ == 0)
{
goto v___jp_3100_;
}
else
{
size_t v___x_3106_; size_t v___x_3107_; uint8_t v___x_3108_; 
v___x_3106_ = lean_unbox(v_b_3076_);
v___x_3107_ = ((size_t)0ULL);
v___x_3108_ = lean_usize_dec_eq(v___x_3106_, v___x_3107_);
if (v___x_3108_ == 0)
{
goto v___jp_3100_;
}
else
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_box(v___x_3107_);
return v___x_3109_;
}
}
v___jp_3077_:
{
lean_object* v___x_3080_; lean_object* v_fst_3081_; size_t v___x_3082_; size_t v___x_3083_; size_t v___x_3084_; size_t v___x_3085_; uint8_t v___x_3086_; 
v___x_3080_ = l_Lean_Runtime_Big_divMod(v___y_3078_, v___y_3079_);
v_fst_3081_ = lean_ctor_get(v___x_3080_, 0);
lean_inc(v_fst_3081_);
lean_dec_ref(v___x_3080_);
v___x_3082_ = lean_sarray_size(v_fst_3081_);
v___x_3083_ = ((size_t)3ULL);
v___x_3084_ = lean_usize_shift_right(v___x_3082_, v___x_3083_);
v___x_3085_ = ((size_t)1ULL);
v___x_3086_ = lean_usize_dec_le(v___x_3084_, v___x_3085_);
if (v___x_3086_ == 0)
{
return v_fst_3081_;
}
else
{
uint64_t v_v_3087_; size_t v___x_3088_; size_t v___x_3089_; uint64_t v___x_3090_; uint8_t v___x_3091_; 
v_v_3087_ = l_Lean_Runtime_Big_low64(v_fst_3081_);
v___x_3088_ = ((size_t)18446744073709551615ULL);
v___x_3089_ = lean_usize_shift_right(v___x_3088_, v___x_3085_);
v___x_3090_ = lean_usize_to_uint64(v___x_3089_);
v___x_3091_ = lean_uint64_dec_le(v_v_3087_, v___x_3090_);
if (v___x_3091_ == 0)
{
return v_fst_3081_;
}
else
{
size_t v___x_3092_; lean_object* v___x_3093_; 
lean_dec(v_fst_3081_);
v___x_3092_ = lean_uint64_to_usize(v_v_3087_);
v___x_3093_ = lean_box(v___x_3092_);
return v___x_3093_;
}
}
}
v___jp_3094_:
{
uint8_t v___x_3096_; 
v___x_3096_ = lean_is_scalar(v_b_3076_);
if (v___x_3096_ == 0)
{
lean_inc(v_b_3076_);
v___y_3078_ = v___y_3095_;
v___y_3079_ = v_b_3076_;
goto v___jp_3077_;
}
else
{
size_t v___x_3097_; uint64_t v___x_3098_; lean_object* v___x_3099_; 
v___x_3097_ = lean_unbox(v_b_3076_);
v___x_3098_ = lean_usize_to_uint64(v___x_3097_);
v___x_3099_ = l_Lean_Runtime_Big_ofUInt64(v___x_3098_);
v___y_3078_ = v___y_3095_;
v___y_3079_ = v___x_3099_;
goto v___jp_3077_;
}
}
v___jp_3100_:
{
uint8_t v___x_3101_; 
v___x_3101_ = lean_is_scalar(v_a_3075_);
if (v___x_3101_ == 0)
{
lean_inc(v_a_3075_);
v___y_3095_ = v_a_3075_;
goto v___jp_3094_;
}
else
{
size_t v___x_3102_; uint64_t v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = lean_unbox(v_a_3075_);
v___x_3103_ = lean_usize_to_uint64(v___x_3102_);
v___x_3104_ = l_Lean_Runtime_Big_ofUInt64(v___x_3103_);
v___y_3095_ = v___x_3104_;
goto v___jp_3094_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natDiv___boxed(lean_object* v_a_3110_, lean_object* v_b_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = lean_nat_big_div(v_a_3110_, v_b_3111_);
lean_dec(v_b_3111_);
lean_dec(v_a_3110_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_div_exact(lean_object* v_a_3113_, lean_object* v_b_3114_){
_start:
{
lean_object* v___x_3115_; 
v___x_3115_ = lean_nat_big_div(v_a_3113_, v_b_3114_);
return v___x_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natDivExact___boxed(lean_object* v_a_3116_, lean_object* v_b_3117_){
_start:
{
lean_object* v_res_3118_; 
v_res_3118_ = lean_nat_big_div_exact(v_a_3116_, v_b_3117_);
lean_dec(v_b_3117_);
lean_dec(v_a_3116_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_mod(lean_object* v_a_3119_, lean_object* v_b_3120_){
_start:
{
lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3139_; uint8_t v___x_3149_; 
v___x_3149_ = lean_is_scalar(v_b_3120_);
if (v___x_3149_ == 0)
{
goto v___jp_3144_;
}
else
{
size_t v___x_3150_; size_t v___x_3151_; uint8_t v___x_3152_; 
v___x_3150_ = lean_unbox(v_b_3120_);
v___x_3151_ = ((size_t)0ULL);
v___x_3152_ = lean_usize_dec_eq(v___x_3150_, v___x_3151_);
if (v___x_3152_ == 0)
{
goto v___jp_3144_;
}
else
{
lean_inc(v_a_3119_);
return v_a_3119_;
}
}
v___jp_3121_:
{
lean_object* v___x_3124_; lean_object* v_snd_3125_; size_t v___x_3126_; size_t v___x_3127_; size_t v___x_3128_; size_t v___x_3129_; uint8_t v___x_3130_; 
v___x_3124_ = l_Lean_Runtime_Big_divMod(v___y_3122_, v___y_3123_);
v_snd_3125_ = lean_ctor_get(v___x_3124_, 1);
lean_inc(v_snd_3125_);
lean_dec_ref(v___x_3124_);
v___x_3126_ = lean_sarray_size(v_snd_3125_);
v___x_3127_ = ((size_t)3ULL);
v___x_3128_ = lean_usize_shift_right(v___x_3126_, v___x_3127_);
v___x_3129_ = ((size_t)1ULL);
v___x_3130_ = lean_usize_dec_le(v___x_3128_, v___x_3129_);
if (v___x_3130_ == 0)
{
return v_snd_3125_;
}
else
{
uint64_t v_v_3131_; size_t v___x_3132_; size_t v___x_3133_; uint64_t v___x_3134_; uint8_t v___x_3135_; 
v_v_3131_ = l_Lean_Runtime_Big_low64(v_snd_3125_);
v___x_3132_ = ((size_t)18446744073709551615ULL);
v___x_3133_ = lean_usize_shift_right(v___x_3132_, v___x_3129_);
v___x_3134_ = lean_usize_to_uint64(v___x_3133_);
v___x_3135_ = lean_uint64_dec_le(v_v_3131_, v___x_3134_);
if (v___x_3135_ == 0)
{
return v_snd_3125_;
}
else
{
size_t v___x_3136_; lean_object* v___x_3137_; 
lean_dec(v_snd_3125_);
v___x_3136_ = lean_uint64_to_usize(v_v_3131_);
v___x_3137_ = lean_box(v___x_3136_);
return v___x_3137_;
}
}
}
v___jp_3138_:
{
uint8_t v___x_3140_; 
v___x_3140_ = lean_is_scalar(v_b_3120_);
if (v___x_3140_ == 0)
{
lean_inc(v_b_3120_);
v___y_3122_ = v___y_3139_;
v___y_3123_ = v_b_3120_;
goto v___jp_3121_;
}
else
{
size_t v___x_3141_; uint64_t v___x_3142_; lean_object* v___x_3143_; 
v___x_3141_ = lean_unbox(v_b_3120_);
v___x_3142_ = lean_usize_to_uint64(v___x_3141_);
v___x_3143_ = l_Lean_Runtime_Big_ofUInt64(v___x_3142_);
v___y_3122_ = v___y_3139_;
v___y_3123_ = v___x_3143_;
goto v___jp_3121_;
}
}
v___jp_3144_:
{
uint8_t v___x_3145_; 
v___x_3145_ = lean_is_scalar(v_a_3119_);
if (v___x_3145_ == 0)
{
lean_inc(v_a_3119_);
v___y_3139_ = v_a_3119_;
goto v___jp_3138_;
}
else
{
size_t v___x_3146_; uint64_t v___x_3147_; lean_object* v___x_3148_; 
v___x_3146_ = lean_unbox(v_a_3119_);
v___x_3147_ = lean_usize_to_uint64(v___x_3146_);
v___x_3148_ = l_Lean_Runtime_Big_ofUInt64(v___x_3147_);
v___y_3139_ = v___x_3148_;
goto v___jp_3138_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natMod___boxed(lean_object* v_a_3153_, lean_object* v_b_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = lean_nat_big_mod(v_a_3153_, v_b_3154_);
lean_dec(v_b_3154_);
lean_dec(v_a_3153_);
return v_res_3155_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object* v_a_3156_, lean_object* v_b_3157_){
_start:
{
lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3167_; uint8_t v___x_3172_; 
v___x_3172_ = lean_is_scalar(v_a_3156_);
if (v___x_3172_ == 0)
{
lean_inc(v_a_3156_);
v___y_3167_ = v_a_3156_;
goto v___jp_3166_;
}
else
{
size_t v___x_3173_; uint64_t v___x_3174_; lean_object* v___x_3175_; 
v___x_3173_ = lean_unbox(v_a_3156_);
v___x_3174_ = lean_usize_to_uint64(v___x_3173_);
v___x_3175_ = l_Lean_Runtime_Big_ofUInt64(v___x_3174_);
v___y_3167_ = v___x_3175_;
goto v___jp_3166_;
}
v___jp_3158_:
{
uint8_t v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; uint8_t v___x_3165_; 
v___x_3161_ = l_Lean_Runtime_Big_cmp(v___y_3159_, v___y_3160_);
lean_dec_ref(v___y_3160_);
lean_dec_ref(v___y_3159_);
v___x_3162_ = lean_box(v___x_3161_);
v___x_3163_ = lean_obj_tag_nat(v___x_3162_);
lean_dec(v___x_3162_);
v___x_3164_ = lean_unsigned_to_nat(1u);
v___x_3165_ = lean_nat_dec_eq(v___x_3163_, v___x_3164_);
return v___x_3165_;
}
v___jp_3166_:
{
uint8_t v___x_3168_; 
v___x_3168_ = lean_is_scalar(v_b_3157_);
if (v___x_3168_ == 0)
{
lean_inc(v_b_3157_);
v___y_3159_ = v___y_3167_;
v___y_3160_ = v_b_3157_;
goto v___jp_3158_;
}
else
{
size_t v___x_3169_; uint64_t v___x_3170_; lean_object* v___x_3171_; 
v___x_3169_ = lean_unbox(v_b_3157_);
v___x_3170_ = lean_usize_to_uint64(v___x_3169_);
v___x_3171_ = l_Lean_Runtime_Big_ofUInt64(v___x_3170_);
v___y_3159_ = v___y_3167_;
v___y_3160_ = v___x_3171_;
goto v___jp_3158_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natEq___boxed(lean_object* v_a_3176_, lean_object* v_b_3177_){
_start:
{
uint8_t v_res_3178_; lean_object* v_r_3179_; 
v_res_3178_ = lean_bignum_nat_big_eq(v_a_3176_, v_b_3177_);
lean_dec(v_b_3177_);
lean_dec(v_a_3176_);
v_r_3179_ = lean_box(v_res_3178_);
return v_r_3179_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object* v_a_3180_, lean_object* v_b_3181_){
_start:
{
lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3193_; uint8_t v___x_3198_; 
v___x_3198_ = lean_is_scalar(v_a_3180_);
if (v___x_3198_ == 0)
{
lean_inc(v_a_3180_);
v___y_3193_ = v_a_3180_;
goto v___jp_3192_;
}
else
{
size_t v___x_3199_; uint64_t v___x_3200_; lean_object* v___x_3201_; 
v___x_3199_ = lean_unbox(v_a_3180_);
v___x_3200_ = lean_usize_to_uint64(v___x_3199_);
v___x_3201_ = l_Lean_Runtime_Big_ofUInt64(v___x_3200_);
v___y_3193_ = v___x_3201_;
goto v___jp_3192_;
}
v___jp_3182_:
{
uint8_t v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; uint8_t v___x_3189_; 
v___x_3185_ = l_Lean_Runtime_Big_cmp(v___y_3183_, v___y_3184_);
lean_dec_ref(v___y_3184_);
lean_dec_ref(v___y_3183_);
v___x_3186_ = lean_box(v___x_3185_);
v___x_3187_ = lean_obj_tag_nat(v___x_3186_);
lean_dec(v___x_3186_);
v___x_3188_ = lean_unsigned_to_nat(2u);
v___x_3189_ = lean_nat_dec_eq(v___x_3187_, v___x_3188_);
if (v___x_3189_ == 0)
{
uint8_t v___x_3190_; 
v___x_3190_ = 1;
return v___x_3190_;
}
else
{
uint8_t v___x_3191_; 
v___x_3191_ = 0;
return v___x_3191_;
}
}
v___jp_3192_:
{
uint8_t v___x_3194_; 
v___x_3194_ = lean_is_scalar(v_b_3181_);
if (v___x_3194_ == 0)
{
lean_inc(v_b_3181_);
v___y_3183_ = v___y_3193_;
v___y_3184_ = v_b_3181_;
goto v___jp_3182_;
}
else
{
size_t v___x_3195_; uint64_t v___x_3196_; lean_object* v___x_3197_; 
v___x_3195_ = lean_unbox(v_b_3181_);
v___x_3196_ = lean_usize_to_uint64(v___x_3195_);
v___x_3197_ = l_Lean_Runtime_Big_ofUInt64(v___x_3196_);
v___y_3183_ = v___y_3193_;
v___y_3184_ = v___x_3197_;
goto v___jp_3182_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLe___boxed(lean_object* v_a_3202_, lean_object* v_b_3203_){
_start:
{
uint8_t v_res_3204_; lean_object* v_r_3205_; 
v_res_3204_ = lean_bignum_nat_big_le(v_a_3202_, v_b_3203_);
lean_dec(v_b_3203_);
lean_dec(v_a_3202_);
v_r_3205_ = lean_box(v_res_3204_);
return v_r_3205_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object* v_a_3206_, lean_object* v_b_3207_){
_start:
{
lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3217_; uint8_t v___x_3222_; 
v___x_3222_ = lean_is_scalar(v_a_3206_);
if (v___x_3222_ == 0)
{
lean_inc(v_a_3206_);
v___y_3217_ = v_a_3206_;
goto v___jp_3216_;
}
else
{
size_t v___x_3223_; uint64_t v___x_3224_; lean_object* v___x_3225_; 
v___x_3223_ = lean_unbox(v_a_3206_);
v___x_3224_ = lean_usize_to_uint64(v___x_3223_);
v___x_3225_ = l_Lean_Runtime_Big_ofUInt64(v___x_3224_);
v___y_3217_ = v___x_3225_;
goto v___jp_3216_;
}
v___jp_3208_:
{
uint8_t v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; uint8_t v___x_3215_; 
v___x_3211_ = l_Lean_Runtime_Big_cmp(v___y_3209_, v___y_3210_);
lean_dec_ref(v___y_3210_);
lean_dec_ref(v___y_3209_);
v___x_3212_ = lean_box(v___x_3211_);
v___x_3213_ = lean_obj_tag_nat(v___x_3212_);
lean_dec(v___x_3212_);
v___x_3214_ = lean_unsigned_to_nat(0u);
v___x_3215_ = lean_nat_dec_eq(v___x_3213_, v___x_3214_);
return v___x_3215_;
}
v___jp_3216_:
{
uint8_t v___x_3218_; 
v___x_3218_ = lean_is_scalar(v_b_3207_);
if (v___x_3218_ == 0)
{
lean_inc(v_b_3207_);
v___y_3209_ = v___y_3217_;
v___y_3210_ = v_b_3207_;
goto v___jp_3208_;
}
else
{
size_t v___x_3219_; uint64_t v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = lean_unbox(v_b_3207_);
v___x_3220_ = lean_usize_to_uint64(v___x_3219_);
v___x_3221_ = l_Lean_Runtime_Big_ofUInt64(v___x_3220_);
v___y_3209_ = v___y_3217_;
v___y_3210_ = v___x_3221_;
goto v___jp_3208_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLt___boxed(lean_object* v_a_3226_, lean_object* v_b_3227_){
_start:
{
uint8_t v_res_3228_; lean_object* v_r_3229_; 
v_res_3228_ = lean_bignum_nat_big_lt(v_a_3226_, v_b_3227_);
lean_dec(v_b_3227_);
lean_dec(v_a_3226_);
v_r_3229_ = lean_box(v_res_3228_);
return v_r_3229_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_land(lean_object* v_a_3230_, lean_object* v_b_3231_){
_start:
{
lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v___y_3249_; uint8_t v___x_3254_; 
v___x_3254_ = lean_is_scalar(v_a_3230_);
if (v___x_3254_ == 0)
{
lean_inc(v_a_3230_);
v___y_3249_ = v_a_3230_;
goto v___jp_3248_;
}
else
{
size_t v___x_3255_; uint64_t v___x_3256_; lean_object* v___x_3257_; 
v___x_3255_ = lean_unbox(v_a_3230_);
v___x_3256_ = lean_usize_to_uint64(v___x_3255_);
v___x_3257_ = l_Lean_Runtime_Big_ofUInt64(v___x_3256_);
v___y_3249_ = v___x_3257_;
goto v___jp_3248_;
}
v___jp_3232_:
{
lean_object* v___x_3235_; size_t v___x_3236_; size_t v___x_3237_; size_t v___x_3238_; size_t v___x_3239_; uint8_t v___x_3240_; 
v___x_3235_ = l_Lean_Runtime_Big_land(v___y_3233_, v___y_3234_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
v___x_3236_ = lean_sarray_size(v___x_3235_);
v___x_3237_ = ((size_t)3ULL);
v___x_3238_ = lean_usize_shift_right(v___x_3236_, v___x_3237_);
v___x_3239_ = ((size_t)1ULL);
v___x_3240_ = lean_usize_dec_le(v___x_3238_, v___x_3239_);
if (v___x_3240_ == 0)
{
return v___x_3235_;
}
else
{
uint64_t v_v_3241_; size_t v___x_3242_; size_t v___x_3243_; uint64_t v___x_3244_; uint8_t v___x_3245_; 
v_v_3241_ = l_Lean_Runtime_Big_low64(v___x_3235_);
v___x_3242_ = ((size_t)18446744073709551615ULL);
v___x_3243_ = lean_usize_shift_right(v___x_3242_, v___x_3239_);
v___x_3244_ = lean_usize_to_uint64(v___x_3243_);
v___x_3245_ = lean_uint64_dec_le(v_v_3241_, v___x_3244_);
if (v___x_3245_ == 0)
{
return v___x_3235_;
}
else
{
size_t v___x_3246_; lean_object* v___x_3247_; 
lean_dec_ref(v___x_3235_);
v___x_3246_ = lean_uint64_to_usize(v_v_3241_);
v___x_3247_ = lean_box(v___x_3246_);
return v___x_3247_;
}
}
}
v___jp_3248_:
{
uint8_t v___x_3250_; 
v___x_3250_ = lean_is_scalar(v_b_3231_);
if (v___x_3250_ == 0)
{
lean_inc(v_b_3231_);
v___y_3233_ = v___y_3249_;
v___y_3234_ = v_b_3231_;
goto v___jp_3232_;
}
else
{
size_t v___x_3251_; uint64_t v___x_3252_; lean_object* v___x_3253_; 
v___x_3251_ = lean_unbox(v_b_3231_);
v___x_3252_ = lean_usize_to_uint64(v___x_3251_);
v___x_3253_ = l_Lean_Runtime_Big_ofUInt64(v___x_3252_);
v___y_3233_ = v___y_3249_;
v___y_3234_ = v___x_3253_;
goto v___jp_3232_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLand___boxed(lean_object* v_a_3258_, lean_object* v_b_3259_){
_start:
{
lean_object* v_res_3260_; 
v_res_3260_ = lean_nat_big_land(v_a_3258_, v_b_3259_);
lean_dec(v_b_3259_);
lean_dec(v_a_3258_);
return v_res_3260_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_lor(lean_object* v_a_3261_, lean_object* v_b_3262_){
_start:
{
lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v___y_3280_; uint8_t v___x_3285_; 
v___x_3285_ = lean_is_scalar(v_a_3261_);
if (v___x_3285_ == 0)
{
lean_inc(v_a_3261_);
v___y_3280_ = v_a_3261_;
goto v___jp_3279_;
}
else
{
size_t v___x_3286_; uint64_t v___x_3287_; lean_object* v___x_3288_; 
v___x_3286_ = lean_unbox(v_a_3261_);
v___x_3287_ = lean_usize_to_uint64(v___x_3286_);
v___x_3288_ = l_Lean_Runtime_Big_ofUInt64(v___x_3287_);
v___y_3280_ = v___x_3288_;
goto v___jp_3279_;
}
v___jp_3263_:
{
lean_object* v___x_3266_; size_t v___x_3267_; size_t v___x_3268_; size_t v___x_3269_; size_t v___x_3270_; uint8_t v___x_3271_; 
v___x_3266_ = l_Lean_Runtime_Big_lor(v___y_3264_, v___y_3265_);
lean_dec_ref(v___y_3265_);
lean_dec_ref(v___y_3264_);
v___x_3267_ = lean_sarray_size(v___x_3266_);
v___x_3268_ = ((size_t)3ULL);
v___x_3269_ = lean_usize_shift_right(v___x_3267_, v___x_3268_);
v___x_3270_ = ((size_t)1ULL);
v___x_3271_ = lean_usize_dec_le(v___x_3269_, v___x_3270_);
if (v___x_3271_ == 0)
{
return v___x_3266_;
}
else
{
uint64_t v_v_3272_; size_t v___x_3273_; size_t v___x_3274_; uint64_t v___x_3275_; uint8_t v___x_3276_; 
v_v_3272_ = l_Lean_Runtime_Big_low64(v___x_3266_);
v___x_3273_ = ((size_t)18446744073709551615ULL);
v___x_3274_ = lean_usize_shift_right(v___x_3273_, v___x_3270_);
v___x_3275_ = lean_usize_to_uint64(v___x_3274_);
v___x_3276_ = lean_uint64_dec_le(v_v_3272_, v___x_3275_);
if (v___x_3276_ == 0)
{
return v___x_3266_;
}
else
{
size_t v___x_3277_; lean_object* v___x_3278_; 
lean_dec_ref(v___x_3266_);
v___x_3277_ = lean_uint64_to_usize(v_v_3272_);
v___x_3278_ = lean_box(v___x_3277_);
return v___x_3278_;
}
}
}
v___jp_3279_:
{
uint8_t v___x_3281_; 
v___x_3281_ = lean_is_scalar(v_b_3262_);
if (v___x_3281_ == 0)
{
lean_inc(v_b_3262_);
v___y_3264_ = v___y_3280_;
v___y_3265_ = v_b_3262_;
goto v___jp_3263_;
}
else
{
size_t v___x_3282_; uint64_t v___x_3283_; lean_object* v___x_3284_; 
v___x_3282_ = lean_unbox(v_b_3262_);
v___x_3283_ = lean_usize_to_uint64(v___x_3282_);
v___x_3284_ = l_Lean_Runtime_Big_ofUInt64(v___x_3283_);
v___y_3264_ = v___y_3280_;
v___y_3265_ = v___x_3284_;
goto v___jp_3263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLor___boxed(lean_object* v_a_3289_, lean_object* v_b_3290_){
_start:
{
lean_object* v_res_3291_; 
v_res_3291_ = lean_nat_big_lor(v_a_3289_, v_b_3290_);
lean_dec(v_b_3290_);
lean_dec(v_a_3289_);
return v_res_3291_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_xor(lean_object* v_a_3292_, lean_object* v_b_3293_){
_start:
{
lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3311_; uint8_t v___x_3316_; 
v___x_3316_ = lean_is_scalar(v_a_3292_);
if (v___x_3316_ == 0)
{
lean_inc(v_a_3292_);
v___y_3311_ = v_a_3292_;
goto v___jp_3310_;
}
else
{
size_t v___x_3317_; uint64_t v___x_3318_; lean_object* v___x_3319_; 
v___x_3317_ = lean_unbox(v_a_3292_);
v___x_3318_ = lean_usize_to_uint64(v___x_3317_);
v___x_3319_ = l_Lean_Runtime_Big_ofUInt64(v___x_3318_);
v___y_3311_ = v___x_3319_;
goto v___jp_3310_;
}
v___jp_3294_:
{
lean_object* v___x_3297_; size_t v___x_3298_; size_t v___x_3299_; size_t v___x_3300_; size_t v___x_3301_; uint8_t v___x_3302_; 
v___x_3297_ = l_Lean_Runtime_Big_xor(v___y_3295_, v___y_3296_);
lean_dec_ref(v___y_3296_);
lean_dec_ref(v___y_3295_);
v___x_3298_ = lean_sarray_size(v___x_3297_);
v___x_3299_ = ((size_t)3ULL);
v___x_3300_ = lean_usize_shift_right(v___x_3298_, v___x_3299_);
v___x_3301_ = ((size_t)1ULL);
v___x_3302_ = lean_usize_dec_le(v___x_3300_, v___x_3301_);
if (v___x_3302_ == 0)
{
return v___x_3297_;
}
else
{
uint64_t v_v_3303_; size_t v___x_3304_; size_t v___x_3305_; uint64_t v___x_3306_; uint8_t v___x_3307_; 
v_v_3303_ = l_Lean_Runtime_Big_low64(v___x_3297_);
v___x_3304_ = ((size_t)18446744073709551615ULL);
v___x_3305_ = lean_usize_shift_right(v___x_3304_, v___x_3301_);
v___x_3306_ = lean_usize_to_uint64(v___x_3305_);
v___x_3307_ = lean_uint64_dec_le(v_v_3303_, v___x_3306_);
if (v___x_3307_ == 0)
{
return v___x_3297_;
}
else
{
size_t v___x_3308_; lean_object* v___x_3309_; 
lean_dec_ref(v___x_3297_);
v___x_3308_ = lean_uint64_to_usize(v_v_3303_);
v___x_3309_ = lean_box(v___x_3308_);
return v___x_3309_;
}
}
}
v___jp_3310_:
{
uint8_t v___x_3312_; 
v___x_3312_ = lean_is_scalar(v_b_3293_);
if (v___x_3312_ == 0)
{
lean_inc(v_b_3293_);
v___y_3295_ = v___y_3311_;
v___y_3296_ = v_b_3293_;
goto v___jp_3294_;
}
else
{
size_t v___x_3313_; uint64_t v___x_3314_; lean_object* v___x_3315_; 
v___x_3313_ = lean_unbox(v_b_3293_);
v___x_3314_ = lean_usize_to_uint64(v___x_3313_);
v___x_3315_ = l_Lean_Runtime_Big_ofUInt64(v___x_3314_);
v___y_3295_ = v___y_3311_;
v___y_3296_ = v___x_3315_;
goto v___jp_3294_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natXor___boxed(lean_object* v_a_3320_, lean_object* v_b_3321_){
_start:
{
lean_object* v_res_3322_; 
v_res_3322_ = lean_nat_big_xor(v_a_3320_, v_b_3321_);
lean_dec(v_b_3321_);
lean_dec(v_a_3320_);
return v_res_3322_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_shiftl(lean_object* v_a_3323_, lean_object* v_b_3324_){
_start:
{
lean_object* v___y_3329_; uint8_t v___y_3345_; uint8_t v___x_3354_; 
v___x_3354_ = lean_is_scalar(v_a_3323_);
if (v___x_3354_ == 0)
{
v___y_3345_ = v___x_3354_;
goto v___jp_3344_;
}
else
{
size_t v___x_3355_; size_t v___x_3356_; uint8_t v___x_3357_; 
v___x_3355_ = lean_unbox(v_a_3323_);
v___x_3356_ = ((size_t)0ULL);
v___x_3357_ = lean_usize_dec_eq(v___x_3355_, v___x_3356_);
if (v___x_3357_ == 0)
{
v___y_3345_ = v___x_3357_;
goto v___jp_3344_;
}
else
{
lean_object* v___x_3358_; 
v___x_3358_ = lean_box(v___x_3356_);
return v___x_3358_;
}
}
v___jp_3325_:
{
uint8_t v___x_3326_; lean_object* v___x_3327_; 
v___x_3326_ = 0;
v___x_3327_ = lean_bignum_panic_exponent_too_big(v___x_3326_);
return v___x_3327_;
}
v___jp_3328_:
{
size_t v___x_3330_; lean_object* v___x_3331_; size_t v___x_3332_; size_t v___x_3333_; size_t v___x_3334_; size_t v___x_3335_; uint8_t v___x_3336_; 
v___x_3330_ = lean_unbox(v_b_3324_);
v___x_3331_ = l_Lean_Runtime_Big_shiftLeft(v___y_3329_, v___x_3330_);
lean_dec_ref(v___y_3329_);
v___x_3332_ = lean_sarray_size(v___x_3331_);
v___x_3333_ = ((size_t)3ULL);
v___x_3334_ = lean_usize_shift_right(v___x_3332_, v___x_3333_);
v___x_3335_ = ((size_t)1ULL);
v___x_3336_ = lean_usize_dec_le(v___x_3334_, v___x_3335_);
if (v___x_3336_ == 0)
{
return v___x_3331_;
}
else
{
uint64_t v_v_3337_; size_t v___x_3338_; size_t v___x_3339_; uint64_t v___x_3340_; uint8_t v___x_3341_; 
v_v_3337_ = l_Lean_Runtime_Big_low64(v___x_3331_);
v___x_3338_ = ((size_t)18446744073709551615ULL);
v___x_3339_ = lean_usize_shift_right(v___x_3338_, v___x_3335_);
v___x_3340_ = lean_usize_to_uint64(v___x_3339_);
v___x_3341_ = lean_uint64_dec_le(v_v_3337_, v___x_3340_);
if (v___x_3341_ == 0)
{
return v___x_3331_;
}
else
{
size_t v___x_3342_; lean_object* v___x_3343_; 
lean_dec_ref(v___x_3331_);
v___x_3342_ = lean_uint64_to_usize(v_v_3337_);
v___x_3343_ = lean_box(v___x_3342_);
return v___x_3343_;
}
}
}
v___jp_3344_:
{
uint8_t v___x_3346_; 
v___x_3346_ = lean_is_scalar(v_b_3324_);
if (v___x_3346_ == 0)
{
goto v___jp_3325_;
}
else
{
if (v___y_3345_ == 0)
{
size_t v___x_3347_; size_t v___x_3348_; uint8_t v___x_3349_; 
v___x_3347_ = ((size_t)4294967295ULL);
v___x_3348_ = lean_unbox(v_b_3324_);
v___x_3349_ = lean_usize_dec_lt(v___x_3347_, v___x_3348_);
if (v___x_3349_ == 0)
{
uint8_t v___x_3350_; 
v___x_3350_ = lean_is_scalar(v_a_3323_);
if (v___x_3350_ == 0)
{
lean_inc(v_a_3323_);
v___y_3329_ = v_a_3323_;
goto v___jp_3328_;
}
else
{
size_t v___x_3351_; uint64_t v___x_3352_; lean_object* v___x_3353_; 
v___x_3351_ = lean_unbox(v_a_3323_);
v___x_3352_ = lean_usize_to_uint64(v___x_3351_);
v___x_3353_ = l_Lean_Runtime_Big_ofUInt64(v___x_3352_);
v___y_3329_ = v___x_3353_;
goto v___jp_3328_;
}
}
else
{
goto v___jp_3325_;
}
}
else
{
goto v___jp_3325_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natShiftLeft___boxed(lean_object* v_a_3359_, lean_object* v_b_3360_){
_start:
{
lean_object* v_res_3361_; 
v_res_3361_ = lean_nat_big_shiftl(v_a_3359_, v_b_3360_);
lean_dec(v_b_3360_);
lean_dec(v_a_3359_);
return v_res_3361_;
}
}
LEAN_EXPORT lean_object* lean_nat_big_shiftr(lean_object* v_a_3362_, lean_object* v_b_3363_){
_start:
{
lean_object* v___y_3365_; uint8_t v___x_3380_; 
v___x_3380_ = lean_is_scalar(v_b_3363_);
if (v___x_3380_ == 0)
{
size_t v___x_3381_; lean_object* v___x_3382_; 
v___x_3381_ = ((size_t)0ULL);
v___x_3382_ = lean_box(v___x_3381_);
return v___x_3382_;
}
else
{
uint8_t v___x_3383_; 
v___x_3383_ = lean_is_scalar(v_a_3362_);
if (v___x_3383_ == 0)
{
lean_inc(v_a_3362_);
v___y_3365_ = v_a_3362_;
goto v___jp_3364_;
}
else
{
size_t v___x_3384_; uint64_t v___x_3385_; lean_object* v___x_3386_; 
v___x_3384_ = lean_unbox(v_a_3362_);
v___x_3385_ = lean_usize_to_uint64(v___x_3384_);
v___x_3386_ = l_Lean_Runtime_Big_ofUInt64(v___x_3385_);
v___y_3365_ = v___x_3386_;
goto v___jp_3364_;
}
}
v___jp_3364_:
{
size_t v___x_3366_; lean_object* v___x_3367_; size_t v___x_3368_; size_t v___x_3369_; size_t v___x_3370_; size_t v___x_3371_; uint8_t v___x_3372_; 
v___x_3366_ = lean_unbox(v_b_3363_);
v___x_3367_ = l_Lean_Runtime_Big_shiftRight(v___y_3365_, v___x_3366_);
lean_dec_ref(v___y_3365_);
v___x_3368_ = lean_sarray_size(v___x_3367_);
v___x_3369_ = ((size_t)3ULL);
v___x_3370_ = lean_usize_shift_right(v___x_3368_, v___x_3369_);
v___x_3371_ = ((size_t)1ULL);
v___x_3372_ = lean_usize_dec_le(v___x_3370_, v___x_3371_);
if (v___x_3372_ == 0)
{
return v___x_3367_;
}
else
{
uint64_t v_v_3373_; size_t v___x_3374_; size_t v___x_3375_; uint64_t v___x_3376_; uint8_t v___x_3377_; 
v_v_3373_ = l_Lean_Runtime_Big_low64(v___x_3367_);
v___x_3374_ = ((size_t)18446744073709551615ULL);
v___x_3375_ = lean_usize_shift_right(v___x_3374_, v___x_3371_);
v___x_3376_ = lean_usize_to_uint64(v___x_3375_);
v___x_3377_ = lean_uint64_dec_le(v_v_3373_, v___x_3376_);
if (v___x_3377_ == 0)
{
return v___x_3367_;
}
else
{
size_t v___x_3378_; lean_object* v___x_3379_; 
lean_dec_ref(v___x_3367_);
v___x_3378_ = lean_uint64_to_usize(v_v_3373_);
v___x_3379_ = lean_box(v___x_3378_);
return v___x_3379_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natShiftRight___boxed(lean_object* v_a_3387_, lean_object* v_b_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = lean_nat_big_shiftr(v_a_3387_, v_b_3388_);
lean_dec(v_b_3388_);
lean_dec(v_a_3387_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* lean_nat_pow(lean_object* v_a_3390_, lean_object* v_b_3391_){
_start:
{
uint8_t v___x_3400_; 
v___x_3400_ = lean_is_scalar(v_b_3391_);
if (v___x_3400_ == 0)
{
goto v___jp_3395_;
}
else
{
size_t v___x_3401_; size_t v___x_3402_; size_t v___y_3404_; size_t v___y_3405_; lean_object* v___y_3422_; lean_object* v___y_3437_; uint8_t v___x_3452_; 
v___x_3401_ = ((size_t)4294967295ULL);
v___x_3402_ = lean_unbox(v_b_3391_);
v___x_3452_ = lean_usize_dec_lt(v___x_3401_, v___x_3402_);
if (v___x_3452_ == 0)
{
uint8_t v___x_3453_; 
v___x_3453_ = lean_is_scalar(v_a_3390_);
if (v___x_3453_ == 0)
{
lean_inc(v_a_3390_);
v___y_3437_ = v_a_3390_;
goto v___jp_3436_;
}
else
{
size_t v___x_3454_; uint64_t v___x_3455_; lean_object* v___x_3456_; 
v___x_3454_ = lean_unbox(v_a_3390_);
v___x_3455_ = lean_usize_to_uint64(v___x_3454_);
v___x_3456_ = l_Lean_Runtime_Big_ofUInt64(v___x_3455_);
v___y_3437_ = v___x_3456_;
goto v___jp_3436_;
}
}
else
{
goto v___jp_3395_;
}
v___jp_3403_:
{
uint64_t v___x_3406_; lean_object* v___x_3407_; size_t v___x_3408_; lean_object* v___x_3409_; size_t v___x_3410_; size_t v___x_3411_; size_t v___x_3412_; uint8_t v___x_3413_; 
v___x_3406_ = 1ULL;
v___x_3407_ = l_Lean_Runtime_Big_ofUInt64(v___x_3406_);
v___x_3408_ = lean_usize_mul(v___y_3405_, v___x_3402_);
v___x_3409_ = l_Lean_Runtime_Big_shiftLeft(v___x_3407_, v___x_3408_);
lean_dec_ref(v___x_3407_);
v___x_3410_ = lean_sarray_size(v___x_3409_);
v___x_3411_ = lean_usize_shift_right(v___x_3410_, v___y_3404_);
v___x_3412_ = ((size_t)1ULL);
v___x_3413_ = lean_usize_dec_le(v___x_3411_, v___x_3412_);
if (v___x_3413_ == 0)
{
return v___x_3409_;
}
else
{
uint64_t v_v_3414_; size_t v___x_3415_; size_t v___x_3416_; uint64_t v___x_3417_; uint8_t v___x_3418_; 
v_v_3414_ = l_Lean_Runtime_Big_low64(v___x_3409_);
v___x_3415_ = ((size_t)18446744073709551615ULL);
v___x_3416_ = lean_usize_shift_right(v___x_3415_, v___x_3412_);
v___x_3417_ = lean_usize_to_uint64(v___x_3416_);
v___x_3418_ = lean_uint64_dec_le(v_v_3414_, v___x_3417_);
if (v___x_3418_ == 0)
{
return v___x_3409_;
}
else
{
size_t v___x_3419_; lean_object* v___x_3420_; 
lean_dec_ref(v___x_3409_);
v___x_3419_ = lean_uint64_to_usize(v_v_3414_);
v___x_3420_ = lean_box(v___x_3419_);
return v___x_3420_;
}
}
}
v___jp_3421_:
{
lean_object* v___x_3423_; size_t v___x_3424_; size_t v___x_3425_; size_t v___x_3426_; size_t v___x_3427_; uint8_t v___x_3428_; 
v___x_3423_ = l_Lean_Runtime_Big_pow(v___y_3422_, v___x_3402_);
v___x_3424_ = lean_sarray_size(v___x_3423_);
v___x_3425_ = ((size_t)3ULL);
v___x_3426_ = lean_usize_shift_right(v___x_3424_, v___x_3425_);
v___x_3427_ = ((size_t)1ULL);
v___x_3428_ = lean_usize_dec_le(v___x_3426_, v___x_3427_);
if (v___x_3428_ == 0)
{
return v___x_3423_;
}
else
{
uint64_t v_v_3429_; size_t v___x_3430_; size_t v___x_3431_; uint64_t v___x_3432_; uint8_t v___x_3433_; 
v_v_3429_ = l_Lean_Runtime_Big_low64(v___x_3423_);
v___x_3430_ = ((size_t)18446744073709551615ULL);
v___x_3431_ = lean_usize_shift_right(v___x_3430_, v___x_3427_);
v___x_3432_ = lean_usize_to_uint64(v___x_3431_);
v___x_3433_ = lean_uint64_dec_le(v_v_3429_, v___x_3432_);
if (v___x_3433_ == 0)
{
return v___x_3423_;
}
else
{
size_t v___x_3434_; lean_object* v___x_3435_; 
lean_dec_ref(v___x_3423_);
v___x_3434_ = lean_uint64_to_usize(v_v_3429_);
v___x_3435_ = lean_box(v___x_3434_);
return v___x_3435_;
}
}
}
v___jp_3436_:
{
size_t v___x_3438_; size_t v___x_3439_; size_t v___x_3440_; size_t v___x_3441_; uint8_t v___x_3442_; 
v___x_3438_ = lean_sarray_size(v___y_3437_);
v___x_3439_ = ((size_t)3ULL);
v___x_3440_ = lean_usize_shift_right(v___x_3438_, v___x_3439_);
v___x_3441_ = ((size_t)0ULL);
v___x_3442_ = lean_usize_dec_eq(v___x_3440_, v___x_3441_);
if (v___x_3442_ == 0)
{
size_t v___x_3443_; size_t v___x_3444_; uint8_t v___x_3445_; 
v___x_3443_ = l_Lean_Runtime_Big_trailingZeros(v___y_3437_);
v___x_3444_ = l_Lean_Runtime_Big_log2(v___y_3437_);
v___x_3445_ = lean_usize_dec_eq(v___x_3443_, v___x_3444_);
if (v___x_3445_ == 0)
{
v___y_3422_ = v___y_3437_;
goto v___jp_3421_;
}
else
{
uint8_t v___x_3446_; 
lean_dec_ref(v___y_3437_);
v___x_3446_ = lean_usize_dec_eq(v___x_3444_, v___x_3441_);
if (v___x_3446_ == 0)
{
size_t v___x_3447_; size_t v___x_3448_; uint8_t v___x_3449_; 
v___x_3447_ = ((size_t)18446744073709551615ULL);
v___x_3448_ = lean_usize_div(v___x_3447_, v___x_3444_);
v___x_3449_ = lean_usize_dec_lt(v___x_3448_, v___x_3402_);
if (v___x_3449_ == 0)
{
v___y_3404_ = v___x_3439_;
v___y_3405_ = v___x_3444_;
goto v___jp_3403_;
}
else
{
uint8_t v___x_3450_; lean_object* v___x_3451_; 
v___x_3450_ = 1;
v___x_3451_ = lean_bignum_panic_exponent_too_big(v___x_3450_);
return v___x_3451_;
}
}
else
{
v___y_3404_ = v___x_3439_;
v___y_3405_ = v___x_3444_;
goto v___jp_3403_;
}
}
}
else
{
v___y_3422_ = v___y_3437_;
goto v___jp_3421_;
}
}
}
v___jp_3392_:
{
uint8_t v___x_3393_; lean_object* v___x_3394_; 
v___x_3393_ = 1;
v___x_3394_ = lean_bignum_panic_exponent_too_big(v___x_3393_);
return v___x_3394_;
}
v___jp_3395_:
{
uint8_t v___x_3396_; 
v___x_3396_ = lean_is_scalar(v_a_3390_);
if (v___x_3396_ == 0)
{
goto v___jp_3392_;
}
else
{
size_t v___x_3397_; size_t v___x_3398_; uint8_t v___x_3399_; 
v___x_3397_ = lean_unbox(v_a_3390_);
v___x_3398_ = ((size_t)1ULL);
v___x_3399_ = lean_usize_dec_le(v___x_3397_, v___x_3398_);
if (v___x_3399_ == 0)
{
goto v___jp_3392_;
}
else
{
lean_inc(v_a_3390_);
return v_a_3390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natPow___boxed(lean_object* v_a_3457_, lean_object* v_b_3458_){
_start:
{
lean_object* v_res_3459_; 
v_res_3459_ = lean_nat_pow(v_a_3457_, v_b_3458_);
lean_dec(v_b_3458_);
lean_dec(v_a_3457_);
return v_res_3459_;
}
}
LEAN_EXPORT lean_object* lean_nat_powmod(lean_object* v_b_3460_, lean_object* v_e_3461_, lean_object* v_m_3462_){
_start:
{
lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3481_; lean_object* v___y_3482_; lean_object* v___y_3488_; uint8_t v___x_3505_; 
v___x_3505_ = lean_is_scalar(v_m_3462_);
if (v___x_3505_ == 0)
{
goto v___jp_3498_;
}
else
{
size_t v___x_3506_; size_t v___x_3507_; uint8_t v___x_3508_; 
v___x_3506_ = lean_unbox(v_m_3462_);
v___x_3507_ = ((size_t)0ULL);
v___x_3508_ = lean_usize_dec_eq(v___x_3506_, v___x_3507_);
if (v___x_3508_ == 0)
{
goto v___jp_3498_;
}
else
{
lean_object* v___x_3509_; 
v___x_3509_ = lean_nat_pow(v_b_3460_, v_e_3461_);
return v___x_3509_;
}
}
v___jp_3463_:
{
lean_object* v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; size_t v___x_3470_; size_t v___x_3471_; uint8_t v___x_3472_; 
v___x_3467_ = l_Lean_Runtime_Big_powMod(v___y_3465_, v___y_3464_, v___y_3466_);
lean_dec_ref(v___y_3464_);
v___x_3468_ = lean_sarray_size(v___x_3467_);
v___x_3469_ = ((size_t)3ULL);
v___x_3470_ = lean_usize_shift_right(v___x_3468_, v___x_3469_);
v___x_3471_ = ((size_t)1ULL);
v___x_3472_ = lean_usize_dec_le(v___x_3470_, v___x_3471_);
if (v___x_3472_ == 0)
{
return v___x_3467_;
}
else
{
uint64_t v_v_3473_; size_t v___x_3474_; size_t v___x_3475_; uint64_t v___x_3476_; uint8_t v___x_3477_; 
v_v_3473_ = l_Lean_Runtime_Big_low64(v___x_3467_);
v___x_3474_ = ((size_t)18446744073709551615ULL);
v___x_3475_ = lean_usize_shift_right(v___x_3474_, v___x_3471_);
v___x_3476_ = lean_usize_to_uint64(v___x_3475_);
v___x_3477_ = lean_uint64_dec_le(v_v_3473_, v___x_3476_);
if (v___x_3477_ == 0)
{
return v___x_3467_;
}
else
{
size_t v___x_3478_; lean_object* v___x_3479_; 
lean_dec_ref(v___x_3467_);
v___x_3478_ = lean_uint64_to_usize(v_v_3473_);
v___x_3479_ = lean_box(v___x_3478_);
return v___x_3479_;
}
}
}
v___jp_3480_:
{
uint8_t v___x_3483_; 
v___x_3483_ = lean_is_scalar(v_m_3462_);
if (v___x_3483_ == 0)
{
lean_inc(v_m_3462_);
v___y_3464_ = v___y_3482_;
v___y_3465_ = v___y_3481_;
v___y_3466_ = v_m_3462_;
goto v___jp_3463_;
}
else
{
size_t v___x_3484_; uint64_t v___x_3485_; lean_object* v___x_3486_; 
v___x_3484_ = lean_unbox(v_m_3462_);
v___x_3485_ = lean_usize_to_uint64(v___x_3484_);
v___x_3486_ = l_Lean_Runtime_Big_ofUInt64(v___x_3485_);
v___y_3464_ = v___y_3482_;
v___y_3465_ = v___y_3481_;
v___y_3466_ = v___x_3486_;
goto v___jp_3463_;
}
}
v___jp_3487_:
{
uint8_t v___x_3489_; 
v___x_3489_ = lean_is_scalar(v_e_3461_);
if (v___x_3489_ == 0)
{
lean_inc(v_e_3461_);
v___y_3481_ = v___y_3488_;
v___y_3482_ = v_e_3461_;
goto v___jp_3480_;
}
else
{
size_t v___x_3490_; uint64_t v___x_3491_; lean_object* v___x_3492_; 
v___x_3490_ = lean_unbox(v_e_3461_);
v___x_3491_ = lean_usize_to_uint64(v___x_3490_);
v___x_3492_ = l_Lean_Runtime_Big_ofUInt64(v___x_3491_);
v___y_3481_ = v___y_3488_;
v___y_3482_ = v___x_3492_;
goto v___jp_3480_;
}
}
v___jp_3493_:
{
uint8_t v___x_3494_; 
v___x_3494_ = lean_is_scalar(v_b_3460_);
if (v___x_3494_ == 0)
{
lean_inc(v_b_3460_);
v___y_3488_ = v_b_3460_;
goto v___jp_3487_;
}
else
{
size_t v___x_3495_; uint64_t v___x_3496_; lean_object* v___x_3497_; 
v___x_3495_ = lean_unbox(v_b_3460_);
v___x_3496_ = lean_usize_to_uint64(v___x_3495_);
v___x_3497_ = l_Lean_Runtime_Big_ofUInt64(v___x_3496_);
v___y_3488_ = v___x_3497_;
goto v___jp_3487_;
}
}
v___jp_3498_:
{
uint8_t v___x_3499_; 
v___x_3499_ = lean_is_scalar(v_m_3462_);
if (v___x_3499_ == 0)
{
goto v___jp_3493_;
}
else
{
size_t v___x_3500_; size_t v___x_3501_; uint8_t v___x_3502_; 
v___x_3500_ = lean_unbox(v_m_3462_);
v___x_3501_ = ((size_t)1ULL);
v___x_3502_ = lean_usize_dec_eq(v___x_3500_, v___x_3501_);
if (v___x_3502_ == 0)
{
goto v___jp_3493_;
}
else
{
size_t v___x_3503_; lean_object* v___x_3504_; 
v___x_3503_ = ((size_t)0ULL);
v___x_3504_ = lean_box(v___x_3503_);
return v___x_3504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natPowMod___boxed(lean_object* v_b_3510_, lean_object* v_e_3511_, lean_object* v_m_3512_){
_start:
{
lean_object* v_res_3513_; 
v_res_3513_ = lean_nat_powmod(v_b_3510_, v_e_3511_, v_m_3512_);
lean_dec(v_m_3512_);
lean_dec(v_e_3511_);
lean_dec(v_b_3510_);
return v_res_3513_;
}
}
LEAN_EXPORT lean_object* lean_nat_gcd(lean_object* v_a_3514_, lean_object* v_b_3515_){
_start:
{
lean_object* v___y_3517_; lean_object* v___y_3518_; lean_object* v___y_3533_; uint8_t v___x_3543_; 
v___x_3543_ = lean_is_scalar(v_a_3514_);
if (v___x_3543_ == 0)
{
goto v___jp_3538_;
}
else
{
uint8_t v___x_3544_; 
v___x_3544_ = lean_is_scalar(v_b_3515_);
if (v___x_3544_ == 0)
{
goto v___jp_3538_;
}
else
{
size_t v___x_3545_; size_t v___x_3546_; size_t v___x_3547_; lean_object* v___x_3548_; 
v___x_3545_ = lean_unbox(v_a_3514_);
v___x_3546_ = lean_unbox(v_b_3515_);
v___x_3547_ = l_Lean_Runtime_gcdUSize(v___x_3545_, v___x_3546_);
v___x_3548_ = lean_box(v___x_3547_);
return v___x_3548_;
}
}
v___jp_3516_:
{
lean_object* v___x_3519_; size_t v___x_3520_; size_t v___x_3521_; size_t v___x_3522_; size_t v___x_3523_; uint8_t v___x_3524_; 
v___x_3519_ = l_Lean_Runtime_Big_gcd(v___y_3517_, v___y_3518_);
v___x_3520_ = lean_sarray_size(v___x_3519_);
v___x_3521_ = ((size_t)3ULL);
v___x_3522_ = lean_usize_shift_right(v___x_3520_, v___x_3521_);
v___x_3523_ = ((size_t)1ULL);
v___x_3524_ = lean_usize_dec_le(v___x_3522_, v___x_3523_);
if (v___x_3524_ == 0)
{
return v___x_3519_;
}
else
{
uint64_t v_v_3525_; size_t v___x_3526_; size_t v___x_3527_; uint64_t v___x_3528_; uint8_t v___x_3529_; 
v_v_3525_ = l_Lean_Runtime_Big_low64(v___x_3519_);
v___x_3526_ = ((size_t)18446744073709551615ULL);
v___x_3527_ = lean_usize_shift_right(v___x_3526_, v___x_3523_);
v___x_3528_ = lean_usize_to_uint64(v___x_3527_);
v___x_3529_ = lean_uint64_dec_le(v_v_3525_, v___x_3528_);
if (v___x_3529_ == 0)
{
return v___x_3519_;
}
else
{
size_t v___x_3530_; lean_object* v___x_3531_; 
lean_dec_ref(v___x_3519_);
v___x_3530_ = lean_uint64_to_usize(v_v_3525_);
v___x_3531_ = lean_box(v___x_3530_);
return v___x_3531_;
}
}
}
v___jp_3532_:
{
uint8_t v___x_3534_; 
v___x_3534_ = lean_is_scalar(v_b_3515_);
if (v___x_3534_ == 0)
{
lean_inc(v_b_3515_);
v___y_3517_ = v___y_3533_;
v___y_3518_ = v_b_3515_;
goto v___jp_3516_;
}
else
{
size_t v___x_3535_; uint64_t v___x_3536_; lean_object* v___x_3537_; 
v___x_3535_ = lean_unbox(v_b_3515_);
v___x_3536_ = lean_usize_to_uint64(v___x_3535_);
v___x_3537_ = l_Lean_Runtime_Big_ofUInt64(v___x_3536_);
v___y_3517_ = v___y_3533_;
v___y_3518_ = v___x_3537_;
goto v___jp_3516_;
}
}
v___jp_3538_:
{
uint8_t v___x_3539_; 
v___x_3539_ = lean_is_scalar(v_a_3514_);
if (v___x_3539_ == 0)
{
lean_inc(v_a_3514_);
v___y_3533_ = v_a_3514_;
goto v___jp_3532_;
}
else
{
size_t v___x_3540_; uint64_t v___x_3541_; lean_object* v___x_3542_; 
v___x_3540_ = lean_unbox(v_a_3514_);
v___x_3541_ = lean_usize_to_uint64(v___x_3540_);
v___x_3542_ = l_Lean_Runtime_Big_ofUInt64(v___x_3541_);
v___y_3533_ = v___x_3542_;
goto v___jp_3532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natGcd___boxed(lean_object* v_a_3549_, lean_object* v_b_3550_){
_start:
{
lean_object* v_res_3551_; 
v_res_3551_ = lean_nat_gcd(v_a_3549_, v_b_3550_);
lean_dec(v_b_3550_);
lean_dec(v_a_3549_);
return v_res_3551_;
}
}
LEAN_EXPORT lean_object* lean_nat_log2(lean_object* v_a_3552_){
_start:
{
uint8_t v___x_3553_; 
v___x_3553_ = lean_is_scalar(v_a_3552_);
if (v___x_3553_ == 0)
{
size_t v___x_3554_; lean_object* v___x_3555_; 
v___x_3554_ = l_Lean_Runtime_Big_log2(v_a_3552_);
v___x_3555_ = lean_usize_to_nat(v___x_3554_);
return v___x_3555_;
}
else
{
size_t v___x_3556_; size_t v___x_3557_; lean_object* v___x_3558_; 
v___x_3556_ = lean_unbox(v_a_3552_);
v___x_3557_ = l_Lean_Runtime_log2USize(v___x_3556_);
v___x_3558_ = lean_box(v___x_3557_);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natLog2___boxed(lean_object* v_a_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = lean_nat_log2(v_a_3559_);
lean_dec(v_a_3559_);
return v_res_3560_;
}
}
LEAN_EXPORT size_t lean_nat_size_in_bytes(lean_object* v_a_3561_){
_start:
{
uint8_t v___x_3562_; 
v___x_3562_ = lean_is_scalar(v_a_3561_);
if (v___x_3562_ == 0)
{
size_t v___x_3563_; 
v___x_3563_ = lean_sarray_size(v_a_3561_);
return v___x_3563_;
}
else
{
lean_object* v___x_3564_; lean_object* v___x_3565_; uint8_t v___x_3566_; 
v___x_3564_ = l_System_Platform_numBits;
v___x_3565_ = lean_unsigned_to_nat(64u);
v___x_3566_ = lean_nat_dec_eq(v___x_3564_, v___x_3565_);
if (v___x_3566_ == 0)
{
size_t v___x_3567_; 
v___x_3567_ = ((size_t)4ULL);
return v___x_3567_;
}
else
{
size_t v___x_3568_; 
v___x_3568_ = ((size_t)8ULL);
return v___x_3568_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natSizeInBytes___boxed(lean_object* v_a_3569_){
_start:
{
size_t v_res_3570_; lean_object* v_r_3571_; 
v_res_3570_ = lean_nat_size_in_bytes(v_a_3569_);
lean_dec(v_a_3569_);
v_r_3571_ = lean_box_usize(v_res_3570_);
return v_r_3571_;
}
}
LEAN_EXPORT lean_object* lean_nat_trailing_zeros(lean_object* v_a_3572_){
_start:
{
uint8_t v___x_3573_; 
v___x_3573_ = lean_is_scalar(v_a_3572_);
if (v___x_3573_ == 0)
{
size_t v___x_3574_; lean_object* v___x_3575_; 
v___x_3574_ = l_Lean_Runtime_Big_trailingZeros(v_a_3572_);
v___x_3575_ = lean_usize_to_nat(v___x_3574_);
return v___x_3575_;
}
else
{
size_t v___x_3576_; size_t v___x_3577_; size_t v___x_3578_; size_t v___x_3579_; size_t v___x_3580_; lean_object* v___x_3581_; 
v___x_3576_ = lean_unbox(v_a_3572_);
v___x_3577_ = ((size_t)0ULL);
v___x_3578_ = lean_usize_sub(v___x_3577_, v___x_3576_);
v___x_3579_ = lean_usize_land(v___x_3576_, v___x_3578_);
v___x_3580_ = l_Lean_Runtime_log2USize(v___x_3579_);
v___x_3581_ = lean_box(v___x_3580_);
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_natTrailingZeros___boxed(lean_object* v_a_3582_){
_start:
{
lean_object* v_res_3583_; 
v_res_3583_ = lean_nat_trailing_zeros(v_a_3582_);
lean_dec(v_a_3582_);
return v_res_3583_;
}
}
LEAN_EXPORT lean_object* lean_int_trailing_zeros(lean_object* v_a_3584_){
_start:
{
uint32_t v___y_3586_; uint8_t v___x_3594_; 
v___x_3594_ = lean_is_scalar(v_a_3584_);
if (v___x_3594_ == 0)
{
size_t v___x_3595_; lean_object* v___x_3596_; 
v___x_3595_ = l_Lean_Runtime_Big_trailingZeros(v_a_3584_);
v___x_3596_ = lean_usize_to_nat(v___x_3595_);
return v___x_3596_;
}
else
{
size_t v___x_3597_; uint32_t v_v_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; uint8_t v___x_3601_; 
v___x_3597_ = lean_unbox(v_a_3584_);
v_v_3598_ = lean_usize_to_uint32(v___x_3597_);
v___x_3599_ = l_System_Platform_numBits;
v___x_3600_ = lean_unsigned_to_nat(64u);
v___x_3601_ = lean_nat_dec_eq(v___x_3599_, v___x_3600_);
if (v___x_3601_ == 0)
{
uint32_t v___x_3602_; uint32_t v___x_3603_; uint32_t v___x_3604_; uint8_t v___x_3605_; 
v___x_3602_ = 1073741824;
v___x_3603_ = lean_uint32_land(v_v_3598_, v___x_3602_);
v___x_3604_ = 0;
v___x_3605_ = lean_uint32_dec_eq(v___x_3603_, v___x_3604_);
if (v___x_3605_ == 0)
{
uint32_t v___x_3606_; uint32_t v___x_3607_; 
v___x_3606_ = 2147483648;
v___x_3607_ = lean_uint32_lor(v_v_3598_, v___x_3606_);
v___y_3586_ = v___x_3607_;
goto v___jp_3585_;
}
else
{
v___y_3586_ = v_v_3598_;
goto v___jp_3585_;
}
}
else
{
v___y_3586_ = v_v_3598_;
goto v___jp_3585_;
}
}
v___jp_3585_:
{
uint64_t v_v_3587_; uint64_t v___x_3588_; uint64_t v___x_3589_; uint64_t v___x_3590_; uint64_t v___x_3591_; size_t v___x_3592_; lean_object* v___x_3593_; 
v_v_3587_ = lean_int32_to_int64(v___y_3586_);
v___x_3588_ = 0ULL;
v___x_3589_ = lean_uint64_sub(v___x_3588_, v_v_3587_);
v___x_3590_ = lean_uint64_land(v_v_3587_, v___x_3589_);
v___x_3591_ = lean_uint64_log2(v___x_3590_);
v___x_3592_ = lean_uint64_to_usize(v___x_3591_);
v___x_3593_ = lean_box(v___x_3592_);
return v___x_3593_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intTrailingZeros___boxed(lean_object* v_a_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = lean_int_trailing_zeros(v_a_3608_);
lean_dec(v_a_3608_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object* v_a_3610_){
_start:
{
size_t v___x_3611_; size_t v___x_3612_; size_t v___x_3613_; size_t v___x_3614_; uint8_t v___x_3615_; 
v___x_3611_ = lean_sarray_size(v_a_3610_);
v___x_3612_ = ((size_t)3ULL);
v___x_3613_ = lean_usize_shift_right(v___x_3611_, v___x_3612_);
v___x_3614_ = ((size_t)1ULL);
v___x_3615_ = lean_usize_dec_le(v___x_3613_, v___x_3614_);
if (v___x_3615_ == 0)
{
return v_a_3610_;
}
else
{
uint64_t v_v_3616_; size_t v___x_3617_; size_t v___x_3618_; uint64_t v___x_3619_; uint8_t v___x_3620_; 
v_v_3616_ = l_Lean_Runtime_Big_low64(v_a_3610_);
v___x_3617_ = ((size_t)18446744073709551615ULL);
v___x_3618_ = lean_usize_shift_right(v___x_3617_, v___x_3614_);
v___x_3619_ = lean_usize_to_uint64(v___x_3618_);
v___x_3620_ = lean_uint64_dec_le(v_v_3616_, v___x_3619_);
if (v___x_3620_ == 0)
{
return v_a_3610_;
}
else
{
size_t v___x_3621_; lean_object* v___x_3622_; 
lean_dec(v_a_3610_);
v___x_3621_ = lean_uint64_to_usize(v_v_3616_);
v___x_3622_ = lean_box(v___x_3621_);
return v___x_3622_;
}
}
}
}
LEAN_EXPORT lean_object* lean_int_big_neg(lean_object* v_a_3623_){
_start:
{
lean_object* v_mag_3625_; lean_object* v_mag_3629_; uint32_t v___y_3633_; uint8_t v___x_3642_; 
v___x_3642_ = lean_is_scalar(v_a_3623_);
if (v___x_3642_ == 0)
{
size_t v___x_3643_; size_t v___x_3644_; size_t v___x_3645_; size_t v___x_3646_; uint8_t v___x_3647_; 
v___x_3643_ = lean_sarray_size(v_a_3623_);
v___x_3644_ = ((size_t)7ULL);
v___x_3645_ = lean_usize_land(v___x_3643_, v___x_3644_);
v___x_3646_ = ((size_t)1ULL);
v___x_3647_ = lean_usize_dec_eq(v___x_3645_, v___x_3646_);
if (v___x_3647_ == 0)
{
lean_inc(v_a_3623_);
v_mag_3629_ = v_a_3623_;
goto v___jp_3628_;
}
else
{
lean_inc(v_a_3623_);
v_mag_3625_ = v_a_3623_;
goto v___jp_3624_;
}
}
else
{
size_t v___x_3648_; uint32_t v_v_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; uint8_t v___x_3652_; 
v___x_3648_ = lean_unbox(v_a_3623_);
v_v_3649_ = lean_usize_to_uint32(v___x_3648_);
v___x_3650_ = l_System_Platform_numBits;
v___x_3651_ = lean_unsigned_to_nat(64u);
v___x_3652_ = lean_nat_dec_eq(v___x_3650_, v___x_3651_);
if (v___x_3652_ == 0)
{
uint32_t v___x_3653_; uint32_t v___x_3654_; uint32_t v___x_3655_; uint8_t v___x_3656_; 
v___x_3653_ = 1073741824;
v___x_3654_ = lean_uint32_land(v_v_3649_, v___x_3653_);
v___x_3655_ = 0;
v___x_3656_ = lean_uint32_dec_eq(v___x_3654_, v___x_3655_);
if (v___x_3656_ == 0)
{
uint32_t v___x_3657_; uint32_t v___x_3658_; 
v___x_3657_ = 2147483648;
v___x_3658_ = lean_uint32_lor(v_v_3649_, v___x_3657_);
v___y_3633_ = v___x_3658_;
goto v___jp_3632_;
}
else
{
v___y_3633_ = v_v_3649_;
goto v___jp_3632_;
}
}
else
{
v___y_3633_ = v_v_3649_;
goto v___jp_3632_;
}
}
v___jp_3624_:
{
uint8_t v___x_3626_; lean_object* v___x_3627_; 
v___x_3626_ = 0;
v___x_3627_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3626_, v_mag_3625_);
return v___x_3627_;
}
v___jp_3628_:
{
uint8_t v___x_3630_; lean_object* v___x_3631_; 
v___x_3630_ = 1;
v___x_3631_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3630_, v_mag_3629_);
return v___x_3631_;
}
v___jp_3632_:
{
uint64_t v___x_3634_; lean_object* v___x_3635_; uint64_t v___x_3636_; uint8_t v___x_3637_; 
v___x_3634_ = lean_int32_to_int64(v___y_3633_);
v___x_3635_ = lean_unsigned_to_nat(0u);
v___x_3636_ = lean_int64_of_nat(v___x_3635_);
v___x_3637_ = lean_int64_dec_lt(v___x_3634_, v___x_3636_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; 
v___x_3638_ = l_Lean_Runtime_Big_ofUInt64(v___x_3634_);
v_mag_3629_ = v___x_3638_;
goto v___jp_3628_;
}
else
{
uint64_t v___x_3639_; uint64_t v___x_3640_; lean_object* v___x_3641_; 
v___x_3639_ = 0ULL;
v___x_3640_ = lean_uint64_sub(v___x_3639_, v___x_3634_);
v___x_3641_ = l_Lean_Runtime_Big_ofUInt64(v___x_3640_);
v_mag_3625_ = v___x_3641_;
goto v___jp_3624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intNeg___boxed(lean_object* v_a_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = lean_int_big_neg(v_a_3659_);
lean_dec(v_a_3659_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* lean_int_big_add(lean_object* v_a_3661_, lean_object* v_b_3662_){
_start:
{
lean_object* v___y_3664_; uint8_t v___y_3665_; lean_object* v___y_3666_; uint8_t v___y_3667_; lean_object* v___y_3678_; uint8_t v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3684_; uint8_t v___y_3685_; uint8_t v_isNeg_3686_; lean_object* v_mag_3687_; lean_object* v___y_3689_; uint8_t v___y_3690_; uint8_t v_isNeg_3691_; lean_object* v_mag_3692_; uint8_t v___y_3694_; lean_object* v___y_3695_; uint8_t v___y_3696_; uint32_t v___y_3697_; uint8_t v_isNeg_3707_; lean_object* v_mag_3708_; uint8_t v___x_3726_; uint32_t v___y_3728_; 
v___x_3726_ = lean_is_scalar(v_a_3661_);
if (v___x_3726_ == 0)
{
size_t v___x_3737_; size_t v___x_3738_; size_t v___x_3739_; size_t v___x_3740_; uint8_t v___x_3741_; 
v___x_3737_ = lean_sarray_size(v_a_3661_);
v___x_3738_ = ((size_t)7ULL);
v___x_3739_ = lean_usize_land(v___x_3737_, v___x_3738_);
v___x_3740_ = ((size_t)1ULL);
v___x_3741_ = lean_usize_dec_eq(v___x_3739_, v___x_3740_);
lean_inc(v_a_3661_);
v_isNeg_3707_ = v___x_3741_;
v_mag_3708_ = v_a_3661_;
goto v___jp_3706_;
}
else
{
size_t v___x_3742_; uint32_t v_v_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; uint8_t v___x_3746_; 
v___x_3742_ = lean_unbox(v_a_3661_);
v_v_3743_ = lean_usize_to_uint32(v___x_3742_);
v___x_3744_ = l_System_Platform_numBits;
v___x_3745_ = lean_unsigned_to_nat(64u);
v___x_3746_ = lean_nat_dec_eq(v___x_3744_, v___x_3745_);
if (v___x_3746_ == 0)
{
uint32_t v___x_3747_; uint32_t v___x_3748_; uint32_t v___x_3749_; uint8_t v___x_3750_; 
v___x_3747_ = 1073741824;
v___x_3748_ = lean_uint32_land(v_v_3743_, v___x_3747_);
v___x_3749_ = 0;
v___x_3750_ = lean_uint32_dec_eq(v___x_3748_, v___x_3749_);
if (v___x_3750_ == 0)
{
uint32_t v___x_3751_; uint32_t v___x_3752_; 
v___x_3751_ = 2147483648;
v___x_3752_ = lean_uint32_lor(v_v_3743_, v___x_3751_);
v___y_3728_ = v___x_3752_;
goto v___jp_3727_;
}
else
{
v___y_3728_ = v_v_3743_;
goto v___jp_3727_;
}
}
else
{
v___y_3728_ = v_v_3743_;
goto v___jp_3727_;
}
}
v___jp_3663_:
{
uint8_t v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; uint8_t v___x_3672_; 
v___x_3668_ = l_Lean_Runtime_Big_cmp(v___y_3664_, v___y_3666_);
v___x_3669_ = lean_box(v___x_3668_);
v___x_3670_ = lean_obj_tag_nat(v___x_3669_);
lean_dec(v___x_3669_);
v___x_3671_ = lean_unsigned_to_nat(0u);
v___x_3672_ = lean_nat_dec_eq(v___x_3670_, v___x_3671_);
if (v___x_3672_ == 0)
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = l_Lean_Runtime_Big_sub(v___y_3664_, v___y_3666_);
lean_dec_ref(v___y_3666_);
lean_dec_ref(v___y_3664_);
v___x_3674_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3665_, v___x_3673_);
return v___x_3674_;
}
else
{
lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3675_ = l_Lean_Runtime_Big_sub(v___y_3666_, v___y_3664_);
lean_dec_ref(v___y_3664_);
lean_dec_ref(v___y_3666_);
v___x_3676_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3667_, v___x_3675_);
return v___x_3676_;
}
}
v___jp_3677_:
{
lean_object* v___x_3681_; lean_object* v___x_3682_; 
v___x_3681_ = l_Lean_Runtime_Big_add(v___y_3678_, v___y_3680_);
lean_dec_ref(v___y_3680_);
lean_dec_ref(v___y_3678_);
v___x_3682_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3679_, v___x_3681_);
return v___x_3682_;
}
v___jp_3683_:
{
if (v___y_3685_ == 0)
{
v___y_3678_ = v___y_3684_;
v___y_3679_ = v___y_3685_;
v___y_3680_ = v_mag_3687_;
goto v___jp_3677_;
}
else
{
v___y_3664_ = v___y_3684_;
v___y_3665_ = v___y_3685_;
v___y_3666_ = v_mag_3687_;
v___y_3667_ = v_isNeg_3686_;
goto v___jp_3663_;
}
}
v___jp_3688_:
{
if (v_isNeg_3691_ == 0)
{
v___y_3684_ = v___y_3689_;
v___y_3685_ = v___y_3690_;
v_isNeg_3686_ = v_isNeg_3691_;
v_mag_3687_ = v_mag_3692_;
goto v___jp_3683_;
}
else
{
if (v___y_3690_ == 0)
{
v___y_3664_ = v___y_3689_;
v___y_3665_ = v___y_3690_;
v___y_3666_ = v_mag_3692_;
v___y_3667_ = v_isNeg_3691_;
goto v___jp_3663_;
}
else
{
v___y_3678_ = v___y_3689_;
v___y_3679_ = v___y_3690_;
v___y_3680_ = v_mag_3692_;
goto v___jp_3677_;
}
}
}
v___jp_3693_:
{
uint64_t v___x_3698_; lean_object* v___x_3699_; uint64_t v___x_3700_; uint8_t v___x_3701_; 
v___x_3698_ = lean_int32_to_int64(v___y_3697_);
v___x_3699_ = lean_unsigned_to_nat(0u);
v___x_3700_ = lean_int64_of_nat(v___x_3699_);
v___x_3701_ = lean_int64_dec_lt(v___x_3698_, v___x_3700_);
if (v___x_3701_ == 0)
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Lean_Runtime_Big_ofUInt64(v___x_3698_);
v___y_3684_ = v___y_3695_;
v___y_3685_ = v___y_3696_;
v_isNeg_3686_ = v___x_3701_;
v_mag_3687_ = v___x_3702_;
goto v___jp_3683_;
}
else
{
uint64_t v___x_3703_; uint64_t v___x_3704_; lean_object* v___x_3705_; 
v___x_3703_ = 0ULL;
v___x_3704_ = lean_uint64_sub(v___x_3703_, v___x_3698_);
v___x_3705_ = l_Lean_Runtime_Big_ofUInt64(v___x_3704_);
v___y_3689_ = v___y_3695_;
v___y_3690_ = v___y_3696_;
v_isNeg_3691_ = v___y_3694_;
v_mag_3692_ = v___x_3705_;
goto v___jp_3688_;
}
}
v___jp_3706_:
{
uint8_t v___x_3709_; 
v___x_3709_ = lean_is_scalar(v_b_3662_);
if (v___x_3709_ == 0)
{
size_t v___x_3710_; size_t v___x_3711_; size_t v___x_3712_; size_t v___x_3713_; uint8_t v___x_3714_; 
v___x_3710_ = lean_sarray_size(v_b_3662_);
v___x_3711_ = ((size_t)7ULL);
v___x_3712_ = lean_usize_land(v___x_3710_, v___x_3711_);
v___x_3713_ = ((size_t)1ULL);
v___x_3714_ = lean_usize_dec_eq(v___x_3712_, v___x_3713_);
lean_inc(v_b_3662_);
v___y_3689_ = v_mag_3708_;
v___y_3690_ = v_isNeg_3707_;
v_isNeg_3691_ = v___x_3714_;
v_mag_3692_ = v_b_3662_;
goto v___jp_3688_;
}
else
{
size_t v___x_3715_; uint32_t v_v_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; uint8_t v___x_3719_; 
v___x_3715_ = lean_unbox(v_b_3662_);
v_v_3716_ = lean_usize_to_uint32(v___x_3715_);
v___x_3717_ = l_System_Platform_numBits;
v___x_3718_ = lean_unsigned_to_nat(64u);
v___x_3719_ = lean_nat_dec_eq(v___x_3717_, v___x_3718_);
if (v___x_3719_ == 0)
{
uint32_t v___x_3720_; uint32_t v___x_3721_; uint32_t v___x_3722_; uint8_t v___x_3723_; 
v___x_3720_ = 1073741824;
v___x_3721_ = lean_uint32_land(v_v_3716_, v___x_3720_);
v___x_3722_ = 0;
v___x_3723_ = lean_uint32_dec_eq(v___x_3721_, v___x_3722_);
if (v___x_3723_ == 0)
{
uint32_t v___x_3724_; uint32_t v___x_3725_; 
v___x_3724_ = 2147483648;
v___x_3725_ = lean_uint32_lor(v_v_3716_, v___x_3724_);
v___y_3694_ = v___x_3709_;
v___y_3695_ = v_mag_3708_;
v___y_3696_ = v_isNeg_3707_;
v___y_3697_ = v___x_3725_;
goto v___jp_3693_;
}
else
{
v___y_3694_ = v___x_3709_;
v___y_3695_ = v_mag_3708_;
v___y_3696_ = v_isNeg_3707_;
v___y_3697_ = v_v_3716_;
goto v___jp_3693_;
}
}
else
{
v___y_3694_ = v___x_3709_;
v___y_3695_ = v_mag_3708_;
v___y_3696_ = v_isNeg_3707_;
v___y_3697_ = v_v_3716_;
goto v___jp_3693_;
}
}
}
v___jp_3727_:
{
uint64_t v___x_3729_; lean_object* v___x_3730_; uint64_t v___x_3731_; uint8_t v___x_3732_; 
v___x_3729_ = lean_int32_to_int64(v___y_3728_);
v___x_3730_ = lean_unsigned_to_nat(0u);
v___x_3731_ = lean_int64_of_nat(v___x_3730_);
v___x_3732_ = lean_int64_dec_lt(v___x_3729_, v___x_3731_);
if (v___x_3732_ == 0)
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Lean_Runtime_Big_ofUInt64(v___x_3729_);
v_isNeg_3707_ = v___x_3732_;
v_mag_3708_ = v___x_3733_;
goto v___jp_3706_;
}
else
{
uint64_t v___x_3734_; uint64_t v___x_3735_; lean_object* v___x_3736_; 
v___x_3734_ = 0ULL;
v___x_3735_ = lean_uint64_sub(v___x_3734_, v___x_3729_);
v___x_3736_ = l_Lean_Runtime_Big_ofUInt64(v___x_3735_);
v_isNeg_3707_ = v___x_3726_;
v_mag_3708_ = v___x_3736_;
goto v___jp_3706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intAdd___boxed(lean_object* v_a_3753_, lean_object* v_b_3754_){
_start:
{
lean_object* v_res_3755_; 
v_res_3755_ = lean_int_big_add(v_a_3753_, v_b_3754_);
lean_dec(v_b_3754_);
lean_dec(v_a_3753_);
return v_res_3755_;
}
}
LEAN_EXPORT lean_object* lean_int_big_sub(lean_object* v_a_3756_, lean_object* v_b_3757_){
_start:
{
lean_object* v___y_3759_; uint8_t v___y_3760_; uint8_t v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3773_; uint8_t v___y_3774_; lean_object* v___y_3775_; uint8_t v___y_3779_; lean_object* v___y_3780_; lean_object* v_mag_3781_; uint8_t v___y_3784_; lean_object* v___y_3785_; uint8_t v_isNeg_3786_; lean_object* v_mag_3787_; uint8_t v___y_3790_; uint8_t v___y_3791_; lean_object* v___y_3792_; uint32_t v___y_3793_; uint8_t v_isNeg_3803_; lean_object* v_mag_3804_; uint8_t v___x_3822_; uint32_t v___y_3824_; 
v___x_3822_ = lean_is_scalar(v_a_3756_);
if (v___x_3822_ == 0)
{
size_t v___x_3833_; size_t v___x_3834_; size_t v___x_3835_; size_t v___x_3836_; uint8_t v___x_3837_; 
v___x_3833_ = lean_sarray_size(v_a_3756_);
v___x_3834_ = ((size_t)7ULL);
v___x_3835_ = lean_usize_land(v___x_3833_, v___x_3834_);
v___x_3836_ = ((size_t)1ULL);
v___x_3837_ = lean_usize_dec_eq(v___x_3835_, v___x_3836_);
lean_inc(v_a_3756_);
v_isNeg_3803_ = v___x_3837_;
v_mag_3804_ = v_a_3756_;
goto v___jp_3802_;
}
else
{
size_t v___x_3838_; uint32_t v_v_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; uint8_t v___x_3842_; 
v___x_3838_ = lean_unbox(v_a_3756_);
v_v_3839_ = lean_usize_to_uint32(v___x_3838_);
v___x_3840_ = l_System_Platform_numBits;
v___x_3841_ = lean_unsigned_to_nat(64u);
v___x_3842_ = lean_nat_dec_eq(v___x_3840_, v___x_3841_);
if (v___x_3842_ == 0)
{
uint32_t v___x_3843_; uint32_t v___x_3844_; uint32_t v___x_3845_; uint8_t v___x_3846_; 
v___x_3843_ = 1073741824;
v___x_3844_ = lean_uint32_land(v_v_3839_, v___x_3843_);
v___x_3845_ = 0;
v___x_3846_ = lean_uint32_dec_eq(v___x_3844_, v___x_3845_);
if (v___x_3846_ == 0)
{
uint32_t v___x_3847_; uint32_t v___x_3848_; 
v___x_3847_ = 2147483648;
v___x_3848_ = lean_uint32_lor(v_v_3839_, v___x_3847_);
v___y_3824_ = v___x_3848_;
goto v___jp_3823_;
}
else
{
v___y_3824_ = v_v_3839_;
goto v___jp_3823_;
}
}
else
{
v___y_3824_ = v_v_3839_;
goto v___jp_3823_;
}
}
v___jp_3758_:
{
uint8_t v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; uint8_t v___x_3767_; 
v___x_3763_ = l_Lean_Runtime_Big_cmp(v___y_3762_, v___y_3759_);
v___x_3764_ = lean_box(v___x_3763_);
v___x_3765_ = lean_obj_tag_nat(v___x_3764_);
lean_dec(v___x_3764_);
v___x_3766_ = lean_unsigned_to_nat(0u);
v___x_3767_ = lean_nat_dec_eq(v___x_3765_, v___x_3766_);
if (v___x_3767_ == 0)
{
lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3768_ = l_Lean_Runtime_Big_sub(v___y_3762_, v___y_3759_);
lean_dec_ref(v___y_3759_);
lean_dec_ref(v___y_3762_);
v___x_3769_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3761_, v___x_3768_);
return v___x_3769_;
}
else
{
lean_object* v___x_3770_; lean_object* v___x_3771_; 
v___x_3770_ = l_Lean_Runtime_Big_sub(v___y_3759_, v___y_3762_);
lean_dec_ref(v___y_3762_);
lean_dec_ref(v___y_3759_);
v___x_3771_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3760_, v___x_3770_);
return v___x_3771_;
}
}
v___jp_3772_:
{
lean_object* v___x_3776_; lean_object* v___x_3777_; 
v___x_3776_ = l_Lean_Runtime_Big_add(v___y_3775_, v___y_3773_);
lean_dec_ref(v___y_3773_);
lean_dec_ref(v___y_3775_);
v___x_3777_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3774_, v___x_3776_);
return v___x_3777_;
}
v___jp_3778_:
{
if (v___y_3779_ == 0)
{
uint8_t v___x_3782_; 
v___x_3782_ = 1;
v___y_3759_ = v_mag_3781_;
v___y_3760_ = v___x_3782_;
v___y_3761_ = v___y_3779_;
v___y_3762_ = v___y_3780_;
goto v___jp_3758_;
}
else
{
v___y_3773_ = v_mag_3781_;
v___y_3774_ = v___y_3779_;
v___y_3775_ = v___y_3780_;
goto v___jp_3772_;
}
}
v___jp_3783_:
{
if (v_isNeg_3786_ == 0)
{
v___y_3779_ = v___y_3784_;
v___y_3780_ = v___y_3785_;
v_mag_3781_ = v_mag_3787_;
goto v___jp_3778_;
}
else
{
if (v___y_3784_ == 0)
{
v___y_3773_ = v_mag_3787_;
v___y_3774_ = v___y_3784_;
v___y_3775_ = v___y_3785_;
goto v___jp_3772_;
}
else
{
uint8_t v___x_3788_; 
v___x_3788_ = 0;
v___y_3759_ = v_mag_3787_;
v___y_3760_ = v___x_3788_;
v___y_3761_ = v___y_3784_;
v___y_3762_ = v___y_3785_;
goto v___jp_3758_;
}
}
}
v___jp_3789_:
{
uint64_t v___x_3794_; lean_object* v___x_3795_; uint64_t v___x_3796_; uint8_t v___x_3797_; 
v___x_3794_ = lean_int32_to_int64(v___y_3793_);
v___x_3795_ = lean_unsigned_to_nat(0u);
v___x_3796_ = lean_int64_of_nat(v___x_3795_);
v___x_3797_ = lean_int64_dec_lt(v___x_3794_, v___x_3796_);
if (v___x_3797_ == 0)
{
lean_object* v___x_3798_; 
v___x_3798_ = l_Lean_Runtime_Big_ofUInt64(v___x_3794_);
v___y_3779_ = v___y_3791_;
v___y_3780_ = v___y_3792_;
v_mag_3781_ = v___x_3798_;
goto v___jp_3778_;
}
else
{
uint64_t v___x_3799_; uint64_t v___x_3800_; lean_object* v___x_3801_; 
v___x_3799_ = 0ULL;
v___x_3800_ = lean_uint64_sub(v___x_3799_, v___x_3794_);
v___x_3801_ = l_Lean_Runtime_Big_ofUInt64(v___x_3800_);
v___y_3784_ = v___y_3791_;
v___y_3785_ = v___y_3792_;
v_isNeg_3786_ = v___y_3790_;
v_mag_3787_ = v___x_3801_;
goto v___jp_3783_;
}
}
v___jp_3802_:
{
uint8_t v___x_3805_; 
v___x_3805_ = lean_is_scalar(v_b_3757_);
if (v___x_3805_ == 0)
{
size_t v___x_3806_; size_t v___x_3807_; size_t v___x_3808_; size_t v___x_3809_; uint8_t v___x_3810_; 
v___x_3806_ = lean_sarray_size(v_b_3757_);
v___x_3807_ = ((size_t)7ULL);
v___x_3808_ = lean_usize_land(v___x_3806_, v___x_3807_);
v___x_3809_ = ((size_t)1ULL);
v___x_3810_ = lean_usize_dec_eq(v___x_3808_, v___x_3809_);
lean_inc(v_b_3757_);
v___y_3784_ = v_isNeg_3803_;
v___y_3785_ = v_mag_3804_;
v_isNeg_3786_ = v___x_3810_;
v_mag_3787_ = v_b_3757_;
goto v___jp_3783_;
}
else
{
size_t v___x_3811_; uint32_t v_v_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; uint8_t v___x_3815_; 
v___x_3811_ = lean_unbox(v_b_3757_);
v_v_3812_ = lean_usize_to_uint32(v___x_3811_);
v___x_3813_ = l_System_Platform_numBits;
v___x_3814_ = lean_unsigned_to_nat(64u);
v___x_3815_ = lean_nat_dec_eq(v___x_3813_, v___x_3814_);
if (v___x_3815_ == 0)
{
uint32_t v___x_3816_; uint32_t v___x_3817_; uint32_t v___x_3818_; uint8_t v___x_3819_; 
v___x_3816_ = 1073741824;
v___x_3817_ = lean_uint32_land(v_v_3812_, v___x_3816_);
v___x_3818_ = 0;
v___x_3819_ = lean_uint32_dec_eq(v___x_3817_, v___x_3818_);
if (v___x_3819_ == 0)
{
uint32_t v___x_3820_; uint32_t v___x_3821_; 
v___x_3820_ = 2147483648;
v___x_3821_ = lean_uint32_lor(v_v_3812_, v___x_3820_);
v___y_3790_ = v___x_3805_;
v___y_3791_ = v_isNeg_3803_;
v___y_3792_ = v_mag_3804_;
v___y_3793_ = v___x_3821_;
goto v___jp_3789_;
}
else
{
v___y_3790_ = v___x_3805_;
v___y_3791_ = v_isNeg_3803_;
v___y_3792_ = v_mag_3804_;
v___y_3793_ = v_v_3812_;
goto v___jp_3789_;
}
}
else
{
v___y_3790_ = v___x_3805_;
v___y_3791_ = v_isNeg_3803_;
v___y_3792_ = v_mag_3804_;
v___y_3793_ = v_v_3812_;
goto v___jp_3789_;
}
}
}
v___jp_3823_:
{
uint64_t v___x_3825_; lean_object* v___x_3826_; uint64_t v___x_3827_; uint8_t v___x_3828_; 
v___x_3825_ = lean_int32_to_int64(v___y_3824_);
v___x_3826_ = lean_unsigned_to_nat(0u);
v___x_3827_ = lean_int64_of_nat(v___x_3826_);
v___x_3828_ = lean_int64_dec_lt(v___x_3825_, v___x_3827_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Lean_Runtime_Big_ofUInt64(v___x_3825_);
v_isNeg_3803_ = v___x_3828_;
v_mag_3804_ = v___x_3829_;
goto v___jp_3802_;
}
else
{
uint64_t v___x_3830_; uint64_t v___x_3831_; lean_object* v___x_3832_; 
v___x_3830_ = 0ULL;
v___x_3831_ = lean_uint64_sub(v___x_3830_, v___x_3825_);
v___x_3832_ = l_Lean_Runtime_Big_ofUInt64(v___x_3831_);
v_isNeg_3803_ = v___x_3822_;
v_mag_3804_ = v___x_3832_;
goto v___jp_3802_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intSub___boxed(lean_object* v_a_3849_, lean_object* v_b_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = lean_int_big_sub(v_a_3849_, v_b_3850_);
lean_dec(v_b_3850_);
lean_dec(v_a_3849_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* lean_int_big_mul(lean_object* v_a_3852_, lean_object* v_b_3853_){
_start:
{
lean_object* v___y_3855_; lean_object* v___y_3859_; uint8_t v___y_3863_; lean_object* v___y_3864_; lean_object* v_mag_3865_; uint8_t v___y_3868_; lean_object* v___y_3869_; uint8_t v_isNeg_3870_; lean_object* v_mag_3871_; uint8_t v___y_3874_; lean_object* v___y_3875_; uint8_t v___y_3876_; uint32_t v___y_3877_; uint8_t v_isNeg_3887_; lean_object* v_mag_3888_; uint8_t v___x_3906_; uint32_t v___y_3908_; 
v___x_3906_ = lean_is_scalar(v_a_3852_);
if (v___x_3906_ == 0)
{
size_t v___x_3917_; size_t v___x_3918_; size_t v___x_3919_; size_t v___x_3920_; uint8_t v___x_3921_; 
v___x_3917_ = lean_sarray_size(v_a_3852_);
v___x_3918_ = ((size_t)7ULL);
v___x_3919_ = lean_usize_land(v___x_3917_, v___x_3918_);
v___x_3920_ = ((size_t)1ULL);
v___x_3921_ = lean_usize_dec_eq(v___x_3919_, v___x_3920_);
lean_inc(v_a_3852_);
v_isNeg_3887_ = v___x_3921_;
v_mag_3888_ = v_a_3852_;
goto v___jp_3886_;
}
else
{
size_t v___x_3922_; uint32_t v_v_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; 
v___x_3922_ = lean_unbox(v_a_3852_);
v_v_3923_ = lean_usize_to_uint32(v___x_3922_);
v___x_3924_ = l_System_Platform_numBits;
v___x_3925_ = lean_unsigned_to_nat(64u);
v___x_3926_ = lean_nat_dec_eq(v___x_3924_, v___x_3925_);
if (v___x_3926_ == 0)
{
uint32_t v___x_3927_; uint32_t v___x_3928_; uint32_t v___x_3929_; uint8_t v___x_3930_; 
v___x_3927_ = 1073741824;
v___x_3928_ = lean_uint32_land(v_v_3923_, v___x_3927_);
v___x_3929_ = 0;
v___x_3930_ = lean_uint32_dec_eq(v___x_3928_, v___x_3929_);
if (v___x_3930_ == 0)
{
uint32_t v___x_3931_; uint32_t v___x_3932_; 
v___x_3931_ = 2147483648;
v___x_3932_ = lean_uint32_lor(v_v_3923_, v___x_3931_);
v___y_3908_ = v___x_3932_;
goto v___jp_3907_;
}
else
{
v___y_3908_ = v_v_3923_;
goto v___jp_3907_;
}
}
else
{
v___y_3908_ = v_v_3923_;
goto v___jp_3907_;
}
}
v___jp_3854_:
{
uint8_t v___x_3856_; lean_object* v___x_3857_; 
v___x_3856_ = 1;
v___x_3857_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3856_, v___y_3855_);
return v___x_3857_;
}
v___jp_3858_:
{
uint8_t v___x_3860_; lean_object* v___x_3861_; 
v___x_3860_ = 0;
v___x_3861_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_3860_, v___y_3859_);
return v___x_3861_;
}
v___jp_3862_:
{
lean_object* v___x_3866_; 
v___x_3866_ = l_Lean_Runtime_Big_mul(v___y_3864_, v_mag_3865_);
lean_dec_ref(v_mag_3865_);
lean_dec_ref(v___y_3864_);
if (v___y_3863_ == 0)
{
v___y_3859_ = v___x_3866_;
goto v___jp_3858_;
}
else
{
v___y_3855_ = v___x_3866_;
goto v___jp_3854_;
}
}
v___jp_3867_:
{
if (v_isNeg_3870_ == 0)
{
v___y_3863_ = v___y_3868_;
v___y_3864_ = v___y_3869_;
v_mag_3865_ = v_mag_3871_;
goto v___jp_3862_;
}
else
{
lean_object* v___x_3872_; 
v___x_3872_ = l_Lean_Runtime_Big_mul(v___y_3869_, v_mag_3871_);
lean_dec_ref(v_mag_3871_);
lean_dec_ref(v___y_3869_);
if (v___y_3868_ == 0)
{
v___y_3855_ = v___x_3872_;
goto v___jp_3854_;
}
else
{
v___y_3859_ = v___x_3872_;
goto v___jp_3858_;
}
}
}
v___jp_3873_:
{
uint64_t v___x_3878_; lean_object* v___x_3879_; uint64_t v___x_3880_; uint8_t v___x_3881_; 
v___x_3878_ = lean_int32_to_int64(v___y_3877_);
v___x_3879_ = lean_unsigned_to_nat(0u);
v___x_3880_ = lean_int64_of_nat(v___x_3879_);
v___x_3881_ = lean_int64_dec_lt(v___x_3878_, v___x_3880_);
if (v___x_3881_ == 0)
{
lean_object* v___x_3882_; 
v___x_3882_ = l_Lean_Runtime_Big_ofUInt64(v___x_3878_);
v___y_3863_ = v___y_3874_;
v___y_3864_ = v___y_3875_;
v_mag_3865_ = v___x_3882_;
goto v___jp_3862_;
}
else
{
uint64_t v___x_3883_; uint64_t v___x_3884_; lean_object* v___x_3885_; 
v___x_3883_ = 0ULL;
v___x_3884_ = lean_uint64_sub(v___x_3883_, v___x_3878_);
v___x_3885_ = l_Lean_Runtime_Big_ofUInt64(v___x_3884_);
v___y_3868_ = v___y_3874_;
v___y_3869_ = v___y_3875_;
v_isNeg_3870_ = v___y_3876_;
v_mag_3871_ = v___x_3885_;
goto v___jp_3867_;
}
}
v___jp_3886_:
{
uint8_t v___x_3889_; 
v___x_3889_ = lean_is_scalar(v_b_3853_);
if (v___x_3889_ == 0)
{
size_t v___x_3890_; size_t v___x_3891_; size_t v___x_3892_; size_t v___x_3893_; uint8_t v___x_3894_; 
v___x_3890_ = lean_sarray_size(v_b_3853_);
v___x_3891_ = ((size_t)7ULL);
v___x_3892_ = lean_usize_land(v___x_3890_, v___x_3891_);
v___x_3893_ = ((size_t)1ULL);
v___x_3894_ = lean_usize_dec_eq(v___x_3892_, v___x_3893_);
lean_inc(v_b_3853_);
v___y_3868_ = v_isNeg_3887_;
v___y_3869_ = v_mag_3888_;
v_isNeg_3870_ = v___x_3894_;
v_mag_3871_ = v_b_3853_;
goto v___jp_3867_;
}
else
{
size_t v___x_3895_; uint32_t v_v_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; uint8_t v___x_3899_; 
v___x_3895_ = lean_unbox(v_b_3853_);
v_v_3896_ = lean_usize_to_uint32(v___x_3895_);
v___x_3897_ = l_System_Platform_numBits;
v___x_3898_ = lean_unsigned_to_nat(64u);
v___x_3899_ = lean_nat_dec_eq(v___x_3897_, v___x_3898_);
if (v___x_3899_ == 0)
{
uint32_t v___x_3900_; uint32_t v___x_3901_; uint32_t v___x_3902_; uint8_t v___x_3903_; 
v___x_3900_ = 1073741824;
v___x_3901_ = lean_uint32_land(v_v_3896_, v___x_3900_);
v___x_3902_ = 0;
v___x_3903_ = lean_uint32_dec_eq(v___x_3901_, v___x_3902_);
if (v___x_3903_ == 0)
{
uint32_t v___x_3904_; uint32_t v___x_3905_; 
v___x_3904_ = 2147483648;
v___x_3905_ = lean_uint32_lor(v_v_3896_, v___x_3904_);
v___y_3874_ = v_isNeg_3887_;
v___y_3875_ = v_mag_3888_;
v___y_3876_ = v___x_3889_;
v___y_3877_ = v___x_3905_;
goto v___jp_3873_;
}
else
{
v___y_3874_ = v_isNeg_3887_;
v___y_3875_ = v_mag_3888_;
v___y_3876_ = v___x_3889_;
v___y_3877_ = v_v_3896_;
goto v___jp_3873_;
}
}
else
{
v___y_3874_ = v_isNeg_3887_;
v___y_3875_ = v_mag_3888_;
v___y_3876_ = v___x_3889_;
v___y_3877_ = v_v_3896_;
goto v___jp_3873_;
}
}
}
v___jp_3907_:
{
uint64_t v___x_3909_; lean_object* v___x_3910_; uint64_t v___x_3911_; uint8_t v___x_3912_; 
v___x_3909_ = lean_int32_to_int64(v___y_3908_);
v___x_3910_ = lean_unsigned_to_nat(0u);
v___x_3911_ = lean_int64_of_nat(v___x_3910_);
v___x_3912_ = lean_int64_dec_lt(v___x_3909_, v___x_3911_);
if (v___x_3912_ == 0)
{
lean_object* v___x_3913_; 
v___x_3913_ = l_Lean_Runtime_Big_ofUInt64(v___x_3909_);
v_isNeg_3887_ = v___x_3912_;
v_mag_3888_ = v___x_3913_;
goto v___jp_3886_;
}
else
{
uint64_t v___x_3914_; uint64_t v___x_3915_; lean_object* v___x_3916_; 
v___x_3914_ = 0ULL;
v___x_3915_ = lean_uint64_sub(v___x_3914_, v___x_3909_);
v___x_3916_ = l_Lean_Runtime_Big_ofUInt64(v___x_3915_);
v_isNeg_3887_ = v___x_3906_;
v_mag_3888_ = v___x_3916_;
goto v___jp_3886_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intMul___boxed(lean_object* v_a_3933_, lean_object* v_b_3934_){
_start:
{
lean_object* v_res_3935_; 
v_res_3935_ = lean_int_big_mul(v_a_3933_, v_b_3934_);
lean_dec(v_b_3934_);
lean_dec(v_a_3933_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* lean_int_big_div(lean_object* v_a_3936_, lean_object* v_b_3937_){
_start:
{
lean_object* v___y_3939_; uint8_t v___y_3940_; lean_object* v___y_3944_; lean_object* v___y_3947_; uint8_t v___y_3950_; lean_object* v___y_3951_; lean_object* v_mag_3952_; uint8_t v___y_3955_; lean_object* v___y_3956_; uint8_t v_isNeg_3957_; lean_object* v_mag_3958_; uint8_t v___y_3961_; uint8_t v___y_3962_; lean_object* v___y_3963_; uint32_t v___y_3964_; uint8_t v_isNeg_3974_; lean_object* v_mag_3975_; uint8_t v___x_3993_; uint32_t v___y_3995_; 
v___x_3993_ = lean_is_scalar(v_a_3936_);
if (v___x_3993_ == 0)
{
size_t v___x_4004_; size_t v___x_4005_; size_t v___x_4006_; size_t v___x_4007_; uint8_t v___x_4008_; 
v___x_4004_ = lean_sarray_size(v_a_3936_);
v___x_4005_ = ((size_t)7ULL);
v___x_4006_ = lean_usize_land(v___x_4004_, v___x_4005_);
v___x_4007_ = ((size_t)1ULL);
v___x_4008_ = lean_usize_dec_eq(v___x_4006_, v___x_4007_);
lean_inc(v_a_3936_);
v_isNeg_3974_ = v___x_4008_;
v_mag_3975_ = v_a_3936_;
goto v___jp_3973_;
}
else
{
size_t v___x_4009_; uint32_t v_v_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; uint8_t v___x_4013_; 
v___x_4009_ = lean_unbox(v_a_3936_);
v_v_4010_ = lean_usize_to_uint32(v___x_4009_);
v___x_4011_ = l_System_Platform_numBits;
v___x_4012_ = lean_unsigned_to_nat(64u);
v___x_4013_ = lean_nat_dec_eq(v___x_4011_, v___x_4012_);
if (v___x_4013_ == 0)
{
uint32_t v___x_4014_; uint32_t v___x_4015_; uint32_t v___x_4016_; uint8_t v___x_4017_; 
v___x_4014_ = 1073741824;
v___x_4015_ = lean_uint32_land(v_v_4010_, v___x_4014_);
v___x_4016_ = 0;
v___x_4017_ = lean_uint32_dec_eq(v___x_4015_, v___x_4016_);
if (v___x_4017_ == 0)
{
uint32_t v___x_4018_; uint32_t v___x_4019_; 
v___x_4018_ = 2147483648;
v___x_4019_ = lean_uint32_lor(v_v_4010_, v___x_4018_);
v___y_3995_ = v___x_4019_;
goto v___jp_3994_;
}
else
{
v___y_3995_ = v_v_4010_;
goto v___jp_3994_;
}
}
else
{
v___y_3995_ = v_v_4010_;
goto v___jp_3994_;
}
}
v___jp_3938_:
{
lean_object* v_fst_3941_; lean_object* v___x_3942_; 
v_fst_3941_ = lean_ctor_get(v___y_3939_, 0);
lean_inc(v_fst_3941_);
lean_dec_ref(v___y_3939_);
v___x_3942_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_3940_, v_fst_3941_);
return v___x_3942_;
}
v___jp_3943_:
{
uint8_t v___x_3945_; 
v___x_3945_ = 1;
v___y_3939_ = v___y_3944_;
v___y_3940_ = v___x_3945_;
goto v___jp_3938_;
}
v___jp_3946_:
{
uint8_t v___x_3948_; 
v___x_3948_ = 0;
v___y_3939_ = v___y_3947_;
v___y_3940_ = v___x_3948_;
goto v___jp_3938_;
}
v___jp_3949_:
{
lean_object* v___x_3953_; 
v___x_3953_ = l_Lean_Runtime_Big_divMod(v___y_3951_, v_mag_3952_);
if (v___y_3950_ == 0)
{
v___y_3947_ = v___x_3953_;
goto v___jp_3946_;
}
else
{
v___y_3944_ = v___x_3953_;
goto v___jp_3943_;
}
}
v___jp_3954_:
{
if (v_isNeg_3957_ == 0)
{
v___y_3950_ = v___y_3955_;
v___y_3951_ = v___y_3956_;
v_mag_3952_ = v_mag_3958_;
goto v___jp_3949_;
}
else
{
lean_object* v___x_3959_; 
v___x_3959_ = l_Lean_Runtime_Big_divMod(v___y_3956_, v_mag_3958_);
if (v___y_3955_ == 0)
{
v___y_3944_ = v___x_3959_;
goto v___jp_3943_;
}
else
{
v___y_3947_ = v___x_3959_;
goto v___jp_3946_;
}
}
}
v___jp_3960_:
{
uint64_t v___x_3965_; lean_object* v___x_3966_; uint64_t v___x_3967_; uint8_t v___x_3968_; 
v___x_3965_ = lean_int32_to_int64(v___y_3964_);
v___x_3966_ = lean_unsigned_to_nat(0u);
v___x_3967_ = lean_int64_of_nat(v___x_3966_);
v___x_3968_ = lean_int64_dec_lt(v___x_3965_, v___x_3967_);
if (v___x_3968_ == 0)
{
lean_object* v___x_3969_; 
v___x_3969_ = l_Lean_Runtime_Big_ofUInt64(v___x_3965_);
v___y_3950_ = v___y_3961_;
v___y_3951_ = v___y_3963_;
v_mag_3952_ = v___x_3969_;
goto v___jp_3949_;
}
else
{
uint64_t v___x_3970_; uint64_t v___x_3971_; lean_object* v___x_3972_; 
v___x_3970_ = 0ULL;
v___x_3971_ = lean_uint64_sub(v___x_3970_, v___x_3965_);
v___x_3972_ = l_Lean_Runtime_Big_ofUInt64(v___x_3971_);
v___y_3955_ = v___y_3961_;
v___y_3956_ = v___y_3963_;
v_isNeg_3957_ = v___y_3962_;
v_mag_3958_ = v___x_3972_;
goto v___jp_3954_;
}
}
v___jp_3973_:
{
uint8_t v___x_3976_; 
v___x_3976_ = lean_is_scalar(v_b_3937_);
if (v___x_3976_ == 0)
{
size_t v___x_3977_; size_t v___x_3978_; size_t v___x_3979_; size_t v___x_3980_; uint8_t v___x_3981_; 
v___x_3977_ = lean_sarray_size(v_b_3937_);
v___x_3978_ = ((size_t)7ULL);
v___x_3979_ = lean_usize_land(v___x_3977_, v___x_3978_);
v___x_3980_ = ((size_t)1ULL);
v___x_3981_ = lean_usize_dec_eq(v___x_3979_, v___x_3980_);
lean_inc(v_b_3937_);
v___y_3955_ = v_isNeg_3974_;
v___y_3956_ = v_mag_3975_;
v_isNeg_3957_ = v___x_3981_;
v_mag_3958_ = v_b_3937_;
goto v___jp_3954_;
}
else
{
size_t v___x_3982_; uint32_t v_v_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; uint8_t v___x_3986_; 
v___x_3982_ = lean_unbox(v_b_3937_);
v_v_3983_ = lean_usize_to_uint32(v___x_3982_);
v___x_3984_ = l_System_Platform_numBits;
v___x_3985_ = lean_unsigned_to_nat(64u);
v___x_3986_ = lean_nat_dec_eq(v___x_3984_, v___x_3985_);
if (v___x_3986_ == 0)
{
uint32_t v___x_3987_; uint32_t v___x_3988_; uint32_t v___x_3989_; uint8_t v___x_3990_; 
v___x_3987_ = 1073741824;
v___x_3988_ = lean_uint32_land(v_v_3983_, v___x_3987_);
v___x_3989_ = 0;
v___x_3990_ = lean_uint32_dec_eq(v___x_3988_, v___x_3989_);
if (v___x_3990_ == 0)
{
uint32_t v___x_3991_; uint32_t v___x_3992_; 
v___x_3991_ = 2147483648;
v___x_3992_ = lean_uint32_lor(v_v_3983_, v___x_3991_);
v___y_3961_ = v_isNeg_3974_;
v___y_3962_ = v___x_3976_;
v___y_3963_ = v_mag_3975_;
v___y_3964_ = v___x_3992_;
goto v___jp_3960_;
}
else
{
v___y_3961_ = v_isNeg_3974_;
v___y_3962_ = v___x_3976_;
v___y_3963_ = v_mag_3975_;
v___y_3964_ = v_v_3983_;
goto v___jp_3960_;
}
}
else
{
v___y_3961_ = v_isNeg_3974_;
v___y_3962_ = v___x_3976_;
v___y_3963_ = v_mag_3975_;
v___y_3964_ = v_v_3983_;
goto v___jp_3960_;
}
}
}
v___jp_3994_:
{
uint64_t v___x_3996_; lean_object* v___x_3997_; uint64_t v___x_3998_; uint8_t v___x_3999_; 
v___x_3996_ = lean_int32_to_int64(v___y_3995_);
v___x_3997_ = lean_unsigned_to_nat(0u);
v___x_3998_ = lean_int64_of_nat(v___x_3997_);
v___x_3999_ = lean_int64_dec_lt(v___x_3996_, v___x_3998_);
if (v___x_3999_ == 0)
{
lean_object* v___x_4000_; 
v___x_4000_ = l_Lean_Runtime_Big_ofUInt64(v___x_3996_);
v_isNeg_3974_ = v___x_3999_;
v_mag_3975_ = v___x_4000_;
goto v___jp_3973_;
}
else
{
uint64_t v___x_4001_; uint64_t v___x_4002_; lean_object* v___x_4003_; 
v___x_4001_ = 0ULL;
v___x_4002_ = lean_uint64_sub(v___x_4001_, v___x_3996_);
v___x_4003_ = l_Lean_Runtime_Big_ofUInt64(v___x_4002_);
v_isNeg_3974_ = v___x_3993_;
v_mag_3975_ = v___x_4003_;
goto v___jp_3973_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intDiv___boxed(lean_object* v_a_4020_, lean_object* v_b_4021_){
_start:
{
lean_object* v_res_4022_; 
v_res_4022_ = lean_int_big_div(v_a_4020_, v_b_4021_);
lean_dec(v_b_4021_);
lean_dec(v_a_4020_);
return v_res_4022_;
}
}
LEAN_EXPORT lean_object* lean_int_big_div_exact(lean_object* v_a_4023_, lean_object* v_b_4024_){
_start:
{
lean_object* v___x_4025_; 
v___x_4025_ = lean_int_big_div(v_a_4023_, v_b_4024_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intDivExact___boxed(lean_object* v_a_4026_, lean_object* v_b_4027_){
_start:
{
lean_object* v_res_4028_; 
v_res_4028_ = lean_int_big_div_exact(v_a_4026_, v_b_4027_);
lean_dec(v_b_4027_);
lean_dec(v_a_4026_);
return v_res_4028_;
}
}
LEAN_EXPORT lean_object* lean_int_big_mod(lean_object* v_a_4029_, lean_object* v_b_4030_){
_start:
{
uint8_t v___y_4032_; lean_object* v___y_4033_; lean_object* v_mag_4034_; uint8_t v___y_4039_; lean_object* v___y_4040_; uint32_t v___y_4041_; uint8_t v_isNeg_4051_; lean_object* v_mag_4052_; uint8_t v___x_4065_; uint32_t v___y_4067_; 
v___x_4065_ = lean_is_scalar(v_a_4029_);
if (v___x_4065_ == 0)
{
size_t v___x_4076_; size_t v___x_4077_; size_t v___x_4078_; size_t v___x_4079_; uint8_t v___x_4080_; 
v___x_4076_ = lean_sarray_size(v_a_4029_);
v___x_4077_ = ((size_t)7ULL);
v___x_4078_ = lean_usize_land(v___x_4076_, v___x_4077_);
v___x_4079_ = ((size_t)1ULL);
v___x_4080_ = lean_usize_dec_eq(v___x_4078_, v___x_4079_);
lean_inc(v_a_4029_);
v_isNeg_4051_ = v___x_4080_;
v_mag_4052_ = v_a_4029_;
goto v___jp_4050_;
}
else
{
size_t v___x_4081_; uint32_t v_v_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; uint8_t v___x_4085_; 
v___x_4081_ = lean_unbox(v_a_4029_);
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
v___y_4067_ = v___x_4091_;
goto v___jp_4066_;
}
else
{
v___y_4067_ = v_v_4082_;
goto v___jp_4066_;
}
}
else
{
v___y_4067_ = v_v_4082_;
goto v___jp_4066_;
}
}
v___jp_4031_:
{
lean_object* v___x_4035_; lean_object* v_snd_4036_; lean_object* v___x_4037_; 
v___x_4035_ = l_Lean_Runtime_Big_divMod(v___y_4033_, v_mag_4034_);
v_snd_4036_ = lean_ctor_get(v___x_4035_, 1);
lean_inc(v_snd_4036_);
lean_dec_ref(v___x_4035_);
v___x_4037_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4032_, v_snd_4036_);
return v___x_4037_;
}
v___jp_4038_:
{
uint64_t v___x_4042_; lean_object* v___x_4043_; uint64_t v___x_4044_; uint8_t v___x_4045_; 
v___x_4042_ = lean_int32_to_int64(v___y_4041_);
v___x_4043_ = lean_unsigned_to_nat(0u);
v___x_4044_ = lean_int64_of_nat(v___x_4043_);
v___x_4045_ = lean_int64_dec_lt(v___x_4042_, v___x_4044_);
if (v___x_4045_ == 0)
{
lean_object* v___x_4046_; 
v___x_4046_ = l_Lean_Runtime_Big_ofUInt64(v___x_4042_);
v___y_4032_ = v___y_4039_;
v___y_4033_ = v___y_4040_;
v_mag_4034_ = v___x_4046_;
goto v___jp_4031_;
}
else
{
uint64_t v___x_4047_; uint64_t v___x_4048_; lean_object* v___x_4049_; 
v___x_4047_ = 0ULL;
v___x_4048_ = lean_uint64_sub(v___x_4047_, v___x_4042_);
v___x_4049_ = l_Lean_Runtime_Big_ofUInt64(v___x_4048_);
v___y_4032_ = v___y_4039_;
v___y_4033_ = v___y_4040_;
v_mag_4034_ = v___x_4049_;
goto v___jp_4031_;
}
}
v___jp_4050_:
{
uint8_t v___x_4053_; 
v___x_4053_ = lean_is_scalar(v_b_4030_);
if (v___x_4053_ == 0)
{
lean_inc(v_b_4030_);
v___y_4032_ = v_isNeg_4051_;
v___y_4033_ = v_mag_4052_;
v_mag_4034_ = v_b_4030_;
goto v___jp_4031_;
}
else
{
size_t v___x_4054_; uint32_t v_v_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; uint8_t v___x_4058_; 
v___x_4054_ = lean_unbox(v_b_4030_);
v_v_4055_ = lean_usize_to_uint32(v___x_4054_);
v___x_4056_ = l_System_Platform_numBits;
v___x_4057_ = lean_unsigned_to_nat(64u);
v___x_4058_ = lean_nat_dec_eq(v___x_4056_, v___x_4057_);
if (v___x_4058_ == 0)
{
uint32_t v___x_4059_; uint32_t v___x_4060_; uint32_t v___x_4061_; uint8_t v___x_4062_; 
v___x_4059_ = 1073741824;
v___x_4060_ = lean_uint32_land(v_v_4055_, v___x_4059_);
v___x_4061_ = 0;
v___x_4062_ = lean_uint32_dec_eq(v___x_4060_, v___x_4061_);
if (v___x_4062_ == 0)
{
uint32_t v___x_4063_; uint32_t v___x_4064_; 
v___x_4063_ = 2147483648;
v___x_4064_ = lean_uint32_lor(v_v_4055_, v___x_4063_);
v___y_4039_ = v_isNeg_4051_;
v___y_4040_ = v_mag_4052_;
v___y_4041_ = v___x_4064_;
goto v___jp_4038_;
}
else
{
v___y_4039_ = v_isNeg_4051_;
v___y_4040_ = v_mag_4052_;
v___y_4041_ = v_v_4055_;
goto v___jp_4038_;
}
}
else
{
v___y_4039_ = v_isNeg_4051_;
v___y_4040_ = v_mag_4052_;
v___y_4041_ = v_v_4055_;
goto v___jp_4038_;
}
}
}
v___jp_4066_:
{
uint64_t v___x_4068_; lean_object* v___x_4069_; uint64_t v___x_4070_; uint8_t v___x_4071_; 
v___x_4068_ = lean_int32_to_int64(v___y_4067_);
v___x_4069_ = lean_unsigned_to_nat(0u);
v___x_4070_ = lean_int64_of_nat(v___x_4069_);
v___x_4071_ = lean_int64_dec_lt(v___x_4068_, v___x_4070_);
if (v___x_4071_ == 0)
{
lean_object* v___x_4072_; 
v___x_4072_ = l_Lean_Runtime_Big_ofUInt64(v___x_4068_);
v_isNeg_4051_ = v___x_4071_;
v_mag_4052_ = v___x_4072_;
goto v___jp_4050_;
}
else
{
uint64_t v___x_4073_; uint64_t v___x_4074_; lean_object* v___x_4075_; 
v___x_4073_ = 0ULL;
v___x_4074_ = lean_uint64_sub(v___x_4073_, v___x_4068_);
v___x_4075_ = l_Lean_Runtime_Big_ofUInt64(v___x_4074_);
v_isNeg_4051_ = v___x_4065_;
v_mag_4052_ = v___x_4075_;
goto v___jp_4050_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intMod___boxed(lean_object* v_a_4092_, lean_object* v_b_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = lean_int_big_mod(v_a_4092_, v_b_4093_);
lean_dec(v_b_4093_);
lean_dec(v_a_4092_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* lean_int_big_ediv(lean_object* v_a_4095_, lean_object* v_b_4096_){
_start:
{
lean_object* v___y_4098_; uint8_t v___y_4099_; lean_object* v___y_4103_; uint8_t v___y_4106_; lean_object* v___y_4107_; uint8_t v___y_4108_; uint8_t v___y_4109_; uint8_t v___y_4111_; lean_object* v___y_4112_; uint8_t v_isNeg_4113_; lean_object* v_mag_4114_; uint8_t v___y_4133_; lean_object* v___y_4134_; uint8_t v___y_4135_; uint32_t v___y_4136_; uint8_t v_isNeg_4146_; lean_object* v_mag_4147_; uint8_t v___x_4165_; uint32_t v___y_4167_; 
v___x_4165_ = lean_is_scalar(v_a_4095_);
if (v___x_4165_ == 0)
{
size_t v___x_4176_; size_t v___x_4177_; size_t v___x_4178_; size_t v___x_4179_; uint8_t v___x_4180_; 
v___x_4176_ = lean_sarray_size(v_a_4095_);
v___x_4177_ = ((size_t)7ULL);
v___x_4178_ = lean_usize_land(v___x_4176_, v___x_4177_);
v___x_4179_ = ((size_t)1ULL);
v___x_4180_ = lean_usize_dec_eq(v___x_4178_, v___x_4179_);
lean_inc(v_a_4095_);
v_isNeg_4146_ = v___x_4180_;
v_mag_4147_ = v_a_4095_;
goto v___jp_4145_;
}
else
{
size_t v___x_4181_; uint32_t v_v_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; uint8_t v___x_4185_; 
v___x_4181_ = lean_unbox(v_a_4095_);
v_v_4182_ = lean_usize_to_uint32(v___x_4181_);
v___x_4183_ = l_System_Platform_numBits;
v___x_4184_ = lean_unsigned_to_nat(64u);
v___x_4185_ = lean_nat_dec_eq(v___x_4183_, v___x_4184_);
if (v___x_4185_ == 0)
{
uint32_t v___x_4186_; uint32_t v___x_4187_; uint32_t v___x_4188_; uint8_t v___x_4189_; 
v___x_4186_ = 1073741824;
v___x_4187_ = lean_uint32_land(v_v_4182_, v___x_4186_);
v___x_4188_ = 0;
v___x_4189_ = lean_uint32_dec_eq(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
uint32_t v___x_4190_; uint32_t v___x_4191_; 
v___x_4190_ = 2147483648;
v___x_4191_ = lean_uint32_lor(v_v_4182_, v___x_4190_);
v___y_4167_ = v___x_4191_;
goto v___jp_4166_;
}
else
{
v___y_4167_ = v_v_4182_;
goto v___jp_4166_;
}
}
else
{
v___y_4167_ = v_v_4182_;
goto v___jp_4166_;
}
}
v___jp_4097_:
{
lean_object* v_fst_4100_; lean_object* v___x_4101_; 
v_fst_4100_ = lean_ctor_get(v___y_4098_, 0);
lean_inc(v_fst_4100_);
lean_dec_ref(v___y_4098_);
v___x_4101_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4099_, v_fst_4100_);
return v___x_4101_;
}
v___jp_4102_:
{
uint8_t v___x_4104_; 
v___x_4104_ = 1;
v___y_4098_ = v___y_4103_;
v___y_4099_ = v___x_4104_;
goto v___jp_4097_;
}
v___jp_4105_:
{
if (v___y_4106_ == 0)
{
if (v___y_4108_ == 0)
{
v___y_4098_ = v___y_4107_;
v___y_4099_ = v___y_4109_;
goto v___jp_4097_;
}
else
{
v___y_4103_ = v___y_4107_;
goto v___jp_4102_;
}
}
else
{
if (v___y_4108_ == 0)
{
v___y_4103_ = v___y_4107_;
goto v___jp_4102_;
}
else
{
v___y_4098_ = v___y_4107_;
v___y_4099_ = v___y_4109_;
goto v___jp_4097_;
}
}
}
v___jp_4110_:
{
size_t v___x_4115_; size_t v___x_4116_; size_t v___x_4117_; size_t v___x_4118_; uint8_t v___x_4119_; 
v___x_4115_ = lean_sarray_size(v_mag_4114_);
v___x_4116_ = ((size_t)3ULL);
v___x_4117_ = lean_usize_shift_right(v___x_4115_, v___x_4116_);
v___x_4118_ = ((size_t)0ULL);
v___x_4119_ = lean_usize_dec_eq(v___x_4117_, v___x_4118_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; 
v___x_4120_ = l_Lean_Runtime_Big_divMod(v___y_4112_, v_mag_4114_);
if (v___y_4111_ == 0)
{
v___y_4106_ = v_isNeg_4113_;
v___y_4107_ = v___x_4120_;
v___y_4108_ = v___y_4111_;
v___y_4109_ = v___x_4119_;
goto v___jp_4105_;
}
else
{
lean_object* v_fst_4121_; lean_object* v_snd_4122_; size_t v___x_4123_; size_t v___x_4124_; uint8_t v___x_4125_; 
v_fst_4121_ = lean_ctor_get(v___x_4120_, 0);
v_snd_4122_ = lean_ctor_get(v___x_4120_, 1);
v___x_4123_ = lean_sarray_size(v_snd_4122_);
v___x_4124_ = lean_usize_shift_right(v___x_4123_, v___x_4116_);
v___x_4125_ = lean_usize_dec_eq(v___x_4124_, v___x_4118_);
if (v___x_4125_ == 0)
{
uint64_t v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; 
lean_inc(v_fst_4121_);
lean_dec_ref(v___x_4120_);
v___x_4126_ = 1ULL;
v___x_4127_ = l_Lean_Runtime_Big_ofUInt64(v___x_4126_);
v___x_4128_ = l_Lean_Runtime_Big_add(v_fst_4121_, v___x_4127_);
lean_dec_ref(v___x_4127_);
lean_dec(v_fst_4121_);
if (v_isNeg_4113_ == 0)
{
lean_object* v___x_4129_; 
v___x_4129_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4111_, v___x_4128_);
return v___x_4129_;
}
else
{
lean_object* v___x_4130_; 
v___x_4130_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4119_, v___x_4128_);
return v___x_4130_;
}
}
else
{
v___y_4106_ = v_isNeg_4113_;
v___y_4107_ = v___x_4120_;
v___y_4108_ = v___y_4111_;
v___y_4109_ = v___x_4119_;
goto v___jp_4105_;
}
}
}
else
{
lean_object* v___x_4131_; 
lean_dec_ref(v___y_4112_);
v___x_4131_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v_isNeg_4113_, v_mag_4114_);
return v___x_4131_;
}
}
v___jp_4132_:
{
uint64_t v___x_4137_; lean_object* v___x_4138_; uint64_t v___x_4139_; uint8_t v___x_4140_; 
v___x_4137_ = lean_int32_to_int64(v___y_4136_);
v___x_4138_ = lean_unsigned_to_nat(0u);
v___x_4139_ = lean_int64_of_nat(v___x_4138_);
v___x_4140_ = lean_int64_dec_lt(v___x_4137_, v___x_4139_);
if (v___x_4140_ == 0)
{
lean_object* v___x_4141_; 
v___x_4141_ = l_Lean_Runtime_Big_ofUInt64(v___x_4137_);
v___y_4111_ = v___y_4135_;
v___y_4112_ = v___y_4134_;
v_isNeg_4113_ = v___x_4140_;
v_mag_4114_ = v___x_4141_;
goto v___jp_4110_;
}
else
{
uint64_t v___x_4142_; uint64_t v___x_4143_; lean_object* v___x_4144_; 
v___x_4142_ = 0ULL;
v___x_4143_ = lean_uint64_sub(v___x_4142_, v___x_4137_);
v___x_4144_ = l_Lean_Runtime_Big_ofUInt64(v___x_4143_);
v___y_4111_ = v___y_4135_;
v___y_4112_ = v___y_4134_;
v_isNeg_4113_ = v___y_4133_;
v_mag_4114_ = v___x_4144_;
goto v___jp_4110_;
}
}
v___jp_4145_:
{
uint8_t v___x_4148_; 
v___x_4148_ = lean_is_scalar(v_b_4096_);
if (v___x_4148_ == 0)
{
size_t v___x_4149_; size_t v___x_4150_; size_t v___x_4151_; size_t v___x_4152_; uint8_t v___x_4153_; 
v___x_4149_ = lean_sarray_size(v_b_4096_);
v___x_4150_ = ((size_t)7ULL);
v___x_4151_ = lean_usize_land(v___x_4149_, v___x_4150_);
v___x_4152_ = ((size_t)1ULL);
v___x_4153_ = lean_usize_dec_eq(v___x_4151_, v___x_4152_);
lean_inc(v_b_4096_);
v___y_4111_ = v_isNeg_4146_;
v___y_4112_ = v_mag_4147_;
v_isNeg_4113_ = v___x_4153_;
v_mag_4114_ = v_b_4096_;
goto v___jp_4110_;
}
else
{
size_t v___x_4154_; uint32_t v_v_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; uint8_t v___x_4158_; 
v___x_4154_ = lean_unbox(v_b_4096_);
v_v_4155_ = lean_usize_to_uint32(v___x_4154_);
v___x_4156_ = l_System_Platform_numBits;
v___x_4157_ = lean_unsigned_to_nat(64u);
v___x_4158_ = lean_nat_dec_eq(v___x_4156_, v___x_4157_);
if (v___x_4158_ == 0)
{
uint32_t v___x_4159_; uint32_t v___x_4160_; uint32_t v___x_4161_; uint8_t v___x_4162_; 
v___x_4159_ = 1073741824;
v___x_4160_ = lean_uint32_land(v_v_4155_, v___x_4159_);
v___x_4161_ = 0;
v___x_4162_ = lean_uint32_dec_eq(v___x_4160_, v___x_4161_);
if (v___x_4162_ == 0)
{
uint32_t v___x_4163_; uint32_t v___x_4164_; 
v___x_4163_ = 2147483648;
v___x_4164_ = lean_uint32_lor(v_v_4155_, v___x_4163_);
v___y_4133_ = v___x_4148_;
v___y_4134_ = v_mag_4147_;
v___y_4135_ = v_isNeg_4146_;
v___y_4136_ = v___x_4164_;
goto v___jp_4132_;
}
else
{
v___y_4133_ = v___x_4148_;
v___y_4134_ = v_mag_4147_;
v___y_4135_ = v_isNeg_4146_;
v___y_4136_ = v_v_4155_;
goto v___jp_4132_;
}
}
else
{
v___y_4133_ = v___x_4148_;
v___y_4134_ = v_mag_4147_;
v___y_4135_ = v_isNeg_4146_;
v___y_4136_ = v_v_4155_;
goto v___jp_4132_;
}
}
}
v___jp_4166_:
{
uint64_t v___x_4168_; lean_object* v___x_4169_; uint64_t v___x_4170_; uint8_t v___x_4171_; 
v___x_4168_ = lean_int32_to_int64(v___y_4167_);
v___x_4169_ = lean_unsigned_to_nat(0u);
v___x_4170_ = lean_int64_of_nat(v___x_4169_);
v___x_4171_ = lean_int64_dec_lt(v___x_4168_, v___x_4170_);
if (v___x_4171_ == 0)
{
lean_object* v___x_4172_; 
v___x_4172_ = l_Lean_Runtime_Big_ofUInt64(v___x_4168_);
v_isNeg_4146_ = v___x_4171_;
v_mag_4147_ = v___x_4172_;
goto v___jp_4145_;
}
else
{
uint64_t v___x_4173_; uint64_t v___x_4174_; lean_object* v___x_4175_; 
v___x_4173_ = 0ULL;
v___x_4174_ = lean_uint64_sub(v___x_4173_, v___x_4168_);
v___x_4175_ = l_Lean_Runtime_Big_ofUInt64(v___x_4174_);
v_isNeg_4146_ = v___x_4165_;
v_mag_4147_ = v___x_4175_;
goto v___jp_4145_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intEDiv___boxed(lean_object* v_a_4192_, lean_object* v_b_4193_){
_start:
{
lean_object* v_res_4194_; 
v_res_4194_ = lean_int_big_ediv(v_a_4192_, v_b_4193_);
lean_dec(v_b_4193_);
lean_dec(v_a_4192_);
return v_res_4194_;
}
}
LEAN_EXPORT lean_object* lean_int_big_emod(lean_object* v_a_4195_, lean_object* v_b_4196_){
_start:
{
lean_object* v___y_4198_; uint8_t v___y_4199_; lean_object* v_mag_4200_; lean_object* v___y_4218_; uint8_t v___y_4219_; uint32_t v___y_4220_; uint8_t v_isNeg_4230_; lean_object* v_mag_4231_; uint8_t v___x_4244_; uint32_t v___y_4246_; 
v___x_4244_ = lean_is_scalar(v_a_4195_);
if (v___x_4244_ == 0)
{
size_t v___x_4255_; size_t v___x_4256_; size_t v___x_4257_; size_t v___x_4258_; uint8_t v___x_4259_; 
v___x_4255_ = lean_sarray_size(v_a_4195_);
v___x_4256_ = ((size_t)7ULL);
v___x_4257_ = lean_usize_land(v___x_4255_, v___x_4256_);
v___x_4258_ = ((size_t)1ULL);
v___x_4259_ = lean_usize_dec_eq(v___x_4257_, v___x_4258_);
lean_inc(v_a_4195_);
v_isNeg_4230_ = v___x_4259_;
v_mag_4231_ = v_a_4195_;
goto v___jp_4229_;
}
else
{
size_t v___x_4260_; uint32_t v_v_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; uint8_t v___x_4264_; 
v___x_4260_ = lean_unbox(v_a_4195_);
v_v_4261_ = lean_usize_to_uint32(v___x_4260_);
v___x_4262_ = l_System_Platform_numBits;
v___x_4263_ = lean_unsigned_to_nat(64u);
v___x_4264_ = lean_nat_dec_eq(v___x_4262_, v___x_4263_);
if (v___x_4264_ == 0)
{
uint32_t v___x_4265_; uint32_t v___x_4266_; uint32_t v___x_4267_; uint8_t v___x_4268_; 
v___x_4265_ = 1073741824;
v___x_4266_ = lean_uint32_land(v_v_4261_, v___x_4265_);
v___x_4267_ = 0;
v___x_4268_ = lean_uint32_dec_eq(v___x_4266_, v___x_4267_);
if (v___x_4268_ == 0)
{
uint32_t v___x_4269_; uint32_t v___x_4270_; 
v___x_4269_ = 2147483648;
v___x_4270_ = lean_uint32_lor(v_v_4261_, v___x_4269_);
v___y_4246_ = v___x_4270_;
goto v___jp_4245_;
}
else
{
v___y_4246_ = v_v_4261_;
goto v___jp_4245_;
}
}
else
{
v___y_4246_ = v_v_4261_;
goto v___jp_4245_;
}
}
v___jp_4197_:
{
size_t v___x_4201_; size_t v___x_4202_; size_t v___x_4203_; size_t v___x_4204_; uint8_t v___x_4205_; 
v___x_4201_ = lean_sarray_size(v_mag_4200_);
v___x_4202_ = ((size_t)3ULL);
v___x_4203_ = lean_usize_shift_right(v___x_4201_, v___x_4202_);
v___x_4204_ = ((size_t)0ULL);
v___x_4205_ = lean_usize_dec_eq(v___x_4203_, v___x_4204_);
if (v___x_4205_ == 0)
{
lean_object* v___x_4206_; 
lean_inc_ref(v_mag_4200_);
v___x_4206_ = l_Lean_Runtime_Big_divMod(v___y_4198_, v_mag_4200_);
if (v___y_4199_ == 0)
{
lean_object* v_snd_4207_; lean_object* v___x_4208_; 
lean_dec_ref(v_mag_4200_);
v_snd_4207_ = lean_ctor_get(v___x_4206_, 1);
lean_inc(v_snd_4207_);
lean_dec_ref(v___x_4206_);
v___x_4208_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4205_, v_snd_4207_);
return v___x_4208_;
}
else
{
lean_object* v_snd_4209_; size_t v___x_4210_; size_t v___x_4211_; uint8_t v___x_4212_; 
v_snd_4209_ = lean_ctor_get(v___x_4206_, 1);
lean_inc(v_snd_4209_);
lean_dec_ref(v___x_4206_);
v___x_4210_ = lean_sarray_size(v_snd_4209_);
v___x_4211_ = lean_usize_shift_right(v___x_4210_, v___x_4202_);
v___x_4212_ = lean_usize_dec_eq(v___x_4211_, v___x_4204_);
if (v___x_4212_ == 0)
{
lean_object* v___x_4213_; lean_object* v___x_4214_; 
v___x_4213_ = l_Lean_Runtime_Big_sub(v_mag_4200_, v_snd_4209_);
lean_dec(v_snd_4209_);
lean_dec_ref(v_mag_4200_);
v___x_4214_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4205_, v___x_4213_);
return v___x_4214_;
}
else
{
lean_object* v___x_4215_; 
lean_dec_ref(v_mag_4200_);
v___x_4215_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___x_4205_, v_snd_4209_);
return v___x_4215_;
}
}
}
else
{
lean_object* v___x_4216_; 
lean_dec_ref(v_mag_4200_);
v___x_4216_ = l_Lean_Runtime_NumRepr_ofIntMag___at___00Lean_Runtime_intOfDecimal_spec__0(v___y_4199_, v___y_4198_);
return v___x_4216_;
}
}
v___jp_4217_:
{
uint64_t v___x_4221_; lean_object* v___x_4222_; uint64_t v___x_4223_; uint8_t v___x_4224_; 
v___x_4221_ = lean_int32_to_int64(v___y_4220_);
v___x_4222_ = lean_unsigned_to_nat(0u);
v___x_4223_ = lean_int64_of_nat(v___x_4222_);
v___x_4224_ = lean_int64_dec_lt(v___x_4221_, v___x_4223_);
if (v___x_4224_ == 0)
{
lean_object* v___x_4225_; 
v___x_4225_ = l_Lean_Runtime_Big_ofUInt64(v___x_4221_);
v___y_4198_ = v___y_4218_;
v___y_4199_ = v___y_4219_;
v_mag_4200_ = v___x_4225_;
goto v___jp_4197_;
}
else
{
uint64_t v___x_4226_; uint64_t v___x_4227_; lean_object* v___x_4228_; 
v___x_4226_ = 0ULL;
v___x_4227_ = lean_uint64_sub(v___x_4226_, v___x_4221_);
v___x_4228_ = l_Lean_Runtime_Big_ofUInt64(v___x_4227_);
v___y_4198_ = v___y_4218_;
v___y_4199_ = v___y_4219_;
v_mag_4200_ = v___x_4228_;
goto v___jp_4197_;
}
}
v___jp_4229_:
{
uint8_t v___x_4232_; 
v___x_4232_ = lean_is_scalar(v_b_4196_);
if (v___x_4232_ == 0)
{
lean_inc(v_b_4196_);
v___y_4198_ = v_mag_4231_;
v___y_4199_ = v_isNeg_4230_;
v_mag_4200_ = v_b_4196_;
goto v___jp_4197_;
}
else
{
size_t v___x_4233_; uint32_t v_v_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; uint8_t v___x_4237_; 
v___x_4233_ = lean_unbox(v_b_4196_);
v_v_4234_ = lean_usize_to_uint32(v___x_4233_);
v___x_4235_ = l_System_Platform_numBits;
v___x_4236_ = lean_unsigned_to_nat(64u);
v___x_4237_ = lean_nat_dec_eq(v___x_4235_, v___x_4236_);
if (v___x_4237_ == 0)
{
uint32_t v___x_4238_; uint32_t v___x_4239_; uint32_t v___x_4240_; uint8_t v___x_4241_; 
v___x_4238_ = 1073741824;
v___x_4239_ = lean_uint32_land(v_v_4234_, v___x_4238_);
v___x_4240_ = 0;
v___x_4241_ = lean_uint32_dec_eq(v___x_4239_, v___x_4240_);
if (v___x_4241_ == 0)
{
uint32_t v___x_4242_; uint32_t v___x_4243_; 
v___x_4242_ = 2147483648;
v___x_4243_ = lean_uint32_lor(v_v_4234_, v___x_4242_);
v___y_4218_ = v_mag_4231_;
v___y_4219_ = v_isNeg_4230_;
v___y_4220_ = v___x_4243_;
goto v___jp_4217_;
}
else
{
v___y_4218_ = v_mag_4231_;
v___y_4219_ = v_isNeg_4230_;
v___y_4220_ = v_v_4234_;
goto v___jp_4217_;
}
}
else
{
v___y_4218_ = v_mag_4231_;
v___y_4219_ = v_isNeg_4230_;
v___y_4220_ = v_v_4234_;
goto v___jp_4217_;
}
}
}
v___jp_4245_:
{
uint64_t v___x_4247_; lean_object* v___x_4248_; uint64_t v___x_4249_; uint8_t v___x_4250_; 
v___x_4247_ = lean_int32_to_int64(v___y_4246_);
v___x_4248_ = lean_unsigned_to_nat(0u);
v___x_4249_ = lean_int64_of_nat(v___x_4248_);
v___x_4250_ = lean_int64_dec_lt(v___x_4247_, v___x_4249_);
if (v___x_4250_ == 0)
{
lean_object* v___x_4251_; 
v___x_4251_ = l_Lean_Runtime_Big_ofUInt64(v___x_4247_);
v_isNeg_4230_ = v___x_4250_;
v_mag_4231_ = v___x_4251_;
goto v___jp_4229_;
}
else
{
uint64_t v___x_4252_; uint64_t v___x_4253_; lean_object* v___x_4254_; 
v___x_4252_ = 0ULL;
v___x_4253_ = lean_uint64_sub(v___x_4252_, v___x_4247_);
v___x_4254_ = l_Lean_Runtime_Big_ofUInt64(v___x_4253_);
v_isNeg_4230_ = v___x_4244_;
v_mag_4231_ = v___x_4254_;
goto v___jp_4229_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intEMod___boxed(lean_object* v_a_4271_, lean_object* v_b_4272_){
_start:
{
lean_object* v_res_4273_; 
v_res_4273_ = lean_int_big_emod(v_a_4271_, v_b_4272_);
lean_dec(v_b_4272_);
lean_dec(v_a_4271_);
return v_res_4273_;
}
}
LEAN_EXPORT uint8_t lean_int_big_eq(lean_object* v_a_4274_, lean_object* v_b_4275_){
_start:
{
uint8_t v___y_4277_; uint8_t v___y_4283_; lean_object* v___y_4287_; uint8_t v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4300_; uint8_t v___y_4301_; lean_object* v_mag_4302_; lean_object* v___y_4305_; uint8_t v___y_4306_; uint8_t v_isNeg_4307_; lean_object* v_mag_4308_; uint8_t v___y_4311_; lean_object* v___y_4312_; uint8_t v___y_4313_; uint32_t v___y_4314_; uint8_t v_isNeg_4324_; lean_object* v_mag_4325_; uint8_t v___x_4343_; uint32_t v___y_4345_; 
v___x_4343_ = lean_is_scalar(v_a_4274_);
if (v___x_4343_ == 0)
{
size_t v___x_4354_; size_t v___x_4355_; size_t v___x_4356_; size_t v___x_4357_; uint8_t v___x_4358_; 
v___x_4354_ = lean_sarray_size(v_a_4274_);
v___x_4355_ = ((size_t)7ULL);
v___x_4356_ = lean_usize_land(v___x_4354_, v___x_4355_);
v___x_4357_ = ((size_t)1ULL);
v___x_4358_ = lean_usize_dec_eq(v___x_4356_, v___x_4357_);
lean_inc(v_a_4274_);
v_isNeg_4324_ = v___x_4358_;
v_mag_4325_ = v_a_4274_;
goto v___jp_4323_;
}
else
{
size_t v___x_4359_; uint32_t v_v_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; uint8_t v___x_4363_; 
v___x_4359_ = lean_unbox(v_a_4274_);
v_v_4360_ = lean_usize_to_uint32(v___x_4359_);
v___x_4361_ = l_System_Platform_numBits;
v___x_4362_ = lean_unsigned_to_nat(64u);
v___x_4363_ = lean_nat_dec_eq(v___x_4361_, v___x_4362_);
if (v___x_4363_ == 0)
{
uint32_t v___x_4364_; uint32_t v___x_4365_; uint32_t v___x_4366_; uint8_t v___x_4367_; 
v___x_4364_ = 1073741824;
v___x_4365_ = lean_uint32_land(v_v_4360_, v___x_4364_);
v___x_4366_ = 0;
v___x_4367_ = lean_uint32_dec_eq(v___x_4365_, v___x_4366_);
if (v___x_4367_ == 0)
{
uint32_t v___x_4368_; uint32_t v___x_4369_; 
v___x_4368_ = 2147483648;
v___x_4369_ = lean_uint32_lor(v_v_4360_, v___x_4368_);
v___y_4345_ = v___x_4369_;
goto v___jp_4344_;
}
else
{
v___y_4345_ = v_v_4360_;
goto v___jp_4344_;
}
}
else
{
v___y_4345_ = v_v_4360_;
goto v___jp_4344_;
}
}
v___jp_4276_:
{
lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; uint8_t v___x_4281_; 
v___x_4278_ = lean_box(v___y_4277_);
v___x_4279_ = lean_obj_tag_nat(v___x_4278_);
lean_dec(v___x_4278_);
v___x_4280_ = lean_unsigned_to_nat(1u);
v___x_4281_ = lean_nat_dec_eq(v___x_4279_, v___x_4280_);
return v___x_4281_;
}
v___jp_4282_:
{
if (v___y_4283_ == 0)
{
uint8_t v___x_4284_; 
v___x_4284_ = 2;
v___y_4277_ = v___x_4284_;
goto v___jp_4276_;
}
else
{
uint8_t v___x_4285_; 
v___x_4285_ = 0;
v___y_4277_ = v___x_4285_;
goto v___jp_4276_;
}
}
v___jp_4286_:
{
size_t v___x_4290_; size_t v___x_4291_; size_t v___x_4292_; size_t v___x_4293_; uint8_t v___x_4294_; 
v___x_4290_ = lean_sarray_size(v___y_4287_);
lean_dec_ref(v___y_4287_);
v___x_4291_ = ((size_t)3ULL);
v___x_4292_ = lean_usize_shift_right(v___x_4290_, v___x_4291_);
v___x_4293_ = ((size_t)0ULL);
v___x_4294_ = lean_usize_dec_eq(v___x_4292_, v___x_4293_);
if (v___x_4294_ == 0)
{
lean_dec_ref(v___y_4289_);
v___y_4283_ = v___y_4288_;
goto v___jp_4282_;
}
else
{
size_t v___x_4295_; size_t v___x_4296_; uint8_t v___x_4297_; 
v___x_4295_ = lean_sarray_size(v___y_4289_);
lean_dec_ref(v___y_4289_);
v___x_4296_ = lean_usize_shift_right(v___x_4295_, v___x_4291_);
v___x_4297_ = lean_usize_dec_eq(v___x_4296_, v___x_4293_);
if (v___x_4297_ == 0)
{
v___y_4283_ = v___y_4288_;
goto v___jp_4282_;
}
else
{
uint8_t v___x_4298_; 
v___x_4298_ = 1;
v___y_4277_ = v___x_4298_;
goto v___jp_4276_;
}
}
}
v___jp_4299_:
{
if (v___y_4301_ == 0)
{
uint8_t v___x_4303_; 
v___x_4303_ = l_Lean_Runtime_Big_cmp(v___y_4300_, v_mag_4302_);
lean_dec_ref(v_mag_4302_);
lean_dec_ref(v___y_4300_);
v___y_4277_ = v___x_4303_;
goto v___jp_4276_;
}
else
{
v___y_4287_ = v___y_4300_;
v___y_4288_ = v___y_4301_;
v___y_4289_ = v_mag_4302_;
goto v___jp_4286_;
}
}
v___jp_4304_:
{
if (v_isNeg_4307_ == 0)
{
v___y_4300_ = v___y_4305_;
v___y_4301_ = v___y_4306_;
v_mag_4302_ = v_mag_4308_;
goto v___jp_4299_;
}
else
{
if (v___y_4306_ == 0)
{
v___y_4287_ = v___y_4305_;
v___y_4288_ = v___y_4306_;
v___y_4289_ = v_mag_4308_;
goto v___jp_4286_;
}
else
{
uint8_t v___x_4309_; 
v___x_4309_ = l_Lean_Runtime_Big_cmp(v_mag_4308_, v___y_4305_);
lean_dec_ref(v___y_4305_);
lean_dec_ref(v_mag_4308_);
v___y_4277_ = v___x_4309_;
goto v___jp_4276_;
}
}
}
v___jp_4310_:
{
uint64_t v___x_4315_; lean_object* v___x_4316_; uint64_t v___x_4317_; uint8_t v___x_4318_; 
v___x_4315_ = lean_int32_to_int64(v___y_4314_);
v___x_4316_ = lean_unsigned_to_nat(0u);
v___x_4317_ = lean_int64_of_nat(v___x_4316_);
v___x_4318_ = lean_int64_dec_lt(v___x_4315_, v___x_4317_);
if (v___x_4318_ == 0)
{
lean_object* v___x_4319_; 
v___x_4319_ = l_Lean_Runtime_Big_ofUInt64(v___x_4315_);
v___y_4300_ = v___y_4312_;
v___y_4301_ = v___y_4313_;
v_mag_4302_ = v___x_4319_;
goto v___jp_4299_;
}
else
{
uint64_t v___x_4320_; uint64_t v___x_4321_; lean_object* v___x_4322_; 
v___x_4320_ = 0ULL;
v___x_4321_ = lean_uint64_sub(v___x_4320_, v___x_4315_);
v___x_4322_ = l_Lean_Runtime_Big_ofUInt64(v___x_4321_);
v___y_4305_ = v___y_4312_;
v___y_4306_ = v___y_4313_;
v_isNeg_4307_ = v___y_4311_;
v_mag_4308_ = v___x_4322_;
goto v___jp_4304_;
}
}
v___jp_4323_:
{
uint8_t v___x_4326_; 
v___x_4326_ = lean_is_scalar(v_b_4275_);
if (v___x_4326_ == 0)
{
size_t v___x_4327_; size_t v___x_4328_; size_t v___x_4329_; size_t v___x_4330_; uint8_t v___x_4331_; 
v___x_4327_ = lean_sarray_size(v_b_4275_);
v___x_4328_ = ((size_t)7ULL);
v___x_4329_ = lean_usize_land(v___x_4327_, v___x_4328_);
v___x_4330_ = ((size_t)1ULL);
v___x_4331_ = lean_usize_dec_eq(v___x_4329_, v___x_4330_);
lean_inc(v_b_4275_);
v___y_4305_ = v_mag_4325_;
v___y_4306_ = v_isNeg_4324_;
v_isNeg_4307_ = v___x_4331_;
v_mag_4308_ = v_b_4275_;
goto v___jp_4304_;
}
else
{
size_t v___x_4332_; uint32_t v_v_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v___x_4332_ = lean_unbox(v_b_4275_);
v_v_4333_ = lean_usize_to_uint32(v___x_4332_);
v___x_4334_ = l_System_Platform_numBits;
v___x_4335_ = lean_unsigned_to_nat(64u);
v___x_4336_ = lean_nat_dec_eq(v___x_4334_, v___x_4335_);
if (v___x_4336_ == 0)
{
uint32_t v___x_4337_; uint32_t v___x_4338_; uint32_t v___x_4339_; uint8_t v___x_4340_; 
v___x_4337_ = 1073741824;
v___x_4338_ = lean_uint32_land(v_v_4333_, v___x_4337_);
v___x_4339_ = 0;
v___x_4340_ = lean_uint32_dec_eq(v___x_4338_, v___x_4339_);
if (v___x_4340_ == 0)
{
uint32_t v___x_4341_; uint32_t v___x_4342_; 
v___x_4341_ = 2147483648;
v___x_4342_ = lean_uint32_lor(v_v_4333_, v___x_4341_);
v___y_4311_ = v___x_4326_;
v___y_4312_ = v_mag_4325_;
v___y_4313_ = v_isNeg_4324_;
v___y_4314_ = v___x_4342_;
goto v___jp_4310_;
}
else
{
v___y_4311_ = v___x_4326_;
v___y_4312_ = v_mag_4325_;
v___y_4313_ = v_isNeg_4324_;
v___y_4314_ = v_v_4333_;
goto v___jp_4310_;
}
}
else
{
v___y_4311_ = v___x_4326_;
v___y_4312_ = v_mag_4325_;
v___y_4313_ = v_isNeg_4324_;
v___y_4314_ = v_v_4333_;
goto v___jp_4310_;
}
}
}
v___jp_4344_:
{
uint64_t v___x_4346_; lean_object* v___x_4347_; uint64_t v___x_4348_; uint8_t v___x_4349_; 
v___x_4346_ = lean_int32_to_int64(v___y_4345_);
v___x_4347_ = lean_unsigned_to_nat(0u);
v___x_4348_ = lean_int64_of_nat(v___x_4347_);
v___x_4349_ = lean_int64_dec_lt(v___x_4346_, v___x_4348_);
if (v___x_4349_ == 0)
{
lean_object* v___x_4350_; 
v___x_4350_ = l_Lean_Runtime_Big_ofUInt64(v___x_4346_);
v_isNeg_4324_ = v___x_4349_;
v_mag_4325_ = v___x_4350_;
goto v___jp_4323_;
}
else
{
uint64_t v___x_4351_; uint64_t v___x_4352_; lean_object* v___x_4353_; 
v___x_4351_ = 0ULL;
v___x_4352_ = lean_uint64_sub(v___x_4351_, v___x_4346_);
v___x_4353_ = l_Lean_Runtime_Big_ofUInt64(v___x_4352_);
v_isNeg_4324_ = v___x_4343_;
v_mag_4325_ = v___x_4353_;
goto v___jp_4323_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intEq___boxed(lean_object* v_a_4370_, lean_object* v_b_4371_){
_start:
{
uint8_t v_res_4372_; lean_object* v_r_4373_; 
v_res_4372_ = lean_int_big_eq(v_a_4370_, v_b_4371_);
lean_dec(v_b_4371_);
lean_dec(v_a_4370_);
v_r_4373_ = lean_box(v_res_4372_);
return v_r_4373_;
}
}
LEAN_EXPORT uint8_t lean_int_big_le(lean_object* v_a_4374_, lean_object* v_b_4375_){
_start:
{
uint8_t v___y_4377_; uint8_t v___y_4385_; lean_object* v___y_4389_; uint8_t v___y_4390_; lean_object* v___y_4391_; uint8_t v___y_4402_; lean_object* v___y_4403_; lean_object* v_mag_4404_; uint8_t v___y_4407_; lean_object* v___y_4408_; uint8_t v_isNeg_4409_; lean_object* v_mag_4410_; uint8_t v___y_4413_; uint8_t v___y_4414_; lean_object* v___y_4415_; uint32_t v___y_4416_; uint8_t v_isNeg_4426_; lean_object* v_mag_4427_; uint8_t v___x_4445_; uint32_t v___y_4447_; 
v___x_4445_ = lean_is_scalar(v_a_4374_);
if (v___x_4445_ == 0)
{
size_t v___x_4456_; size_t v___x_4457_; size_t v___x_4458_; size_t v___x_4459_; uint8_t v___x_4460_; 
v___x_4456_ = lean_sarray_size(v_a_4374_);
v___x_4457_ = ((size_t)7ULL);
v___x_4458_ = lean_usize_land(v___x_4456_, v___x_4457_);
v___x_4459_ = ((size_t)1ULL);
v___x_4460_ = lean_usize_dec_eq(v___x_4458_, v___x_4459_);
lean_inc(v_a_4374_);
v_isNeg_4426_ = v___x_4460_;
v_mag_4427_ = v_a_4374_;
goto v___jp_4425_;
}
else
{
size_t v___x_4461_; uint32_t v_v_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; uint8_t v___x_4465_; 
v___x_4461_ = lean_unbox(v_a_4374_);
v_v_4462_ = lean_usize_to_uint32(v___x_4461_);
v___x_4463_ = l_System_Platform_numBits;
v___x_4464_ = lean_unsigned_to_nat(64u);
v___x_4465_ = lean_nat_dec_eq(v___x_4463_, v___x_4464_);
if (v___x_4465_ == 0)
{
uint32_t v___x_4466_; uint32_t v___x_4467_; uint32_t v___x_4468_; uint8_t v___x_4469_; 
v___x_4466_ = 1073741824;
v___x_4467_ = lean_uint32_land(v_v_4462_, v___x_4466_);
v___x_4468_ = 0;
v___x_4469_ = lean_uint32_dec_eq(v___x_4467_, v___x_4468_);
if (v___x_4469_ == 0)
{
uint32_t v___x_4470_; uint32_t v___x_4471_; 
v___x_4470_ = 2147483648;
v___x_4471_ = lean_uint32_lor(v_v_4462_, v___x_4470_);
v___y_4447_ = v___x_4471_;
goto v___jp_4446_;
}
else
{
v___y_4447_ = v_v_4462_;
goto v___jp_4446_;
}
}
else
{
v___y_4447_ = v_v_4462_;
goto v___jp_4446_;
}
}
v___jp_4376_:
{
lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4378_ = lean_box(v___y_4377_);
v___x_4379_ = lean_obj_tag_nat(v___x_4378_);
lean_dec(v___x_4378_);
v___x_4380_ = lean_unsigned_to_nat(2u);
v___x_4381_ = lean_nat_dec_eq(v___x_4379_, v___x_4380_);
if (v___x_4381_ == 0)
{
uint8_t v___x_4382_; 
v___x_4382_ = 1;
return v___x_4382_;
}
else
{
uint8_t v___x_4383_; 
v___x_4383_ = 0;
return v___x_4383_;
}
}
v___jp_4384_:
{
if (v___y_4385_ == 0)
{
uint8_t v___x_4386_; 
v___x_4386_ = 2;
v___y_4377_ = v___x_4386_;
goto v___jp_4376_;
}
else
{
uint8_t v___x_4387_; 
v___x_4387_ = 0;
v___y_4377_ = v___x_4387_;
goto v___jp_4376_;
}
}
v___jp_4388_:
{
size_t v___x_4392_; size_t v___x_4393_; size_t v___x_4394_; size_t v___x_4395_; uint8_t v___x_4396_; 
v___x_4392_ = lean_sarray_size(v___y_4391_);
lean_dec_ref(v___y_4391_);
v___x_4393_ = ((size_t)3ULL);
v___x_4394_ = lean_usize_shift_right(v___x_4392_, v___x_4393_);
v___x_4395_ = ((size_t)0ULL);
v___x_4396_ = lean_usize_dec_eq(v___x_4394_, v___x_4395_);
if (v___x_4396_ == 0)
{
lean_dec_ref(v___y_4389_);
v___y_4385_ = v___y_4390_;
goto v___jp_4384_;
}
else
{
size_t v___x_4397_; size_t v___x_4398_; uint8_t v___x_4399_; 
v___x_4397_ = lean_sarray_size(v___y_4389_);
lean_dec_ref(v___y_4389_);
v___x_4398_ = lean_usize_shift_right(v___x_4397_, v___x_4393_);
v___x_4399_ = lean_usize_dec_eq(v___x_4398_, v___x_4395_);
if (v___x_4399_ == 0)
{
v___y_4385_ = v___y_4390_;
goto v___jp_4384_;
}
else
{
uint8_t v___x_4400_; 
v___x_4400_ = 1;
v___y_4377_ = v___x_4400_;
goto v___jp_4376_;
}
}
}
v___jp_4401_:
{
if (v___y_4402_ == 0)
{
uint8_t v___x_4405_; 
v___x_4405_ = l_Lean_Runtime_Big_cmp(v___y_4403_, v_mag_4404_);
lean_dec_ref(v_mag_4404_);
lean_dec_ref(v___y_4403_);
v___y_4377_ = v___x_4405_;
goto v___jp_4376_;
}
else
{
v___y_4389_ = v_mag_4404_;
v___y_4390_ = v___y_4402_;
v___y_4391_ = v___y_4403_;
goto v___jp_4388_;
}
}
v___jp_4406_:
{
if (v_isNeg_4409_ == 0)
{
v___y_4402_ = v___y_4407_;
v___y_4403_ = v___y_4408_;
v_mag_4404_ = v_mag_4410_;
goto v___jp_4401_;
}
else
{
if (v___y_4407_ == 0)
{
v___y_4389_ = v_mag_4410_;
v___y_4390_ = v___y_4407_;
v___y_4391_ = v___y_4408_;
goto v___jp_4388_;
}
else
{
uint8_t v___x_4411_; 
v___x_4411_ = l_Lean_Runtime_Big_cmp(v_mag_4410_, v___y_4408_);
lean_dec_ref(v___y_4408_);
lean_dec_ref(v_mag_4410_);
v___y_4377_ = v___x_4411_;
goto v___jp_4376_;
}
}
}
v___jp_4412_:
{
uint64_t v___x_4417_; lean_object* v___x_4418_; uint64_t v___x_4419_; uint8_t v___x_4420_; 
v___x_4417_ = lean_int32_to_int64(v___y_4416_);
v___x_4418_ = lean_unsigned_to_nat(0u);
v___x_4419_ = lean_int64_of_nat(v___x_4418_);
v___x_4420_ = lean_int64_dec_lt(v___x_4417_, v___x_4419_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; 
v___x_4421_ = l_Lean_Runtime_Big_ofUInt64(v___x_4417_);
v___y_4402_ = v___y_4413_;
v___y_4403_ = v___y_4415_;
v_mag_4404_ = v___x_4421_;
goto v___jp_4401_;
}
else
{
uint64_t v___x_4422_; uint64_t v___x_4423_; lean_object* v___x_4424_; 
v___x_4422_ = 0ULL;
v___x_4423_ = lean_uint64_sub(v___x_4422_, v___x_4417_);
v___x_4424_ = l_Lean_Runtime_Big_ofUInt64(v___x_4423_);
v___y_4407_ = v___y_4413_;
v___y_4408_ = v___y_4415_;
v_isNeg_4409_ = v___y_4414_;
v_mag_4410_ = v___x_4424_;
goto v___jp_4406_;
}
}
v___jp_4425_:
{
uint8_t v___x_4428_; 
v___x_4428_ = lean_is_scalar(v_b_4375_);
if (v___x_4428_ == 0)
{
size_t v___x_4429_; size_t v___x_4430_; size_t v___x_4431_; size_t v___x_4432_; uint8_t v___x_4433_; 
v___x_4429_ = lean_sarray_size(v_b_4375_);
v___x_4430_ = ((size_t)7ULL);
v___x_4431_ = lean_usize_land(v___x_4429_, v___x_4430_);
v___x_4432_ = ((size_t)1ULL);
v___x_4433_ = lean_usize_dec_eq(v___x_4431_, v___x_4432_);
lean_inc(v_b_4375_);
v___y_4407_ = v_isNeg_4426_;
v___y_4408_ = v_mag_4427_;
v_isNeg_4409_ = v___x_4433_;
v_mag_4410_ = v_b_4375_;
goto v___jp_4406_;
}
else
{
size_t v___x_4434_; uint32_t v_v_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4434_ = lean_unbox(v_b_4375_);
v_v_4435_ = lean_usize_to_uint32(v___x_4434_);
v___x_4436_ = l_System_Platform_numBits;
v___x_4437_ = lean_unsigned_to_nat(64u);
v___x_4438_ = lean_nat_dec_eq(v___x_4436_, v___x_4437_);
if (v___x_4438_ == 0)
{
uint32_t v___x_4439_; uint32_t v___x_4440_; uint32_t v___x_4441_; uint8_t v___x_4442_; 
v___x_4439_ = 1073741824;
v___x_4440_ = lean_uint32_land(v_v_4435_, v___x_4439_);
v___x_4441_ = 0;
v___x_4442_ = lean_uint32_dec_eq(v___x_4440_, v___x_4441_);
if (v___x_4442_ == 0)
{
uint32_t v___x_4443_; uint32_t v___x_4444_; 
v___x_4443_ = 2147483648;
v___x_4444_ = lean_uint32_lor(v_v_4435_, v___x_4443_);
v___y_4413_ = v_isNeg_4426_;
v___y_4414_ = v___x_4428_;
v___y_4415_ = v_mag_4427_;
v___y_4416_ = v___x_4444_;
goto v___jp_4412_;
}
else
{
v___y_4413_ = v_isNeg_4426_;
v___y_4414_ = v___x_4428_;
v___y_4415_ = v_mag_4427_;
v___y_4416_ = v_v_4435_;
goto v___jp_4412_;
}
}
else
{
v___y_4413_ = v_isNeg_4426_;
v___y_4414_ = v___x_4428_;
v___y_4415_ = v_mag_4427_;
v___y_4416_ = v_v_4435_;
goto v___jp_4412_;
}
}
}
v___jp_4446_:
{
uint64_t v___x_4448_; lean_object* v___x_4449_; uint64_t v___x_4450_; uint8_t v___x_4451_; 
v___x_4448_ = lean_int32_to_int64(v___y_4447_);
v___x_4449_ = lean_unsigned_to_nat(0u);
v___x_4450_ = lean_int64_of_nat(v___x_4449_);
v___x_4451_ = lean_int64_dec_lt(v___x_4448_, v___x_4450_);
if (v___x_4451_ == 0)
{
lean_object* v___x_4452_; 
v___x_4452_ = l_Lean_Runtime_Big_ofUInt64(v___x_4448_);
v_isNeg_4426_ = v___x_4451_;
v_mag_4427_ = v___x_4452_;
goto v___jp_4425_;
}
else
{
uint64_t v___x_4453_; uint64_t v___x_4454_; lean_object* v___x_4455_; 
v___x_4453_ = 0ULL;
v___x_4454_ = lean_uint64_sub(v___x_4453_, v___x_4448_);
v___x_4455_ = l_Lean_Runtime_Big_ofUInt64(v___x_4454_);
v_isNeg_4426_ = v___x_4445_;
v_mag_4427_ = v___x_4455_;
goto v___jp_4425_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intLe___boxed(lean_object* v_a_4472_, lean_object* v_b_4473_){
_start:
{
uint8_t v_res_4474_; lean_object* v_r_4475_; 
v_res_4474_ = lean_int_big_le(v_a_4472_, v_b_4473_);
lean_dec(v_b_4473_);
lean_dec(v_a_4472_);
v_r_4475_ = lean_box(v_res_4474_);
return v_r_4475_;
}
}
LEAN_EXPORT uint8_t lean_int_big_lt(lean_object* v_a_4476_, lean_object* v_b_4477_){
_start:
{
uint8_t v___y_4479_; uint8_t v___y_4485_; uint8_t v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; uint8_t v___y_4502_; lean_object* v___y_4503_; lean_object* v_mag_4504_; uint8_t v___y_4507_; lean_object* v___y_4508_; uint8_t v_isNeg_4509_; lean_object* v_mag_4510_; uint8_t v___y_4513_; uint8_t v___y_4514_; lean_object* v___y_4515_; uint32_t v___y_4516_; uint8_t v_isNeg_4526_; lean_object* v_mag_4527_; uint8_t v___x_4545_; uint32_t v___y_4547_; 
v___x_4545_ = lean_is_scalar(v_a_4476_);
if (v___x_4545_ == 0)
{
size_t v___x_4556_; size_t v___x_4557_; size_t v___x_4558_; size_t v___x_4559_; uint8_t v___x_4560_; 
v___x_4556_ = lean_sarray_size(v_a_4476_);
v___x_4557_ = ((size_t)7ULL);
v___x_4558_ = lean_usize_land(v___x_4556_, v___x_4557_);
v___x_4559_ = ((size_t)1ULL);
v___x_4560_ = lean_usize_dec_eq(v___x_4558_, v___x_4559_);
lean_inc(v_a_4476_);
v_isNeg_4526_ = v___x_4560_;
v_mag_4527_ = v_a_4476_;
goto v___jp_4525_;
}
else
{
size_t v___x_4561_; uint32_t v_v_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; uint8_t v___x_4565_; 
v___x_4561_ = lean_unbox(v_a_4476_);
v_v_4562_ = lean_usize_to_uint32(v___x_4561_);
v___x_4563_ = l_System_Platform_numBits;
v___x_4564_ = lean_unsigned_to_nat(64u);
v___x_4565_ = lean_nat_dec_eq(v___x_4563_, v___x_4564_);
if (v___x_4565_ == 0)
{
uint32_t v___x_4566_; uint32_t v___x_4567_; uint32_t v___x_4568_; uint8_t v___x_4569_; 
v___x_4566_ = 1073741824;
v___x_4567_ = lean_uint32_land(v_v_4562_, v___x_4566_);
v___x_4568_ = 0;
v___x_4569_ = lean_uint32_dec_eq(v___x_4567_, v___x_4568_);
if (v___x_4569_ == 0)
{
uint32_t v___x_4570_; uint32_t v___x_4571_; 
v___x_4570_ = 2147483648;
v___x_4571_ = lean_uint32_lor(v_v_4562_, v___x_4570_);
v___y_4547_ = v___x_4571_;
goto v___jp_4546_;
}
else
{
v___y_4547_ = v_v_4562_;
goto v___jp_4546_;
}
}
else
{
v___y_4547_ = v_v_4562_;
goto v___jp_4546_;
}
}
v___jp_4478_:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4480_ = lean_box(v___y_4479_);
v___x_4481_ = lean_obj_tag_nat(v___x_4480_);
lean_dec(v___x_4480_);
v___x_4482_ = lean_unsigned_to_nat(0u);
v___x_4483_ = lean_nat_dec_eq(v___x_4481_, v___x_4482_);
return v___x_4483_;
}
v___jp_4484_:
{
if (v___y_4485_ == 0)
{
uint8_t v___x_4486_; 
v___x_4486_ = 2;
v___y_4479_ = v___x_4486_;
goto v___jp_4478_;
}
else
{
uint8_t v___x_4487_; 
v___x_4487_ = 0;
v___y_4479_ = v___x_4487_;
goto v___jp_4478_;
}
}
v___jp_4488_:
{
size_t v___x_4492_; size_t v___x_4493_; size_t v___x_4494_; size_t v___x_4495_; uint8_t v___x_4496_; 
v___x_4492_ = lean_sarray_size(v___y_4490_);
lean_dec_ref(v___y_4490_);
v___x_4493_ = ((size_t)3ULL);
v___x_4494_ = lean_usize_shift_right(v___x_4492_, v___x_4493_);
v___x_4495_ = ((size_t)0ULL);
v___x_4496_ = lean_usize_dec_eq(v___x_4494_, v___x_4495_);
if (v___x_4496_ == 0)
{
lean_dec_ref(v___y_4491_);
v___y_4485_ = v___y_4489_;
goto v___jp_4484_;
}
else
{
size_t v___x_4497_; size_t v___x_4498_; uint8_t v___x_4499_; 
v___x_4497_ = lean_sarray_size(v___y_4491_);
lean_dec_ref(v___y_4491_);
v___x_4498_ = lean_usize_shift_right(v___x_4497_, v___x_4493_);
v___x_4499_ = lean_usize_dec_eq(v___x_4498_, v___x_4495_);
if (v___x_4499_ == 0)
{
v___y_4485_ = v___y_4489_;
goto v___jp_4484_;
}
else
{
uint8_t v___x_4500_; 
v___x_4500_ = 1;
v___y_4479_ = v___x_4500_;
goto v___jp_4478_;
}
}
}
v___jp_4501_:
{
if (v___y_4502_ == 0)
{
uint8_t v___x_4505_; 
v___x_4505_ = l_Lean_Runtime_Big_cmp(v___y_4503_, v_mag_4504_);
lean_dec_ref(v_mag_4504_);
lean_dec_ref(v___y_4503_);
v___y_4479_ = v___x_4505_;
goto v___jp_4478_;
}
else
{
v___y_4489_ = v___y_4502_;
v___y_4490_ = v___y_4503_;
v___y_4491_ = v_mag_4504_;
goto v___jp_4488_;
}
}
v___jp_4506_:
{
if (v_isNeg_4509_ == 0)
{
v___y_4502_ = v___y_4507_;
v___y_4503_ = v___y_4508_;
v_mag_4504_ = v_mag_4510_;
goto v___jp_4501_;
}
else
{
if (v___y_4507_ == 0)
{
v___y_4489_ = v___y_4507_;
v___y_4490_ = v___y_4508_;
v___y_4491_ = v_mag_4510_;
goto v___jp_4488_;
}
else
{
uint8_t v___x_4511_; 
v___x_4511_ = l_Lean_Runtime_Big_cmp(v_mag_4510_, v___y_4508_);
lean_dec_ref(v___y_4508_);
lean_dec_ref(v_mag_4510_);
v___y_4479_ = v___x_4511_;
goto v___jp_4478_;
}
}
}
v___jp_4512_:
{
uint64_t v___x_4517_; lean_object* v___x_4518_; uint64_t v___x_4519_; uint8_t v___x_4520_; 
v___x_4517_ = lean_int32_to_int64(v___y_4516_);
v___x_4518_ = lean_unsigned_to_nat(0u);
v___x_4519_ = lean_int64_of_nat(v___x_4518_);
v___x_4520_ = lean_int64_dec_lt(v___x_4517_, v___x_4519_);
if (v___x_4520_ == 0)
{
lean_object* v___x_4521_; 
v___x_4521_ = l_Lean_Runtime_Big_ofUInt64(v___x_4517_);
v___y_4502_ = v___y_4513_;
v___y_4503_ = v___y_4515_;
v_mag_4504_ = v___x_4521_;
goto v___jp_4501_;
}
else
{
uint64_t v___x_4522_; uint64_t v___x_4523_; lean_object* v___x_4524_; 
v___x_4522_ = 0ULL;
v___x_4523_ = lean_uint64_sub(v___x_4522_, v___x_4517_);
v___x_4524_ = l_Lean_Runtime_Big_ofUInt64(v___x_4523_);
v___y_4507_ = v___y_4513_;
v___y_4508_ = v___y_4515_;
v_isNeg_4509_ = v___y_4514_;
v_mag_4510_ = v___x_4524_;
goto v___jp_4506_;
}
}
v___jp_4525_:
{
uint8_t v___x_4528_; 
v___x_4528_ = lean_is_scalar(v_b_4477_);
if (v___x_4528_ == 0)
{
size_t v___x_4529_; size_t v___x_4530_; size_t v___x_4531_; size_t v___x_4532_; uint8_t v___x_4533_; 
v___x_4529_ = lean_sarray_size(v_b_4477_);
v___x_4530_ = ((size_t)7ULL);
v___x_4531_ = lean_usize_land(v___x_4529_, v___x_4530_);
v___x_4532_ = ((size_t)1ULL);
v___x_4533_ = lean_usize_dec_eq(v___x_4531_, v___x_4532_);
lean_inc(v_b_4477_);
v___y_4507_ = v_isNeg_4526_;
v___y_4508_ = v_mag_4527_;
v_isNeg_4509_ = v___x_4533_;
v_mag_4510_ = v_b_4477_;
goto v___jp_4506_;
}
else
{
size_t v___x_4534_; uint32_t v_v_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; uint8_t v___x_4538_; 
v___x_4534_ = lean_unbox(v_b_4477_);
v_v_4535_ = lean_usize_to_uint32(v___x_4534_);
v___x_4536_ = l_System_Platform_numBits;
v___x_4537_ = lean_unsigned_to_nat(64u);
v___x_4538_ = lean_nat_dec_eq(v___x_4536_, v___x_4537_);
if (v___x_4538_ == 0)
{
uint32_t v___x_4539_; uint32_t v___x_4540_; uint32_t v___x_4541_; uint8_t v___x_4542_; 
v___x_4539_ = 1073741824;
v___x_4540_ = lean_uint32_land(v_v_4535_, v___x_4539_);
v___x_4541_ = 0;
v___x_4542_ = lean_uint32_dec_eq(v___x_4540_, v___x_4541_);
if (v___x_4542_ == 0)
{
uint32_t v___x_4543_; uint32_t v___x_4544_; 
v___x_4543_ = 2147483648;
v___x_4544_ = lean_uint32_lor(v_v_4535_, v___x_4543_);
v___y_4513_ = v_isNeg_4526_;
v___y_4514_ = v___x_4528_;
v___y_4515_ = v_mag_4527_;
v___y_4516_ = v___x_4544_;
goto v___jp_4512_;
}
else
{
v___y_4513_ = v_isNeg_4526_;
v___y_4514_ = v___x_4528_;
v___y_4515_ = v_mag_4527_;
v___y_4516_ = v_v_4535_;
goto v___jp_4512_;
}
}
else
{
v___y_4513_ = v_isNeg_4526_;
v___y_4514_ = v___x_4528_;
v___y_4515_ = v_mag_4527_;
v___y_4516_ = v_v_4535_;
goto v___jp_4512_;
}
}
}
v___jp_4546_:
{
uint64_t v___x_4548_; lean_object* v___x_4549_; uint64_t v___x_4550_; uint8_t v___x_4551_; 
v___x_4548_ = lean_int32_to_int64(v___y_4547_);
v___x_4549_ = lean_unsigned_to_nat(0u);
v___x_4550_ = lean_int64_of_nat(v___x_4549_);
v___x_4551_ = lean_int64_dec_lt(v___x_4548_, v___x_4550_);
if (v___x_4551_ == 0)
{
lean_object* v___x_4552_; 
v___x_4552_ = l_Lean_Runtime_Big_ofUInt64(v___x_4548_);
v_isNeg_4526_ = v___x_4551_;
v_mag_4527_ = v___x_4552_;
goto v___jp_4525_;
}
else
{
uint64_t v___x_4553_; uint64_t v___x_4554_; lean_object* v___x_4555_; 
v___x_4553_ = 0ULL;
v___x_4554_ = lean_uint64_sub(v___x_4553_, v___x_4548_);
v___x_4555_ = l_Lean_Runtime_Big_ofUInt64(v___x_4554_);
v_isNeg_4526_ = v___x_4545_;
v_mag_4527_ = v___x_4555_;
goto v___jp_4525_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intLt___boxed(lean_object* v_a_4572_, lean_object* v_b_4573_){
_start:
{
uint8_t v_res_4574_; lean_object* v_r_4575_; 
v_res_4574_ = lean_int_big_lt(v_a_4572_, v_b_4573_);
lean_dec(v_b_4573_);
lean_dec(v_a_4572_);
v_r_4575_ = lean_box(v_res_4574_);
return v_r_4575_;
}
}
LEAN_EXPORT uint8_t lean_int_big_nonneg(lean_object* v_a_4576_){
_start:
{
uint8_t v___x_4577_; uint32_t v___y_4579_; 
v___x_4577_ = lean_is_scalar(v_a_4576_);
if (v___x_4577_ == 0)
{
size_t v___x_4585_; size_t v___x_4586_; size_t v___x_4587_; size_t v___x_4588_; uint8_t v___x_4589_; 
v___x_4585_ = lean_sarray_size(v_a_4576_);
v___x_4586_ = ((size_t)7ULL);
v___x_4587_ = lean_usize_land(v___x_4585_, v___x_4586_);
v___x_4588_ = ((size_t)1ULL);
v___x_4589_ = lean_usize_dec_eq(v___x_4587_, v___x_4588_);
if (v___x_4589_ == 0)
{
uint8_t v___x_4590_; 
v___x_4590_ = 1;
return v___x_4590_;
}
else
{
return v___x_4577_;
}
}
else
{
size_t v___x_4591_; uint32_t v_v_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; uint8_t v___x_4595_; 
v___x_4591_ = lean_unbox(v_a_4576_);
v_v_4592_ = lean_usize_to_uint32(v___x_4591_);
v___x_4593_ = l_System_Platform_numBits;
v___x_4594_ = lean_unsigned_to_nat(64u);
v___x_4595_ = lean_nat_dec_eq(v___x_4593_, v___x_4594_);
if (v___x_4595_ == 0)
{
uint32_t v___x_4596_; uint32_t v___x_4597_; uint32_t v___x_4598_; uint8_t v___x_4599_; 
v___x_4596_ = 1073741824;
v___x_4597_ = lean_uint32_land(v_v_4592_, v___x_4596_);
v___x_4598_ = 0;
v___x_4599_ = lean_uint32_dec_eq(v___x_4597_, v___x_4598_);
if (v___x_4599_ == 0)
{
uint32_t v___x_4600_; uint32_t v___x_4601_; 
v___x_4600_ = 2147483648;
v___x_4601_ = lean_uint32_lor(v_v_4592_, v___x_4600_);
v___y_4579_ = v___x_4601_;
goto v___jp_4578_;
}
else
{
v___y_4579_ = v_v_4592_;
goto v___jp_4578_;
}
}
else
{
v___y_4579_ = v_v_4592_;
goto v___jp_4578_;
}
}
v___jp_4578_:
{
uint64_t v___x_4580_; lean_object* v___x_4581_; uint64_t v___x_4582_; uint8_t v___x_4583_; 
v___x_4580_ = lean_int32_to_int64(v___y_4579_);
v___x_4581_ = lean_unsigned_to_nat(0u);
v___x_4582_ = lean_int64_of_nat(v___x_4581_);
v___x_4583_ = lean_int64_dec_lt(v___x_4580_, v___x_4582_);
if (v___x_4583_ == 0)
{
return v___x_4577_;
}
else
{
uint8_t v___x_4584_; 
v___x_4584_ = 0;
return v___x_4584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_intNonneg___boxed(lean_object* v_a_4602_){
_start:
{
uint8_t v_res_4603_; lean_object* v_r_4604_; 
v_res_4603_ = lean_int_big_nonneg(v_a_4602_);
lean_dec(v_a_4602_);
v_r_4604_ = lean_box(v_res_4603_);
return v_r_4604_;
}
}
LEAN_EXPORT uint8_t lean_uint8_of_big_nat(lean_object* v_a_4605_){
_start:
{
lean_object* v___y_4607_; uint8_t v___x_4610_; 
v___x_4610_ = lean_is_scalar(v_a_4605_);
if (v___x_4610_ == 0)
{
lean_inc(v_a_4605_);
v___y_4607_ = v_a_4605_;
goto v___jp_4606_;
}
else
{
size_t v___x_4611_; uint64_t v___x_4612_; lean_object* v___x_4613_; 
v___x_4611_ = lean_unbox(v_a_4605_);
v___x_4612_ = lean_usize_to_uint64(v___x_4611_);
v___x_4613_ = l_Lean_Runtime_Big_ofUInt64(v___x_4612_);
v___y_4607_ = v___x_4613_;
goto v___jp_4606_;
}
v___jp_4606_:
{
uint64_t v___x_4608_; uint8_t v___x_4609_; 
v___x_4608_ = l_Lean_Runtime_Big_low64(v___y_4607_);
lean_dec_ref(v___y_4607_);
v___x_4609_ = lean_uint64_to_uint8(v___x_4608_);
return v___x_4609_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint8OfBigNat___boxed(lean_object* v_a_4614_){
_start:
{
uint8_t v_res_4615_; lean_object* v_r_4616_; 
v_res_4615_ = lean_uint8_of_big_nat(v_a_4614_);
lean_dec(v_a_4614_);
v_r_4616_ = lean_box(v_res_4615_);
return v_r_4616_;
}
}
LEAN_EXPORT uint16_t lean_uint16_of_big_nat(lean_object* v_a_4617_){
_start:
{
lean_object* v___y_4619_; uint8_t v___x_4622_; 
v___x_4622_ = lean_is_scalar(v_a_4617_);
if (v___x_4622_ == 0)
{
lean_inc(v_a_4617_);
v___y_4619_ = v_a_4617_;
goto v___jp_4618_;
}
else
{
size_t v___x_4623_; uint64_t v___x_4624_; lean_object* v___x_4625_; 
v___x_4623_ = lean_unbox(v_a_4617_);
v___x_4624_ = lean_usize_to_uint64(v___x_4623_);
v___x_4625_ = l_Lean_Runtime_Big_ofUInt64(v___x_4624_);
v___y_4619_ = v___x_4625_;
goto v___jp_4618_;
}
v___jp_4618_:
{
uint64_t v___x_4620_; uint16_t v___x_4621_; 
v___x_4620_ = l_Lean_Runtime_Big_low64(v___y_4619_);
lean_dec_ref(v___y_4619_);
v___x_4621_ = lean_uint64_to_uint16(v___x_4620_);
return v___x_4621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint16OfBigNat___boxed(lean_object* v_a_4626_){
_start:
{
uint16_t v_res_4627_; lean_object* v_r_4628_; 
v_res_4627_ = lean_uint16_of_big_nat(v_a_4626_);
lean_dec(v_a_4626_);
v_r_4628_ = lean_box(v_res_4627_);
return v_r_4628_;
}
}
LEAN_EXPORT uint32_t lean_uint32_of_big_nat(lean_object* v_a_4629_){
_start:
{
lean_object* v___y_4631_; uint8_t v___x_4634_; 
v___x_4634_ = lean_is_scalar(v_a_4629_);
if (v___x_4634_ == 0)
{
lean_inc(v_a_4629_);
v___y_4631_ = v_a_4629_;
goto v___jp_4630_;
}
else
{
size_t v___x_4635_; uint64_t v___x_4636_; lean_object* v___x_4637_; 
v___x_4635_ = lean_unbox(v_a_4629_);
v___x_4636_ = lean_usize_to_uint64(v___x_4635_);
v___x_4637_ = l_Lean_Runtime_Big_ofUInt64(v___x_4636_);
v___y_4631_ = v___x_4637_;
goto v___jp_4630_;
}
v___jp_4630_:
{
uint64_t v___x_4632_; uint32_t v___x_4633_; 
v___x_4632_ = l_Lean_Runtime_Big_low64(v___y_4631_);
lean_dec_ref(v___y_4631_);
v___x_4633_ = lean_uint64_to_uint32(v___x_4632_);
return v___x_4633_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint32OfBigNat___boxed(lean_object* v_a_4638_){
_start:
{
uint32_t v_res_4639_; lean_object* v_r_4640_; 
v_res_4639_ = lean_uint32_of_big_nat(v_a_4638_);
lean_dec(v_a_4638_);
v_r_4640_ = lean_box_uint32(v_res_4639_);
return v_r_4640_;
}
}
LEAN_EXPORT uint64_t lean_uint64_of_big_nat(lean_object* v_a_4641_){
_start:
{
uint8_t v___x_4642_; 
v___x_4642_ = lean_is_scalar(v_a_4641_);
if (v___x_4642_ == 0)
{
uint64_t v___x_4643_; 
v___x_4643_ = l_Lean_Runtime_Big_low64(v_a_4641_);
return v___x_4643_;
}
else
{
size_t v___x_4644_; uint64_t v___x_4645_; lean_object* v___x_4646_; uint64_t v___x_4647_; 
v___x_4644_ = lean_unbox(v_a_4641_);
v___x_4645_ = lean_usize_to_uint64(v___x_4644_);
v___x_4646_ = l_Lean_Runtime_Big_ofUInt64(v___x_4645_);
v___x_4647_ = l_Lean_Runtime_Big_low64(v___x_4646_);
lean_dec_ref(v___x_4646_);
return v___x_4647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_uint64OfBigNat___boxed(lean_object* v_a_4648_){
_start:
{
uint64_t v_res_4649_; lean_object* v_r_4650_; 
v_res_4649_ = lean_uint64_of_big_nat(v_a_4648_);
lean_dec(v_a_4648_);
v_r_4650_ = lean_box_uint64(v_res_4649_);
return v_r_4650_;
}
}
LEAN_EXPORT size_t lean_usize_of_big_nat(lean_object* v_a_4651_){
_start:
{
lean_object* v___y_4653_; uint8_t v___x_4656_; 
v___x_4656_ = lean_is_scalar(v_a_4651_);
if (v___x_4656_ == 0)
{
lean_inc(v_a_4651_);
v___y_4653_ = v_a_4651_;
goto v___jp_4652_;
}
else
{
size_t v___x_4657_; uint64_t v___x_4658_; lean_object* v___x_4659_; 
v___x_4657_ = lean_unbox(v_a_4651_);
v___x_4658_ = lean_usize_to_uint64(v___x_4657_);
v___x_4659_ = l_Lean_Runtime_Big_ofUInt64(v___x_4658_);
v___y_4653_ = v___x_4659_;
goto v___jp_4652_;
}
v___jp_4652_:
{
uint64_t v___x_4654_; size_t v___x_4655_; 
v___x_4654_ = l_Lean_Runtime_Big_low64(v___y_4653_);
lean_dec_ref(v___y_4653_);
v___x_4655_ = lean_uint64_to_usize(v___x_4654_);
return v___x_4655_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_usizeOfBigNat___boxed(lean_object* v_a_4660_){
_start:
{
size_t v_res_4661_; lean_object* v_r_4662_; 
v_res_4661_ = lean_usize_of_big_nat(v_a_4660_);
lean_dec(v_a_4660_);
v_r_4662_ = lean_box_usize(v_res_4661_);
return v_r_4662_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object* v_a_4663_){
_start:
{
lean_object* v_mag_4665_; uint32_t v___y_4671_; uint8_t v___x_4682_; 
v___x_4682_ = lean_is_scalar(v_a_4663_);
if (v___x_4682_ == 0)
{
size_t v___x_4683_; size_t v___x_4684_; size_t v___x_4685_; size_t v___x_4686_; uint8_t v___x_4687_; 
v___x_4683_ = lean_sarray_size(v_a_4663_);
v___x_4684_ = ((size_t)7ULL);
v___x_4685_ = lean_usize_land(v___x_4683_, v___x_4684_);
v___x_4686_ = ((size_t)1ULL);
v___x_4687_ = lean_usize_dec_eq(v___x_4685_, v___x_4686_);
if (v___x_4687_ == 0)
{
uint64_t v___x_4688_; uint8_t v___x_4689_; 
v___x_4688_ = l_Lean_Runtime_Big_low64(v_a_4663_);
v___x_4689_ = lean_uint64_to_uint8(v___x_4688_);
return v___x_4689_;
}
else
{
lean_inc(v_a_4663_);
v_mag_4665_ = v_a_4663_;
goto v___jp_4664_;
}
}
else
{
size_t v___x_4690_; uint32_t v_v_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; uint8_t v___x_4694_; 
v___x_4690_ = lean_unbox(v_a_4663_);
v_v_4691_ = lean_usize_to_uint32(v___x_4690_);
v___x_4692_ = l_System_Platform_numBits;
v___x_4693_ = lean_unsigned_to_nat(64u);
v___x_4694_ = lean_nat_dec_eq(v___x_4692_, v___x_4693_);
if (v___x_4694_ == 0)
{
uint32_t v___x_4695_; uint32_t v___x_4696_; uint32_t v___x_4697_; uint8_t v___x_4698_; 
v___x_4695_ = 1073741824;
v___x_4696_ = lean_uint32_land(v_v_4691_, v___x_4695_);
v___x_4697_ = 0;
v___x_4698_ = lean_uint32_dec_eq(v___x_4696_, v___x_4697_);
if (v___x_4698_ == 0)
{
uint32_t v___x_4699_; uint32_t v___x_4700_; 
v___x_4699_ = 2147483648;
v___x_4700_ = lean_uint32_lor(v_v_4691_, v___x_4699_);
v___y_4671_ = v___x_4700_;
goto v___jp_4670_;
}
else
{
v___y_4671_ = v_v_4691_;
goto v___jp_4670_;
}
}
else
{
v___y_4671_ = v_v_4691_;
goto v___jp_4670_;
}
}
v___jp_4664_:
{
uint64_t v___x_4666_; uint64_t v___x_4667_; uint64_t v___x_4668_; uint8_t v___x_4669_; 
v___x_4666_ = 0ULL;
v___x_4667_ = l_Lean_Runtime_Big_low64(v_mag_4665_);
lean_dec_ref(v_mag_4665_);
v___x_4668_ = lean_uint64_sub(v___x_4666_, v___x_4667_);
v___x_4669_ = lean_uint64_to_uint8(v___x_4668_);
return v___x_4669_;
}
v___jp_4670_:
{
uint64_t v___x_4672_; lean_object* v___x_4673_; uint64_t v___x_4674_; uint8_t v___x_4675_; 
v___x_4672_ = lean_int32_to_int64(v___y_4671_);
v___x_4673_ = lean_unsigned_to_nat(0u);
v___x_4674_ = lean_int64_of_nat(v___x_4673_);
v___x_4675_ = lean_int64_dec_lt(v___x_4672_, v___x_4674_);
if (v___x_4675_ == 0)
{
lean_object* v___x_4676_; uint64_t v___x_4677_; uint8_t v___x_4678_; 
v___x_4676_ = l_Lean_Runtime_Big_ofUInt64(v___x_4672_);
v___x_4677_ = l_Lean_Runtime_Big_low64(v___x_4676_);
lean_dec_ref(v___x_4676_);
v___x_4678_ = lean_uint64_to_uint8(v___x_4677_);
return v___x_4678_;
}
else
{
uint64_t v___x_4679_; uint64_t v___x_4680_; lean_object* v___x_4681_; 
v___x_4679_ = 0ULL;
v___x_4680_ = lean_uint64_sub(v___x_4679_, v___x_4672_);
v___x_4681_ = l_Lean_Runtime_Big_ofUInt64(v___x_4680_);
v_mag_4665_ = v___x_4681_;
goto v___jp_4664_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int8OfBigInt___boxed(lean_object* v_a_4701_){
_start:
{
uint8_t v_res_4702_; lean_object* v_r_4703_; 
v_res_4702_ = lean_bignum_int8_of_big_int(v_a_4701_);
lean_dec(v_a_4701_);
v_r_4703_ = lean_box(v_res_4702_);
return v_r_4703_;
}
}
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object* v_a_4704_){
_start:
{
lean_object* v_mag_4706_; uint32_t v___y_4712_; uint8_t v___x_4723_; 
v___x_4723_ = lean_is_scalar(v_a_4704_);
if (v___x_4723_ == 0)
{
size_t v___x_4724_; size_t v___x_4725_; size_t v___x_4726_; size_t v___x_4727_; uint8_t v___x_4728_; 
v___x_4724_ = lean_sarray_size(v_a_4704_);
v___x_4725_ = ((size_t)7ULL);
v___x_4726_ = lean_usize_land(v___x_4724_, v___x_4725_);
v___x_4727_ = ((size_t)1ULL);
v___x_4728_ = lean_usize_dec_eq(v___x_4726_, v___x_4727_);
if (v___x_4728_ == 0)
{
uint64_t v___x_4729_; uint16_t v___x_4730_; 
v___x_4729_ = l_Lean_Runtime_Big_low64(v_a_4704_);
v___x_4730_ = lean_uint64_to_uint16(v___x_4729_);
return v___x_4730_;
}
else
{
lean_inc(v_a_4704_);
v_mag_4706_ = v_a_4704_;
goto v___jp_4705_;
}
}
else
{
size_t v___x_4731_; uint32_t v_v_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4731_ = lean_unbox(v_a_4704_);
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
v___y_4712_ = v___x_4741_;
goto v___jp_4711_;
}
else
{
v___y_4712_ = v_v_4732_;
goto v___jp_4711_;
}
}
else
{
v___y_4712_ = v_v_4732_;
goto v___jp_4711_;
}
}
v___jp_4705_:
{
uint64_t v___x_4707_; uint64_t v___x_4708_; uint64_t v___x_4709_; uint16_t v___x_4710_; 
v___x_4707_ = 0ULL;
v___x_4708_ = l_Lean_Runtime_Big_low64(v_mag_4706_);
lean_dec_ref(v_mag_4706_);
v___x_4709_ = lean_uint64_sub(v___x_4707_, v___x_4708_);
v___x_4710_ = lean_uint64_to_uint16(v___x_4709_);
return v___x_4710_;
}
v___jp_4711_:
{
uint64_t v___x_4713_; lean_object* v___x_4714_; uint64_t v___x_4715_; uint8_t v___x_4716_; 
v___x_4713_ = lean_int32_to_int64(v___y_4712_);
v___x_4714_ = lean_unsigned_to_nat(0u);
v___x_4715_ = lean_int64_of_nat(v___x_4714_);
v___x_4716_ = lean_int64_dec_lt(v___x_4713_, v___x_4715_);
if (v___x_4716_ == 0)
{
lean_object* v___x_4717_; uint64_t v___x_4718_; uint16_t v___x_4719_; 
v___x_4717_ = l_Lean_Runtime_Big_ofUInt64(v___x_4713_);
v___x_4718_ = l_Lean_Runtime_Big_low64(v___x_4717_);
lean_dec_ref(v___x_4717_);
v___x_4719_ = lean_uint64_to_uint16(v___x_4718_);
return v___x_4719_;
}
else
{
uint64_t v___x_4720_; uint64_t v___x_4721_; lean_object* v___x_4722_; 
v___x_4720_ = 0ULL;
v___x_4721_ = lean_uint64_sub(v___x_4720_, v___x_4713_);
v___x_4722_ = l_Lean_Runtime_Big_ofUInt64(v___x_4721_);
v_mag_4706_ = v___x_4722_;
goto v___jp_4705_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int16OfBigInt___boxed(lean_object* v_a_4742_){
_start:
{
uint16_t v_res_4743_; lean_object* v_r_4744_; 
v_res_4743_ = lean_bignum_int16_of_big_int(v_a_4742_);
lean_dec(v_a_4742_);
v_r_4744_ = lean_box(v_res_4743_);
return v_r_4744_;
}
}
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object* v_a_4745_){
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
uint64_t v___x_4770_; uint32_t v___x_4771_; 
v___x_4770_ = l_Lean_Runtime_Big_low64(v_a_4745_);
v___x_4771_ = lean_uint64_to_uint32(v___x_4770_);
return v___x_4771_;
}
else
{
lean_inc(v_a_4745_);
v_mag_4747_ = v_a_4745_;
goto v___jp_4746_;
}
}
else
{
size_t v___x_4772_; uint32_t v_v_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4772_ = lean_unbox(v_a_4745_);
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
uint64_t v___x_4748_; uint64_t v___x_4749_; uint64_t v___x_4750_; uint32_t v___x_4751_; 
v___x_4748_ = 0ULL;
v___x_4749_ = l_Lean_Runtime_Big_low64(v_mag_4747_);
lean_dec_ref(v_mag_4747_);
v___x_4750_ = lean_uint64_sub(v___x_4748_, v___x_4749_);
v___x_4751_ = lean_uint64_to_uint32(v___x_4750_);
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
lean_object* v___x_4758_; uint64_t v___x_4759_; uint32_t v___x_4760_; 
v___x_4758_ = l_Lean_Runtime_Big_ofUInt64(v___x_4754_);
v___x_4759_ = l_Lean_Runtime_Big_low64(v___x_4758_);
lean_dec_ref(v___x_4758_);
v___x_4760_ = lean_uint64_to_uint32(v___x_4759_);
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
LEAN_EXPORT lean_object* l_Lean_Runtime_int32OfBigInt___boxed(lean_object* v_a_4783_){
_start:
{
uint32_t v_res_4784_; lean_object* v_r_4785_; 
v_res_4784_ = lean_bignum_int32_of_big_int(v_a_4783_);
lean_dec(v_a_4783_);
v_r_4785_ = lean_box_uint32(v_res_4784_);
return v_r_4785_;
}
}
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object* v_a_4786_){
_start:
{
lean_object* v_mag_4788_; uint32_t v___y_4793_; uint8_t v___x_4803_; 
v___x_4803_ = lean_is_scalar(v_a_4786_);
if (v___x_4803_ == 0)
{
size_t v___x_4804_; size_t v___x_4805_; size_t v___x_4806_; size_t v___x_4807_; uint8_t v___x_4808_; 
v___x_4804_ = lean_sarray_size(v_a_4786_);
v___x_4805_ = ((size_t)7ULL);
v___x_4806_ = lean_usize_land(v___x_4804_, v___x_4805_);
v___x_4807_ = ((size_t)1ULL);
v___x_4808_ = lean_usize_dec_eq(v___x_4806_, v___x_4807_);
if (v___x_4808_ == 0)
{
uint64_t v___x_4809_; 
v___x_4809_ = l_Lean_Runtime_Big_low64(v_a_4786_);
return v___x_4809_;
}
else
{
lean_inc(v_a_4786_);
v_mag_4788_ = v_a_4786_;
goto v___jp_4787_;
}
}
else
{
size_t v___x_4810_; uint32_t v_v_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; uint8_t v___x_4814_; 
v___x_4810_ = lean_unbox(v_a_4786_);
v_v_4811_ = lean_usize_to_uint32(v___x_4810_);
v___x_4812_ = l_System_Platform_numBits;
v___x_4813_ = lean_unsigned_to_nat(64u);
v___x_4814_ = lean_nat_dec_eq(v___x_4812_, v___x_4813_);
if (v___x_4814_ == 0)
{
uint32_t v___x_4815_; uint32_t v___x_4816_; uint32_t v___x_4817_; uint8_t v___x_4818_; 
v___x_4815_ = 1073741824;
v___x_4816_ = lean_uint32_land(v_v_4811_, v___x_4815_);
v___x_4817_ = 0;
v___x_4818_ = lean_uint32_dec_eq(v___x_4816_, v___x_4817_);
if (v___x_4818_ == 0)
{
uint32_t v___x_4819_; uint32_t v___x_4820_; 
v___x_4819_ = 2147483648;
v___x_4820_ = lean_uint32_lor(v_v_4811_, v___x_4819_);
v___y_4793_ = v___x_4820_;
goto v___jp_4792_;
}
else
{
v___y_4793_ = v_v_4811_;
goto v___jp_4792_;
}
}
else
{
v___y_4793_ = v_v_4811_;
goto v___jp_4792_;
}
}
v___jp_4787_:
{
uint64_t v___x_4789_; uint64_t v___x_4790_; uint64_t v___x_4791_; 
v___x_4789_ = 0ULL;
v___x_4790_ = l_Lean_Runtime_Big_low64(v_mag_4788_);
lean_dec_ref(v_mag_4788_);
v___x_4791_ = lean_uint64_sub(v___x_4789_, v___x_4790_);
return v___x_4791_;
}
v___jp_4792_:
{
uint64_t v___x_4794_; lean_object* v___x_4795_; uint64_t v___x_4796_; uint8_t v___x_4797_; 
v___x_4794_ = lean_int32_to_int64(v___y_4793_);
v___x_4795_ = lean_unsigned_to_nat(0u);
v___x_4796_ = lean_int64_of_nat(v___x_4795_);
v___x_4797_ = lean_int64_dec_lt(v___x_4794_, v___x_4796_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; uint64_t v___x_4799_; 
v___x_4798_ = l_Lean_Runtime_Big_ofUInt64(v___x_4794_);
v___x_4799_ = l_Lean_Runtime_Big_low64(v___x_4798_);
lean_dec_ref(v___x_4798_);
return v___x_4799_;
}
else
{
uint64_t v___x_4800_; uint64_t v___x_4801_; lean_object* v___x_4802_; 
v___x_4800_ = 0ULL;
v___x_4801_ = lean_uint64_sub(v___x_4800_, v___x_4794_);
v___x_4802_ = l_Lean_Runtime_Big_ofUInt64(v___x_4801_);
v_mag_4788_ = v___x_4802_;
goto v___jp_4787_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_int64OfBigInt___boxed(lean_object* v_a_4821_){
_start:
{
uint64_t v_res_4822_; lean_object* v_r_4823_; 
v_res_4822_ = lean_bignum_int64_of_big_int(v_a_4821_);
lean_dec(v_a_4821_);
v_r_4823_ = lean_box_uint64(v_res_4822_);
return v_r_4823_;
}
}
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object* v_a_4824_){
_start:
{
lean_object* v_mag_4826_; uint32_t v___y_4832_; uint8_t v___x_4843_; 
v___x_4843_ = lean_is_scalar(v_a_4824_);
if (v___x_4843_ == 0)
{
size_t v___x_4844_; size_t v___x_4845_; size_t v___x_4846_; size_t v___x_4847_; uint8_t v___x_4848_; 
v___x_4844_ = lean_sarray_size(v_a_4824_);
v___x_4845_ = ((size_t)7ULL);
v___x_4846_ = lean_usize_land(v___x_4844_, v___x_4845_);
v___x_4847_ = ((size_t)1ULL);
v___x_4848_ = lean_usize_dec_eq(v___x_4846_, v___x_4847_);
if (v___x_4848_ == 0)
{
uint64_t v___x_4849_; size_t v___x_4850_; 
v___x_4849_ = l_Lean_Runtime_Big_low64(v_a_4824_);
v___x_4850_ = lean_uint64_to_usize(v___x_4849_);
return v___x_4850_;
}
else
{
lean_inc(v_a_4824_);
v_mag_4826_ = v_a_4824_;
goto v___jp_4825_;
}
}
else
{
size_t v___x_4851_; uint32_t v_v_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; uint8_t v___x_4855_; 
v___x_4851_ = lean_unbox(v_a_4824_);
v_v_4852_ = lean_usize_to_uint32(v___x_4851_);
v___x_4853_ = l_System_Platform_numBits;
v___x_4854_ = lean_unsigned_to_nat(64u);
v___x_4855_ = lean_nat_dec_eq(v___x_4853_, v___x_4854_);
if (v___x_4855_ == 0)
{
uint32_t v___x_4856_; uint32_t v___x_4857_; uint32_t v___x_4858_; uint8_t v___x_4859_; 
v___x_4856_ = 1073741824;
v___x_4857_ = lean_uint32_land(v_v_4852_, v___x_4856_);
v___x_4858_ = 0;
v___x_4859_ = lean_uint32_dec_eq(v___x_4857_, v___x_4858_);
if (v___x_4859_ == 0)
{
uint32_t v___x_4860_; uint32_t v___x_4861_; 
v___x_4860_ = 2147483648;
v___x_4861_ = lean_uint32_lor(v_v_4852_, v___x_4860_);
v___y_4832_ = v___x_4861_;
goto v___jp_4831_;
}
else
{
v___y_4832_ = v_v_4852_;
goto v___jp_4831_;
}
}
else
{
v___y_4832_ = v_v_4852_;
goto v___jp_4831_;
}
}
v___jp_4825_:
{
uint64_t v___x_4827_; uint64_t v___x_4828_; uint64_t v___x_4829_; size_t v___x_4830_; 
v___x_4827_ = 0ULL;
v___x_4828_ = l_Lean_Runtime_Big_low64(v_mag_4826_);
lean_dec_ref(v_mag_4826_);
v___x_4829_ = lean_uint64_sub(v___x_4827_, v___x_4828_);
v___x_4830_ = lean_uint64_to_usize(v___x_4829_);
return v___x_4830_;
}
v___jp_4831_:
{
uint64_t v___x_4833_; lean_object* v___x_4834_; uint64_t v___x_4835_; uint8_t v___x_4836_; 
v___x_4833_ = lean_int32_to_int64(v___y_4832_);
v___x_4834_ = lean_unsigned_to_nat(0u);
v___x_4835_ = lean_int64_of_nat(v___x_4834_);
v___x_4836_ = lean_int64_dec_lt(v___x_4833_, v___x_4835_);
if (v___x_4836_ == 0)
{
lean_object* v___x_4837_; uint64_t v___x_4838_; size_t v___x_4839_; 
v___x_4837_ = l_Lean_Runtime_Big_ofUInt64(v___x_4833_);
v___x_4838_ = l_Lean_Runtime_Big_low64(v___x_4837_);
lean_dec_ref(v___x_4837_);
v___x_4839_ = lean_uint64_to_usize(v___x_4838_);
return v___x_4839_;
}
else
{
uint64_t v___x_4840_; uint64_t v___x_4841_; lean_object* v___x_4842_; 
v___x_4840_ = 0ULL;
v___x_4841_ = lean_uint64_sub(v___x_4840_, v___x_4833_);
v___x_4842_ = l_Lean_Runtime_Big_ofUInt64(v___x_4841_);
v_mag_4826_ = v___x_4842_;
goto v___jp_4825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_isizeOfBigInt___boxed(lean_object* v_a_4862_){
_start:
{
size_t v_res_4863_; lean_object* v_r_4864_; 
v_res_4863_ = lean_bignum_isize_of_big_int(v_a_4862_);
lean_dec(v_a_4862_);
v_r_4864_ = lean_box_usize(v_res_4863_);
return v_r_4864_;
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
